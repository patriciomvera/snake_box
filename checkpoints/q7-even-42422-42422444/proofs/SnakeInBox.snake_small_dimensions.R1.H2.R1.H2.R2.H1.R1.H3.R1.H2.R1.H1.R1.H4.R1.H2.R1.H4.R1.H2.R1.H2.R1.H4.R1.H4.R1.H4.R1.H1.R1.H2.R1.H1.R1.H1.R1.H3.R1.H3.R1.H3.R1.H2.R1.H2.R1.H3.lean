import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s36775 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 88521223381137) (lf 7822284261949826400280) (lf 88521223381137) (lf 88521223381137)) (node (lf 14295801989) (lf 8855473088855513284672) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266164902) (lf 8191075019440519381000) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143932933) (lf 864776899690758172) (lf 42333143932933) (lf 42333143932933)) (node (lf 127555161342116) (lf 85767947239452) (lf 127555161342116) (lf 127555161342116)) (node (lf 7449731143) (lf 137999716098084) (lf 7449731143) (lf 7449731143)) (node (lf 16175194345) (lf 7010528436916257636364) (lf 16175194345) (lf 16175194345))) (node (node (lf 7748434236364146507923) (lf 9328869434) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 918828889097732140) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571270) (lf 1130491477735243802) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195149) (lf 7010510428015306260502) (lf 3195149) (lf 3195149))) (node (node (lf 88520954912905) (lf 136348502523994) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362575931) (lf 8486511179185817124916) (lf 4362575931) (lf 4362575931)) (node (lf 6376054815) (lf 1130512370872401982) (lf 6376054815) (lf 6376054815)) (node (lf 3440955) (lf 7453340380972290916390) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 8265096191712208519192) (lf 2886000675) (lf 2886000675)) (node (lf 4765294601) (lf 1080976068272013388) (lf 4765294601) (lf 4765294601)) (node (lf 16712081641) (lf 7453376393276635529224) (lf 16712081641) (lf 16712081641))) (node (node (lf 139275) (lf 810742500255236140) (lf 139275) (lf 139275)) (node (lf 94569476931722) (lf 9150539909450900865052) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101173905) (lf 1130500272620437512) (lf 15101173905) (lf 15101173905)) (node (lf 2056403) (lf 7305586274501646270484) (lf 2056403) (lf 2056403))) (node (node (lf 99516339658901) (lf 1008911878707740736) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607917) (lf 1035922479409578028) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882073) (lf 1130496975696117792) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195163) (lf 7969885235038023893014) (lf 3195163) (lf 3195163))) (node (node (lf 85231410240267290920763402) (lf 1117019160754192486) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341807) (lf 105560230330426) (lf 4228341807) (lf 4228341807)) (node (lf 123710025179297) (lf 1130522267014070342) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244363) (lf 8781505956480817807402) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 774702707851493400) (lf 9463472261) (lf 9463472261)) (node (lf 1315079680977813508) (lf 1008889886529028120) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 99740291179273090748661770) (lf 1008923970718351446) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315497005) (lf 7231790286609372577804) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 1080958477897957420) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 7527082324569524437036) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 1130496974353940492) (lf 14430134419) (lf 14430134419)) (node (lf 136905775456473) (lf 7453205263087864905748) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2080579607) (lf 1080976070084001868) (lf 2080579607) (lf 2080579607)) (node (lf 93091568025196665124454420) (lf 7822284277342989189172) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136903762043033) (lf 1130531060825522212) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260709) (lf 7969759136447480545306) (lf 3260709) (lf 3260709))) (node (node (lf 10478020867438799912972) (lf 9150287705672744402968) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362477601) (lf 123152416636986) (lf 4362477601) (lf 4362477601)) (node (lf 129757943185604) (lf 6124949611188743929864) (lf 129757943185604) (lf 129757943185604)) (node (lf 3490135) (lf 8191327255104513048646) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1368199) (lf 1008889888475185176) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 8855211860285916020764) (lf 1368103) (lf 1368103)) (node (lf 13758980293) (lf 1080990361923141722) (lf 13758980293) (lf 13758980293)) (node (lf 110620845065368920025317422) (lf 6125012663782550487052) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1450129) (lf 1035926877187244043) (lf 1450129) (lf 1450129)) (node (lf 7449468971) (lf 1080958476085575724) (lf 7449468971) (lf 7449468971)) (node (lf 990910679573102740) (lf 1130507970007253012) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3187075) (lf 8560289130689348747284) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346057) (lf 1035945571099918422) (lf 48929945346057) (lf 48929945346057)) (node (lf 532505) (lf 8265096207105371308084) (lf 532505) (lf 532505)) (node (lf 1558295504352788506) (lf 1130512369530224682) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244337) (lf 7453250305681208459296) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 810731501850624024) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 8855392024062220468288) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643271) (lf 6124994647185017716744) (lf 128108608643271) (lf 128108608643271)) (lf 3424615)))) (node (node (node (node (lf 548875) (lf 3506547) (lf 548875) (lf 548875)) (node (lf 123708011454621) (lf 8486367048604578218008) (lf 123708011454621) (lf 123708011454621)) (node (lf 6912925767) (lf 9150666030031676768320) (lf 6912925767) (lf 6912925767)) (node (lf 7584161895) (lf 7305658325498614562824) (lf 7584161895) (lf 7584161895))) (node (node (lf 81000834017446539126980612) (lf 963856091224653852) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127555161325704) (lf 1116978477548388380) (lf 127555161325704) (lf 127555161325704)) (node (lf 1827023) (lf 138001460928574) (lf 1827023) (lf 1827023)) (node (lf 16175177905) (lf 8560081960708442816524) (lf 16175177905) (lf 16175177905))) (node (node (lf 46731190542357) (lf 7114014727) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914795126800) (lf 8265096202707324796972) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002144061472918) (lf 1130496975293464602) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162383) (lf 8560036930209727168534) (lf 3162383) (lf 3162383))) (node (node (lf 720660063086346376) (lf 123154631311456) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362575925) (lf 1035926877456089140) (lf 4362575925) (lf 4362575925)) (node (lf 15034212566) (lf 999903578733396030) (lf 15034212566) (lf 15034212566)) (node (lf 3277117) (lf 8781505954281794551846) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 9150539907251877609496) (lf 11476967587) (lf 11476967587)) (node (lf 5973254153) (lf 8265105231896812109908) (lf 5973254153) (lf 5973254153)) (node (lf 61030076604459) (lf 8191327221019652587528) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647215) (lf 864785695783780396) (lf 647215) (lf 647215)) (node (lf 33538393350187) (lf 1008892084881145884) (lf 33538393350187) (lf 33538393350187)) (node (lf 123159128408208) (lf 1130514566271811592) (lf 123159128408208) (lf 123159128408208)) (node (lf 1728691) (lf 8559964871516177481748) (lf 1728691) (lf 1728691))) (node (node (lf 117110136316053) (lf 1035933476740448320) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686353) (lf 1116987273641803820) (lf 16174686353) (lf 16174686353)) (node (lf 8120901717) (lf 1130514567882424352) (lf 8120901717) (lf 8120901717)) (node (lf 3375389) (lf 8560262110191096102934) (lf 3375389) (lf 3375389))) (node (node (lf 85772310036618) (lf 1117024658043895920) (lf 85772310036618) (lf 85772310036618)) (node (lf 4228341791) (lf 1008918473160097850) (lf 4228341791) (lf 4228341791)) (node (lf 15101272225) (lf 1130522267282505802) (lf 15101272225) (lf 15101272225)) (node (lf 3391821) (lf 8560262121186212380714) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 810731505138958360) (lf 10000375941) (lf 10000375941)) (node (lf 11611185315) (lf 9150620972045170425880) (lf 11611185315) (lf 11611185315)) (node (lf 927853687049044106) (lf 8486511197877514797142) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941709) (lf 8191020978444014092300) (lf 1941709) (lf 1941709))) (node (node (lf 2214731785) (lf 864790093561856052) (lf 2214731785) (lf 2214731785)) (node (lf 792728653582860428) (lf 8264952087519248678956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974708232082422267924) (lf 1130512367516958732) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712007896) (lf 7453250299084138692628) (lf 16712007896) (lf 16712007896))) (node (node (lf 83573018345606) (lf 1008922873824018516) (lf 83573018345606) (lf 83573018345606)) (node (lf 99517749035156) (lf 8486367063997741006900) (lf 99517749035156) (lf 99517749035156)) (node (lf 136904298930329) (lf 1130507971215212582) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260711) (lf 7453340374375221149722) (lf 3260711) (lf 3260711))) (node (node (lf 88521223348365) (lf 7527046284777389129752) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953567408) (lf 1117019159478976570) (lf 12953567408) (lf 12953567408)) (node (lf 129757942939812) (lf 5682263782215928414216) (lf 129757942939812) (lf 129757942939812)) (lf 3473755))) (node (node (node (lf 10268844169) (lf 83572212711448) (lf 10268844169) (lf 10268844169)) (node (lf 1035923583015338118) (lf 7527082315773431414812) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871693) (lf 1117024657037197402) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436235950) (lf 7969687071156861091852) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1812127763) (lf 1080962875676033076) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 7896071249239915102252) (lf 11879702699) (lf 11879702699)) (node (lf 47834326425623) (lf 1130491477466808342) (lf 47834326425623) (lf 47834326425623)) (node (lf 3252619) (lf 6125012669280108625942) (lf 3252619) (lf 3252619))) (node (node (lf 1677893641) (lf 1080981567373705302) (lf 1677893641) (lf 1677893641)) (node (lf 8120606745) (lf 9150539922645040398388) (lf 8120606745) (lf 8120606745)) (node (lf 14832804045) (lf 1130525563669954602) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 8560181050895361425440) (lf 3391797) (lf 3391797))) (node (node (lf 6375858207) (lf 8855247886883911794712) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 8486466149786613104704) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288199) (lf 7969669054559328321544) (lf 135805324288199) (lf 135805324288199)) (lf 3441003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 864779649611399312) (lf 7822338305145354944536) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 127008023109831) (lf 8486466156383682871372) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016103) (lf 7010528434717234380808) (lf 16712016103) (lf 16712016103))) (node (node (lf 112710479093893) (lf 1008892087766876188) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827831894059) (lf 8265006121918684200988) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 1130480481410842632) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 8560262104693537964044) (lf 811091) (lf 811091))) (node (node (lf 83417800140907063963435012) (lf 136348502523962) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783085) (lf 963864884297777196) (lf 106114751783085) (lf 106114751783085)) (node (lf 5973401685) (lf 1130511268944838682) (lf 5973401685) (lf 5973401685)) (node (lf 3293455) (lf 8560081966206000955414) (lf 3293455) (lf 3293455))) (node (node (lf 972865490711134344) (lf 1117015862219309152) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094074909) (lf 1116991671688314932) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1130534361105285182) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 8560262118987189125158) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 963853890255241240) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1035944469373599828) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535279146) (lf 5534689831825006821388) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1433745) (lf 963864887317676076) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 9150593952646429409308) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1130534357481406472) (lf 1728595) (lf 1728595)) (node (lf 958517) (lf 7010456383720266088468) (lf 958517) (lf 958517))) (node (node (lf 117110136283269) (lf 1080969472745799744) (lf 117110136283269) (lf 117110136283269)) (node (lf 434227) (lf 954862082686664756) (lf 434227) (lf 434227)) (node (lf 6510288921) (lf 1130534359092019232) (lf 6510288921) (lf 6510288921)) (node (lf 3522845) (lf 7010483408616565243930) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 702645108646051864) (lf 1286173) (lf 1286173)) (node (lf 12886466734) (lf 1117009263874179130) (lf 12886466734) (lf 12886466734)) (node (lf 1892579) (lf 1130525566756962392) (lf 1892579) (lf 1892579)) (node (lf 3391829) (lf 8781541996272953114686) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 864774695634010123) (lf 13221666949) (lf 13221666949)) (node (lf 1417381) (lf 6641602571436743295004) (lf 1417381) (lf 1417381)) (node (lf 113263322349706) (lf 9150621006130030886998) (lf 113263322349706) (lf 113263322349706)) (node (lf 62129856929895) (lf 5903633720499123699724) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715085) (lf 954862086377865268) (lf 10805715085) (lf 10805715085)) (node (lf 1062946280693858444) (lf 9150395803058917769260) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 117112149942421) (lf 1130534357749841932) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056413) (lf 7453376399873705295892) (lf 2056413) (lf 2056413))) (node (node (lf 1253401) (lf 1080980467862077524) (lf 1253401) (lf 1253401)) (node (lf 516119) (lf 7896125296833490157620) (lf 516119) (lf 516119)) (node (lf 1117015867454570648) (lf 1130522264866586662) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3195179) (lf 7969876230037792391194) (lf 3195179) (lf 3195179))) (node (node (lf 990879889489084556) (lf 8486276976612030644248) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1597507) (lf 7822338327135587500096) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 7010429355525432049672) (lf 61029942616103) (lf 61029942616103)) (lf 3318163))) (node (node (node (lf 221195) (lf 1116976279532273688) (lf 221195) (lf 221195)) (node (lf 11879637129) (lf 8264952078723155656732) (lf 11879637129) (lf 11879637129)) (node (lf 15906480269) (lf 9150666047623862812768) (lf 15906480269) (lf 15906480269)) (node (lf 131407076245678) (lf 7305631306099873546252) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403094675) (lf 105557411708935) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 864785693569187884) (lf 11745452199) (lf 11745452199)) (node (lf 12617969311018801217558) (lf 1130500273559961622) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3482023) (lf 8191048005539336503318) (lf 3482023) (lf 3482023))) (node (node (lf 5972959257) (lf 123154631229530) (lf 5972959257) (lf 5972959257)) (node (lf 33539064422427) (lf 963869283418030132) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690034775) (lf 1130511270421233712) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 7010555471708161441828) (lf 3522869) (lf 3522869))) (node (node (lf 53328528777241) (lf 954846689523875864) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 1008911876090445888) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 7010456377123196321800) (lf 127008828350631) (lf 127008828350631)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 1008911880453030032) (lf 918817893981454360) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1035945575865442438) (lf 1117004865827717196) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16712016103) (lf 7305766411889671651336) (lf 16712016103) (lf 16712016103))) (node (node (lf 7526974222789667537028) (lf 85771235967004) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884532267570048622602) (lf 9150503880653881835548) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101190349) (lf 1130488177992351752) (lf 15101190349) (lf 15101190349)) (node (lf 2023651) (lf 6272568606372032331796) (lf 2023651) (lf 2023651))) (node (node (lf 99516339626131) (lf 954868683447631936) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607919) (lf 94565114265644) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769431) (lf 1130525562596212762) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162391) (lf 8191210135125922136086) (lf 3162391) (lf 3162391))) (node (node (lf 50029859676187) (lf 1080990361923141643) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362592315) (lf 963875879145439290) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457315872) (lf 1130525565414785092) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342663) (lf 8560081977201117233194) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 126452897726475) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 83569997987864) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 8855473099850629562452) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742797) (lf 6124985642184786214924) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433735) (lf 1008900883859898412) (lf 1433735) (lf 1433735)) (node (lf 90673421238059478307651620) (lf 1116978477548781596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430150867) (lf 720652914045222924) (lf 14430150867) (lf 14430150867)) (node (lf 136356019618006) (lf 8191048004439824875540) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 7822230218758660702340) (lf 112159514902604) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 98963160514612) (lf 12148170899) (lf 12148170899)) (node (lf 136903762043093) (lf 1130507971080994852) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277089) (lf 7969741122048971030554) (lf 3277089) (lf 3277089))) (node (node (lf 18143888187405) (lf 7895909108658213191704) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356260913) (lf 126450683035706) (lf 35738356260913) (lf 35738356260913)) (node (lf 15504007331) (lf 1130534363252768862) (lf 15504007331) (lf 15504007331)) (node (lf 3539285) (lf 8191327250706466537534) (lf 3539285) (lf 3539285)))) (node (node (node (lf 319495) (lf 954846693215076376) (lf 319495) (lf 319495)) (node (lf 99517413499013) (lf 774704903854850076) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495254455082893380) (lf 123152416637018) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7449960551) (lf 7305586270103599759372) (lf 7449960551) (lf 7449960551))) (node (node (lf 11879456905) (lf 98965375369268) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 94564040261676) (lf 4228259887) (lf 4228259887)) (node (lf 990910679573217476) (lf 1130494775867523092) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 25636487262) (lf 7969903248337021779988) (lf 25636487262) (lf 25636487262))) (node (node (lf 18143619768329) (lf 117656804606038) (lf 18143619768329) (lf 18143619768329)) (node (lf 1396149972701069334) (lf 8855355988668131672116) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 50033349713947) (lf 1130500274902138922) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457325) (lf 8191327230915257237530) (lf 3457325) (lf 3457325))) (node (node (lf 2214846487) (lf 7084360455804573614104) (lf 2214846487) (lf 2214846487)) (node (lf 5570650179) (lf 7896161332227578953792) (lf 5570650179) (lf 5570650179)) (node (lf 61029808136231) (lf 8191020976244990836744) (lf 61029808136231) (lf 61029808136231)) (lf 3490145))) (node (node (node (lf 1269899) (lf 810733704162213916) (lf 1269899) (lf 1269899)) (node (lf 15637815461) (lf 9150395794262824747036) (lf 15637815461) (lf 15637815461)) (node (lf 5302214727) (lf 1117024657037197418) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792662171752) (lf 7010501415318493364236) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013723795) (lf 116557292929082) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 7896125292435443646508) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881943) (lf 1130514567211335702) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227913) (lf 7305631311597431685142) (lf 3227913) (lf 3227913))) (node (node (lf 119307280507029) (lf 7114276871) (lf 119307280507029) (lf 119307280507029)) (node (lf 11584834534455804051498) (lf 1035926877187555380) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6376087639) (lf 1130525564072607792) (lf 6376087639) (lf 6376087639)) (node (lf 3277113) (lf 8781623046772594769956) (lf 3277113) (lf 3277113))) (node (node (lf 87046200935750735069642768) (lf 1035911484024504344) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14295802051) (lf 1116998268757950528) (lf 14295802051) (lf 14295802051)) (node (lf 9076870068535266394310) (lf 7010483398720960593928) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457393))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (node (lf 106113677893785) (lf 7896071238244798824472) (lf 106113677893785) (lf 106113677893785)) (node (lf 954875284410613892) (lf 9150620994035402981440) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870067985174806694) (lf 8560009900915381501960) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 42334217805837) (lf 918820095219302428) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044931881714614408) (lf 1035913683047759900) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7449862223) (lf 137999850315814) (lf 7449862223) (lf 7449862223)) (node (lf 132507192074417) (lf 7453250294686092181516) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220629) (lf 123154631229498) (lf 1220629) (lf 1220629)) (node (lf 62125695672337) (lf 8855355984270085161004) (lf 62125695672337) (lf 62125695672337)) (node (lf 8191327264458147414166) (lf 1130493676758532122) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244301) (lf 7305658333195195957270) (lf 3244301) (lf 3244301))) (node (node (lf 119307817394325) (lf 136348770959450) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094124085) (lf 1008905279691817012) (lf 4094124085) (lf 4094124085)) (node (lf 105784551419033653416149022) (lf 1130514569895690302) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473723) (lf 7969849215037097885734) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 3422904355) (lf 8486457120597125791768) (lf 3422904355) (lf 3422904355)) (node (lf 7047159879) (lf 1117004865827848268) (lf 7047159879) (lf 7047159879)) (node (lf 61030211084363) (lf 8191246156226359771144) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 253969) (lf 94561892663303) (lf 253969) (lf 253969)) (node (lf 95668988559498) (lf 963856088204754972) (lf 95668988559498) (lf 95668988559498)) (node (lf 16174915729) (lf 1130507969201946632) (lf 16174915729) (lf 16174915729)) (node (lf 2056371) (lf 7453160227091591118868) (lf 2056371) (lf 2056371))) (node (node (lf 117108525703317) (lf 1008911878976176192) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030833297) (lf 8855473077860397006892) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288981) (lf 1130500274231050272) (lf 6510288981) (lf 6510288981)) (node (lf 3244315) (lf 8191246163922941165590) (lf 3244315) (lf 3244315))) (node (node (lf 85232590831888008332066826) (lf 131948912394247) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341791) (lf 1080969471201902650) (lf 4228341791) (lf 4228341791)) (node (lf 15101321377) (lf 1130525565549002822) (lf 15101321377) (lf 15101321377)) (node (lf 3260747) (lf 7969903260431649685546) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000343173) (lf 774702708119928856) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 8855446045267516456984) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385855918090) (lf 1035945568885227606) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1974509) (lf 7305577262904345001996) (lf 1974509) (lf 1974509))) (node (node (lf 1140957193) (lf 1116987274648551468) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 7822230229749414133804) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 1130500272888872972) (lf 1744981) (lf 1744981)) (node (lf 16712122600) (lf 7969714097152671875092) (lf 16712122600) (lf 16712122600))) (node (node (lf 5838675991) (lf 1117004867103031372) (lf 5838675991) (lf 5838675991)) (node (lf 99517816152213) (lf 7896071253637961613364) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930389) (lf 1130534359360454692) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162407) (lf 8191120065332397817882) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397525) (lf 6641602569237720039448) (lf 88521223397525) (lf 88521223397525)) (node (lf 11806208975238779502624) (lf 1117015860944044090) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 129757943185572) (lf 7010393326728413020168) (lf 129757943185572) (lf 129757943185572)) (node (lf 3359067) (lf 8560289158177139441734) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 1008889888743620632) (lf 1630343) (lf 1630343)) (node (lf 10847144907794593103878) (lf 9150359765465805717532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906480331) (lf 1117019159478976602) (lf 15906480331) (lf 15906480331)) (node (lf 132507192058063) (lf 6272586616372495335436) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1204243) (lf 1035926879670681652) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 1116987273641410604) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 1130514567077117972) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 8781695095570539806740) (lf 3195139) (lf 3195139))) (node (node (lf 5972893719) (lf 1035945568885194763) (lf 5972893719) (lf 5972893719)) (node (lf 991297) (lf 8486457135990288580660) (lf 991297) (lf 991297)) (node (lf 15101305045) (lf 1130514568553513002) (lf 15101305045) (lf 15101305045)) (node (lf 3260721) (lf 8781505950983259668512) (lf 3260721) (lf 3260721))) (node (node (lf 6375596059) (lf 8264952076524132401176) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 9150539929242110165056) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643239) (lf 7010438362724686807048) (lf 128108608643239) (lf 128108608643239)) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 123705863905425) (lf 864774698452910104) (lf 123705863905425) (lf 123705863905425)) (node (lf 98531217821735768159698950) (lf 954875278302806092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032807) (lf 7453232278088559411208) (lf 8121032807) (lf 8121032807))) (node (node (lf 81000834017453136398098442) (lf 963856091493089308) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 7527136358968959959068) (lf 1400875) (lf 1400875)) (node (lf 1958095) (lf 138001997799494) (lf 1958095) (lf 1958095)) (node (lf 16175145137) (lf 8560181039900245147660) (lf 16175145137) (lf 16175145137))) (node (node (lf 46732801155093) (lf 9060565050) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494649641645491191824) (lf 954857686116761644) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076798001593970114710) (lf 1130500273828397082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211535) (lf 8781397859094644441110) (lf 3211535) (lf 3211535))) (node (node (lf 7969714099905612644488) (lf 1080987064931844192) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362575917) (lf 8855473082258443518004) (lf 4362575917) (lf 4362575917)) (node (lf 15034212558) (lf 1130525565012131902) (lf 15034212558) (lf 15034212558)) (node (lf 3350935) (lf 8191246172719034187814) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 963853889181499416) (lf 12013838499) (lf 12013838499)) (node (lf 7046995977) (lf 8486466160781729382484) (lf 7046995977) (lf 7046995977)) (node (lf 58830516477995) (lf 8560262102494514708488) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81605370723245044590002182) (lf 918828891312324652) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 1035913683048022044) (lf 26941055131661) (lf 26941055131661)) (node (lf 131955221430416) (lf 1130522262853320712) (lf 131955221430416) (lf 131955221430416)) (node (lf 1126035161941164210) (lf 5903651739295679725588) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 99516339626117) (lf 105560230330375) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607889) (lf 9150666019036560490540) (lf 132504104607889) (lf 132504104607889)) (node (lf 5973385241) (lf 1130522264463933472) (lf 5973385241) (lf 5973385241)) (node (lf 3391773) (lf 8781623039076013375510) (lf 3391773) (lf 3391773))) (node (node (lf 10470252682) (lf 1117024658312331376) (lf 10470252682) (lf 10470252682)) (node (lf 12886466734) (lf 112157300195386) (lf 12886466734) (lf 12886466734)) (node (lf 1013431976714764448) (lf 1130525565817438282) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457357) (lf 8191327243009885143088) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074117765) (lf 83571943882776) (lf 11074117765) (lf 11074117765)) (node (lf 12148056227) (lf 1080947480969691160) (lf 12148056227) (lf 12148056227)) (node (lf 927853687049044106) (lf 1008923971389489238) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941677) (lf 8559955859918876213260) (lf 1941677) (lf 1941677))) (node (node (lf 3288473609) (lf 864790093830291508) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907620) (lf 8486313016404165951532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308434414017740820) (lf 1130514566540247052) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 892989) (lf 7305766418486741418004) (lf 892989) (lf 892989))) (node (node (lf 963853893275631750) (lf 1035944471588290644) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12148048020) (lf 864790091615698996) (lf 12148048020) (lf 12148048020)) (node (lf 1117015867454570708) (lf 1130511269750145062) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309863) (lf 7969849208440028119066) (lf 3309863) (lf 3309863))) (node (node (lf 121506840682645) (lf 7822194189957278826520) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953567392) (lf 131948912394298) (lf 12953567392) (lf 12953567392)) (node (lf 1892455) (lf 5903624711100845686792) (lf 1892455) (lf 1892455)) (lf 3490139))) (node (node (node (lf 684626317392527492) (lf 1080947482513244184) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879637157) (lf 7822230220953321111580) (lf 11879637157) (lf 11879637157)) (node (lf 14832738501) (lf 9150621011627589025888) (lf 14832738501) (lf 14832738501)) (node (lf 1080995317645164718) (lf 6125039685380314759180) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3422773267) (lf 1080962875944468532) (lf 3422773267) (lf 3422773267)) (node (lf 11879702695) (lf 864785692495446060) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 1130493676490096662) (lf 52232641372183) (lf 52232641372183)) (node (lf 3285391) (lf 6493947550754970746902) (lf 3285391) (lf 3285391))) (node (node (lf 5972893717) (lf 1117010364392734806) (lf 5972893717) (lf 5972893717)) (node (lf 8120705049) (lf 963869282344288308) (lf 8120705049) (lf 8120705049)) (node (lf 14832803997) (lf 1130531061228175402) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 8560262115688654241824) (lf 3424565) (lf 3424565))) (node (node (lf 1318945) (lf 9150395792063801491480) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 963875880487796800) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 8191029983444245594120) (lf 128108608413863) (lf 128108608413863)) (lf 3457387)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 1008894837687255184) (lf 7896125281440327368728) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 963883583311200390) (lf 9150548943038434689100) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1908967) (lf 7305676339897124077576) (lf 1908967) (lf 1908967))) (node (node (lf 112711552835717) (lf 1035913685262712860) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827831861283) (lf 864776897476165660) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966972615) (lf 666607519493423112) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 5682272796012252938260) (lf 679987) (lf 679987))) (node (node (lf 83418980732527781374738436) (lf 136348770959418) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849709) (lf 8486466138791496826924) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882133) (lf 1130512368456482842) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326223) (lf 7305766419586253045782) (lf 3326223) (lf 3326223))) (node (node (lf 972865490711117960) (lf 126450951569415) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4094009373) (lf 9150666023434607001652) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018337) (lf 1130512371275055172) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211591) (lf 8560289140584953397286) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 9150548914451132366872) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 1080980466318393428) (lf 50033081294923) (lf 50033081294923)) (node (lf 13355929156955920744490) (lf 5682263784414951669772) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1695889) (lf 963864887586111532) (lf 1695889) (lf 1695889)) (node (lf 59926403964941) (lf 1035913683316555804) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839167571) (lf 1130484879725854732) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 7305604288900155785236) (lf 16712130791) (lf 16712130791))) (node (node (lf 6641530511650192507012) (lf 1080969473014235200) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959857203) (lf 963869282075623476) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769369) (lf 1130494776941264932) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178785) (lf 7453205266386399789082) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236565) (lf 7084252369413516525592) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564846) (lf 1008923970718318650) (lf 1564846) (lf 1564846)) (node (lf 1859779) (lf 1130531064315183192) (lf 1859779) (lf 1859779)) (node (lf 3424597) (lf 7969903271426765963326) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 864774700667502616) (lf 13221798021) (lf 13221798021)) (node (lf 12148056197) (lf 774704901707366428) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 1117010363385987158) (lf 1679437) (lf 1679437)) (node (lf 7584211051) (lf 6051207673089068548108) (lf 7584211051) (lf 7584211051))) (node (node (lf 11879456909) (lf 963869285364187188) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 864785690750566444) (lf 1433647) (lf 1433647)) (node (lf 121510599237781) (lf 1130485979774369812) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941725) (lf 7969885233938512265236) (lf 1941725) (lf 1941725))) (node (node (lf 18143619768341) (lf 1080980468130512980) (lf 18143619768341) (lf 18143619768341)) (node (lf 319511) (lf 918833286070501428) (lf 319511) (lf 319511)) (node (lf 1117015867454554264) (lf 1130525563401519142) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3244331) (lf 7969885237237047148570) (lf 3244331) (lf 3244331))) (node (node (lf 990878240020267148) (lf 774702705905336344) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4765294659) (lf 918839884214009920) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 7305577260705321746440) (lf 57731273252903) (lf 57731273252903)) (lf 3375457))) (node (node (node (lf 352267) (lf 1116976279800709144) (lf 352267) (lf 352267)) (node (lf 15637815463) (lf 8486313007608072929308) (lf 15637815463) (lf 15637815463)) (node (lf 121509793800333) (lf 1080990361923174502) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 7453205258689818394636) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 105562176487482) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 8855301941074556616748) (lf 12819226795) (lf 12819226795)) (node (lf 12617996333166656798742) (lf 1130507970141470742) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3514795) (lf 6125039690877872898070) (lf 3514795) (lf 3514795))) (node (node (lf 5972893705) (lf 126452897726554) (lf 5972893705) (lf 5972893705)) (node (lf 34638576115739) (lf 8855401024664405458996) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510338139) (lf 1130512369932877872) (lf 6510338139) (lf 6510338139)) (node (lf 3424567) (lf 8560081973902582349860) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293661) (lf 963853888912834584) (lf 53330676293661) (lf 53330676293661)) (node (lf 5704884293) (lf 1035933474257322048) (lf 5704884293) (lf 5704884293)) (node (lf 135805726941351) (lf 7305604282303086018568) (lf 135805726941351) (lf 135805726941351)) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 9150503878454858579992) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 9150593979034708475980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081641) (lf 7453340364479616499720) (lf 16712081641) (lf 16712081641))) (node (node (lf 7527046280383705464964) (lf 1080949681804935196) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884532267569981440010) (lf 954848888949997596) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16174932173) (lf 1130491476527284232) (lf 16174932173) (lf 16174932173)) (node (lf 2023635) (lf 6493929535256949604372) (lf 2023635) (lf 2023635))) (node (node (lf 117108525670547) (lf 963875882433953856) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460909) (lf 1116987273641672748) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348761) (lf 1130531060154433562) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227927) (lf 8560145016600784257046) (lf 3227927) (lf 3227927))) (node (node (lf 50029725442067) (lf 1080990363735162982) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592315) (lf 105559156588602) (lf 4362592315) (lf 4362592315)) (node (lf 193520556769312) (lf 1130531062973005892) (lf 193520556769312) (lf 193520556769312)) (node (lf 3408201) (lf 7305766430581369323562) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630585349) (lf 136348770959367) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 1080947480969560088) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979639883) (lf 9150621005030519259220) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742765) (lf 6272559594774731063308) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695879) (lf 1035922479140667403) (lf 1695879) (lf 1695879)) (node (lf 90673421238059478307602444) (lf 9150666010240467468316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916739) (lf 1130491476795719692) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 6125039689778361270292) (lf 2039929) (lf 2039929))) (node (node (lf 7822230220957683957892) (lf 1008918476045942860) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 98968060313746) (lf 1080962874132086836) (lf 98968060313746) (lf 98968060313746)) (node (lf 119311441764505) (lf 1130512369127571492) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293473) (lf 8191102050933888303130) (lf 3293473) (lf 3293473))) (node (node (lf 10478020867438799962132) (lf 702645110793535512) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362592305) (lf 7114276922) (lf 4362592305) (lf 4362592305)) (node (lf 15235326117) (lf 1130534363923857512) (lf 15235326117) (lf 15235326117)) (node (lf 3359063) (lf 8781623061066245931070) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 963853892201398296) (lf 581639) (lf 581639)) (node (lf 12148121765) (lf 8264916049926136627228) (lf 12148121765) (lf 12148121765)) (node (lf 1495254455082893324) (lf 1080987063388209242) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 61030076833871) (lf 7453160222693544607756) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187977) (lf 1008905281637974068) (lf 1187977) (lf 1187977)) (node (lf 7449485359) (lf 1008900880973905964) (lf 7449485359) (lf 7449485359)) (node (lf 990910679573217428) (lf 1130496974890811412) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 25636487230) (lf 8560199058696801173524) (lf 25636487230) (lf 25636487230))) (node (node (lf 2214797335) (lf 117657073041494) (lf 2214797335) (lf 2214797335)) (node (lf 532533) (lf 9150503893848021368884) (lf 532533) (lf 532533)) (node (lf 1558297154224275530) (lf 855777395541000234) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3506477) (lf 8560262112390119358490) (lf 3506477) (lf 3506477))) (node (node (lf 4228128799) (lf 7527082313574408159256) (lf 4228128799) (lf 4228128799)) (node (lf 6644392003) (lf 8265096213702441074752) (lf 6644392003) (lf 6644392003)) (node (lf 13208364209916567371846) (lf 8559955857719852957704) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3514795))) (node (node (node (lf 1400971) (lf 85771235573788) (lf 1400971) (lf 1400971)) (node (lf 15637717129) (lf 864776894657544220) (lf 15637717129) (lf 15637717129)) (node (lf 6375989323) (lf 137998105485324) (lf 6375989323) (lf 6375989323)) (node (lf 13577312605488510992432) (lf 7305649320498383061004) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161207443) (lf 116557561364538) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 918828888023990316) (lf 16040583343) (lf 16040583343)) (node (lf 119311441649815) (lf 1130522263792844822) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260681) (lf 7969714098252183502870) (lf 3260681) (lf 3260681))) (node (node (lf 88520954929289) (lf 9060565082) (lf 88520954929289) (lf 88520954929289)) (node (lf 11584834534455804051482) (lf 98963160776756) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6376087631) (lf 1130531061630828592) (lf 6376087631) (lf 6376087631)) (node (lf 3309881) (lf 7010528451209908797478) (lf 3309881) (lf 3309881))) (node (node (lf 87046201075363972919820304) (lf 83569997725720) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14295867589) (lf 1008911876761583680) (lf 14295867589) (lf 14295867589)) (node (lf 9076870068535266394278) (lf 7231844327605877866504) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3482023))))) (node (node (node (node (node (lf 286727) (lf 3424627) (lf 286727) (lf 286727)) (node (lf 123705863938201) (lf 864774697379168280) (lf 123705863938201) (lf 123705863938201)) (node (lf 1630279) (lf 1080969471202246720) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 6272640657369000624136) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 954848891969896476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127554490237064) (lf 85769020981276) (lf 127554490237064) (lf 127554490237064)) (node (lf 1695947) (lf 138000118751274) (lf 1695947) (lf 1695947)) (node (lf 16175194289) (lf 8560054939110678544396) (lf 16175194289) (lf 16175194289))) (node (node (lf 46731190509587) (lf 126450682773515) (lf 46731190509587) (lf 46731190509587)) (node (lf 11215908654132681342992) (lf 9150503889449974857772) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9076798002144061571222) (lf 1130494776270176282) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260685) (lf 7453232285785140805654) (lf 3260685) (lf 3260685))) (node (node (lf 119307280490633) (lf 1035951068658057312) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094124077) (lf 8855446060660679245876) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162959) (lf 972881980969123902) (lf 123710025162959) (lf 123710025162959)) (node (lf 3506491) (lf 8191210143922015158310) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 6644129827) (lf 954846691000483864) (lf 6644129827) (lf 6644129827)) (node (lf 5973270537) (lf 9150666036628746534988) (lf 5973270537) (lf 5973270537)) (node (lf 59930564976683) (lf 8560181037701221892104) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 385041) (lf 94567328596012) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 8486466129995403804700) (lf 1417261) (lf 1417261)) (node (lf 16175079569) (lf 1130511267736879112) (lf 16175079569) (lf 16175079569)) (node (lf 1859795) (lf 7969669061156398088212) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190661) (lf 1035933476472012864) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460881) (lf 9150620983040286703660) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769429) (lf 1130507970812559392) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 8560181045397803286550) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897477251082) (lf 131950724382826) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 516155) (lf 1116998268757737530) (lf 516155) (lf 516155)) (node (lf 15101305049) (lf 1130531063107223622) (lf 15101305049) (lf 15101305049)) (node (lf 3342667) (lf 8191264189316566958122) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074084997) (lf 810731504870522904) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 9150593950447406153752) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385788735498) (lf 1080981565830021206) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177933) (lf 7453151215494289850380) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731789) (lf 1116987274916986924) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577741) (lf 7896017206044386557996) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308436063486623812) (lf 855760902866583564) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712122584) (lf 8191102047635353419796) (lf 16712122584) (lf 16712122584))) (node (node (lf 84023517438318590189256710) (lf 963886877550231636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148162724) (lf 864790090541957172) (lf 12148162724) (lf 12148162724)) (node (lf 123709622493337) (lf 1130496976098770982) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211559) (lf 8781415875692177211418) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397517) (lf 774702702684110872) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 126450951569466) (lf 106115691323553) (lf 106115691323553)) (node (lf 127558517031076) (lf 7969624018563054534664) (lf 127558517031076) (lf 127558517031076)) (node (lf 3391835) (lf 8781650087062056714310) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 1035911486239457304) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 810733698726395932) (lf 15503515811) (lf 15503515811)) (node (lf 13758980237) (lf 131948912394330) (lf 13758980237) (lf 13758980237)) (node (lf 132507192058031) (lf 7010456379322219577356) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675923) (lf 98965107064884) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 7527136367765052981292) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 1130534358286712852) (lf 52232775721031) (lf 52232775721031)) (node (lf 3219847) (lf 5903651740395191353366) (lf 3219847) (lf 3219847))) (node (node (lf 18143619751945) (lf 1035945571368353878) (lf 18143619751945) (lf 18143619751945)) (node (lf 991257) (lf 954862084163272756) (lf 991257) (lf 991257)) (node (lf 15101305037) (lf 1130522265135022122) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 7305793446681575456800) (lf 3309873) (lf 3309873))) (node (node (lf 4228112407) (lf 8486313005409049673752) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 963875879414054976) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 7305586267904576503816) (lf 131407277777095) (lf 131407277777095)) (lf 3359083)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 123708011454617) (lf 8855301930079440338968) (lf 123708011454617) (lf 123708011454617)) (node (lf 127007486173379) (lf 8855392030659290234956) (lf 127007486173379) (lf 127007486173379)) (node (lf 8121098345) (lf 8191102041038283653128) (lf 8121098345) (lf 8121098345))) (node (node (lf 112710479126669) (lf 85771235835932) (lf 112710479126669) (lf 112710479126669)) (node (lf 25841543503907) (lf 7822284264148849655836) (lf 25841543503907) (lf 25841543503907)) (node (lf 13893198023) (lf 138003608412254) (lf 13893198023) (lf 13893198023)) (node (lf 1085498367919587504) (lf 8560199054298754662412) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 46731190509573) (lf 9329000506) (lf 46731190509573) (lf 46731190509573)) (node (lf 11216124835161333678096) (lf 8855392013067104190508) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1777753) (lf 855768599447978010) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 7010528442413815775254) (lf 3244303) (lf 3244303))) (node (node (lf 972865490711134356) (lf 1080987065200279648) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362575901) (lf 9150620987438333214772) (lf 4362575901) (lf 4362575901)) (node (lf 123160269340878) (lf 1130531062570352702) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522881) (lf 8560181054193896308774) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 8265105198911463276568) (lf 15235063971) (lf 15235063971)) (node (lf 7047159817) (lf 963886875604074580) (lf 7047159817) (lf 7047159817)) (node (lf 13355938164705535475786) (lf 8781623031379431981064) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1187979) (lf 954857688062918700) (lf 1187979) (lf 1187979)) (node (lf 59926672416811) (lf 85769021243420) (lf 59926672416811) (lf 59926672416811)) (node (lf 131956429406352) (lf 1130525561388253192) (lf 131956429406352) (lf 131956429406352)) (node (lf 991349) (lf 6125012668180596998164) (lf 991349) (lf 991349))) (node (node (lf 117108525670533) (lf 105562176831552) (lf 117108525670533) (lf 117108525670533)) (node (lf 8855301943827497320592) (lf 864790088797077556) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426865689) (lf 1130525562998865952) (lf 66526426865689) (lf 66526426865689)) (node (lf 3440925) (lf 6125039693076896153626) (lf 3440925) (lf 3440925))) (node (node (lf 85772310036618) (lf 6346382606463792283672) (lf 85772310036618) (lf 85772310036618)) (node (lf 1573055) (lf 1117004865827602490) (lf 1573055) (lf 1573055)) (node (lf 1859683) (lf 1130531063375659082) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 8191246185913173721150) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221601413) (lf 83572212318232) (lf 13221601413) (lf 13221601413)) (node (lf 12148121765) (lf 1116976278525526040) (lf 12148121765) (lf 12148121765)) (node (lf 113263389532298) (lf 9150593984532266614870) (lf 113263389532298) (lf 113263389532298)) (node (lf 15906480301) (lf 8781316788803793485836) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288604689) (lf 918833289358835764) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907596) (lf 810742498040643628) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308436063486509076) (lf 1130525561656688652) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 208914994790460) (lf 7969849205141493235732) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 117657945956486) (lf 1035944469373550603) (lf 117657945956486) (lf 117657945956486)) (node (lf 516147) (lf 8855301945472603127860) (lf 516147) (lf 516147)) (node (lf 1008925627905638552) (lf 1130512369261789222) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3326247) (lf 8191210137324945391642) (lf 3326247) (lf 3326247))) (node (node (lf 720662262378037388) (lf 7895981166252251250712) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115624206496) (lf 136347495776314) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029942616163) (lf 6124985639985762959368) (lf 61029942616163) (lf 61029942616163)) (lf 3539291))) (node (node (node (lf 1138699) (lf 1080947480969019403) (lf 1138699) (lf 1138699)) (node (lf 11208532105) (lf 7896017197248293535772) (lf 11208532105) (lf 11208532105)) (node (lf 15906480325) (lf 1080987063388291168) (lf 15906480325) (lf 15906480325)) (node (lf 131957436039342) (lf 6272613637970259607564) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5570256915) (lf 1116991672695062580) (lf 5570256915) (lf 5570256915)) (node (lf 12819243183) (lf 8265006130714777223212) (lf 12819243183) (lf 12819243183)) (node (lf 12617996333166656897094) (lf 1130494776001740822) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3293443) (lf 7010456384819777716246) (lf 3293443) (lf 3293443))) (node (node (lf 2214797321) (lf 1117010364661170262) (lf 2214797321) (lf 2214797321)) (node (lf 1405189058732654616) (lf 8265105214304626065460) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 14832738461) (lf 1130534359763107882) (lf 14832738461) (lf 14832738461)) (node (lf 3473717) (lf 7010528450110397169700) (lf 3473717) (lf 3473717))) (node (node (lf 53328528793629) (lf 864774695634288664) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235375299) (lf 8855401031261475225664) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 8559964864919107715080) (lf 131407143526599) (lf 131407143526599)) (lf 3506539)))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1138821) (lf 1138821)) (node (lf 1008911880453062808) (lf 918817892907712536) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1035941177349128326) (lf 1008918473160212556) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803303) (lf 7010555456314998652936) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112711552966797) (lf 1035913683047514123) (lf 112711552966797) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 8855301932278463594524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 1130484879457419272) (lf 16040714439) (lf 16040714439)) (node (lf 1666395640378834994) (lf 5903633724897170210836) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 99516071190675) (lf 918839886428602432) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460911) (lf 9150548925446248644652) (lf 12953460911) (lf 12953460911)) (node (lf 48934106603545) (lf 1130514567479771162) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195157) (lf 7453340372176197894166) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 126450951569419) (lf 1269787) (lf 1269787)) (node (lf 95507501207548606221221916) (lf 918839882200645690) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 193520556818520) (lf 1130514570298343492) (lf 193520556818520) (lf 193520556818520)) (node (lf 3227975) (lf 7010555475006696325162) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 1008889885857890328) (lf 15235113123) (lf 15235113123)) (node (lf 58829174317131) (lf 1008922871877861460) (lf 58829174317131) (lf 58829174317131)) (node (lf 1941613) (lf 5903624713299868942348) (lf 1941613) (lf 1941613))) (node (node (lf 1433739) (lf 94567328858156) (lf 1433739) (lf 1433739)) (node (lf 26941055082509) (lf 8855473069064303984668) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 1130485979237498892) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 7453178241490100633620) (lf 16712130775) (lf 16712130775))) (node (node (lf 7822122132367603810436) (lf 1116998269764829248) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 483379) (lf 98962086772788) (lf 483379) (lf 483379)) (node (lf 8120901657) (lf 1130496975964553252) (lf 8120901657) (lf 8120901657)) (node (lf 3211553) (lf 7969714100451206758426) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236557) (lf 7526974227183351070744) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 1035945568885194810) (lf 1581121) (lf 1581121)) (node (lf 1859747) (lf 1130534362850115672) (lf 1859747) (lf 1859747)) (node (lf 3473749) (lf 8560199081786545356862) (lf 3473749) (lf 3473749)))) (node (node (node (lf 73735) (lf 918817896196046872) (lf 73735) (lf 73735)) (node (lf 1482917) (lf 7084324429206577840156) (lf 1482917) (lf 1482917)) (node (lf 42336231399437) (lf 9150666042126304673878) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 6124994649384040972300) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187981) (lf 963869285632622644) (lf 1187981) (lf 1187981)) (node (lf 3288719403) (lf 954857684640153644) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 1130488178797658132) (lf 119311307415701) (lf 119311307415701)) (node (lf 16779149532) (lf 8191246162823429537812) (lf 16779149532) (lf 16779149532))) (node (node (lf 13745439023113) (lf 1117009264881107028) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228276263) (lf 8265060178308352278580) (lf 4228276263) (lf 4228276263)) (node (lf 52232909905995) (lf 1130531060959739942) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260715) (lf 7969903251635556663322) (lf 3260715) (lf 3260715))) (node (node (lf 990879889489035404) (lf 9150359763266782461976) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033730115) (lf 8855355995265201438784) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365607) (lf 7453151213295266594824) (lf 61029808365607) (lf 61029808365607)) (lf 3408225))) (node (node (node (lf 614411) (lf 774704907143184412) (lf 614411) (lf 614411)) (node (lf 15637733513) (lf 810733701947621404) (lf 15637733513) (lf 15637733513)) (node (lf 8707854107422429315212) (lf 1117019159479009382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946225) (lf 7969714092754625363980) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161191059) (lf 105562444922938) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 9150449846254446313516) (lf 16040452267) (lf 16040452267)) (node (lf 122610110881991) (lf 1130511268676403222) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178761) (lf 6272613643467817746454) (lf 3178761) (lf 3178761))) (node (node (lf 88520954929301) (lf 126450683035659) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576050203) (lf 9150548929844295155764) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338135) (lf 1130514568956166192) (lf 6510338135) (lf 6510338135)) (node (lf 3211577) (lf 8781505953182282924068) (lf 3211577) (lf 3211577))) (node (node (lf 53330676293657) (lf 83568923983896) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289283) (lf 105560230543424) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 7969687068957837836296) (lf 131407143297191) (lf 131407143297191)) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 2617548835) (lf 7896161310237346398232) (lf 2617548835) (lf 2617548835)) (node (lf 5973270597) (lf 8855473095452583051340) (lf 5973270597) (lf 5973270597)) (node (lf 1974505) (lf 8191210127429340741640) (lf 1974505) (lf 1974505))) (node (node (lf 7527046286980976582794) (lf 1116978478555529244) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 783720904639398026) (lf 8486457122796149047324) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16175079631) (lf 1130494775062216712) (lf 16175079631) (lf 16175079631)) (node (lf 2023603) (lf 7010438369321756573716) (lf 2023603) (lf 2023603))) (node (node (lf 117110136283283) (lf 963875882702389312) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686381) (lf 8486511174787770613804) (lf 16174686381) (lf 16174686381)) (node (lf 8120901719) (lf 1130534358689366042) (lf 8120901719) (lf 8120901719)) (node (lf 3277079) (lf 8781505945485701529622) (lf 3277079) (lf 3277079))) (node (node (lf 50031738724379) (lf 1117019160485757030) (lf 50031738724379) (lf 50031738724379)) (node (lf 532543) (lf 1008911876090232890) (lf 532543) (lf 532543)) (node (lf 15101321437) (lf 1130534361507938372) (lf 15101321437) (lf 15101321437)) (node (lf 3162443) (lf 7453340383171314171946) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 702645113813434392) (lf 1409392645) (lf 1409392645)) (node (lf 1315079681447600162) (lf 1116976278525394968) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 58829979607107) (lf 1117009263874359380) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584194637) (lf 6493920523659648335884) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695919) (lf 1035922481624170540) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 810742494819418156) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 1130493675819008012) (lf 14295916691) (lf 14295916691)) (node (lf 8121032793) (lf 6272613642368306118676) (lf 8121032793) (lf 8121032793))) (node (node (lf 7822230220957885309060) (lf 1035940071326973963) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 1116991671687921716) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 1130514568150859812) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178789) (lf 8560036932408750424090) (lf 3178789) (lf 3178789))) (node (node (lf 10478020867438799962124) (lf 8486204919017992585240) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4362592289) (lf 136347495645242) (lf 4362592289) (lf 4362592289)) (node (lf 15906709701) (lf 5460866824533992112136) (lf 15906709701) (lf 15906709701)) (node (lf 3408215) (lf 8560289153779092930622) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122439) (lf 963853892469833752) (lf 1122439) (lf 1122439)) (node (lf 11611185285) (lf 8486276978811053899804) (lf 11611185285) (lf 11611185285)) (node (lf 12249124496039062568972) (lf 1117015860944044122) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449960527) (lf 7969669056758351577100) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879587985) (lf 1008905281906409524) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 1035922479140782124) (lf 3154468903) (lf 3154468903)) (node (lf 972894631594852500) (lf 1130500273425743892) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 25636356158) (lf 8560262109091584475156) (lf 25636356158) (lf 25636356158))) (node (node (lf 48930482233367) (lf 1008923973335646294) (lf 48930482233367) (lf 48930482233367)) (node (lf 434201) (lf 7896161325630509187124) (lf 434201) (lf 434201)) (node (lf 1558297154224275482) (lf 1130507971483648042) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178801) (lf 8781623041275036631066) (lf 3178801) (lf 3178801))) (node (node (lf 6375612447) (lf 7822230218754297856024) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 8486457142587358347328) (lf 13356277955) (lf 13356277955)) (node (lf 13208364209916567371814) (lf 5682272789415183171592) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3539297))) (node (node (node (lf 1663115) (lf 864776894657298439) (lf 1663115) (lf 1663115)) (node (lf 15637815433) (lf 918820090991296540) (lf 15637815433) (lf 15637815433)) (node (lf 7449731147) (lf 137999045009434) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792662171696) (lf 8560027917512914272268) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12013756563) (lf 117657073008698) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 8265060173910305767468) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976533143) (lf 1130525562327777302) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293449) (lf 8191075027137100775446) (lf 3293449) (lf 3293449))) (node (node (lf 119307817394327) (lf 9329000538) (lf 119307817394327) (lf 119307817394327)) (node (lf 11584834534455803985946) (lf 1080962874132348980) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6376087583) (lf 1130534360165761072) (lf 6376087583) (lf 6376087583)) (node (lf 3359035) (lf 7969759143044550311974) (lf 3359035) (lf 3359035))) (node (node (lf 87046201075363972919787536) (lf 1080947480969297944) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289221) (lf 9150593972437638709312) (lf 117111747289221) (lf 117111747289221)) (node (lf 8781695141208057757862) (lf 7305631303900850290696) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506545))))) (node (node (node (node (node (lf 286731) (lf 3473779) (lf 286731) (lf 286731)) (node (lf 106113677893777) (lf 8265006119719660945432) (lf 106113677893777) (lf 106113677893777)) (node (lf 5839118407) (lf 1116998268758081600) (lf 5839118407) (lf 5839118407)) (node (lf 66528037642343) (lf 7010510420318724866056) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000833945388945089052676) (lf 954848892238331932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127555161342088) (lf 1080949679992553500) (lf 127555161342088) (lf 127555161342088)) (node (lf 1695943) (lf 138000521404464) (lf 1695943) (lf 1695943)) (node (lf 16175177961) (lf 7010555458514021908492) (lf 16175177961) (lf 16175177961))) (node (node (lf 29139004497941) (lf 126453166161978) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124835161333678124) (lf 7896161321232462676012) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9076770979996205891734) (lf 765696606900404250) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293453) (lf 8191102048734865047574) (lf 3293453) (lf 3293453))) (node (node (lf 119307817394313) (lf 1035951066443415563) (lf 119307817394313) (lf 119307817394313)) (node (lf 4094124061) (lf 9150593965840568942644) (lf 4094124061) (lf 4094124061)) (node (lf 123160269340878) (lf 1130522266477199422) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522875) (lf 8560145025396877279270) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 8855392002071987912728) (lf 11208532131) (lf 11208532131)) (node (lf 7047012361) (lf 963886874530332756) (lf 7047012361) (lf 7047012361)) (node (lf 61030076801099) (lf 8781541966586139164680) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647199) (lf 864785690750451719) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 9150548916650155622428) (lf 26941055131685) (lf 26941055131685)) (node (lf 131956429406412) (lf 1130512367248523272) (lf 131956429406412) (lf 131956429406412)) (node (lf 1859763) (lf 8191029990041315360788) (lf 1859763) (lf 1859763))) (node (node (lf 117108257235077) (lf 1035933474257109003) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174817457) (lf 1080958476085968940) (lf 16174817457) (lf 16174817457)) (node (lf 53332287332377) (lf 1130512368859136032) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293467) (lf 8191327228716233981974) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897410068490) (lf 136348770959466) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341807) (lf 112156226453562) (lf 4228341807) (lf 4228341807)) (node (lf 15101304993) (lf 1130534361642156102) (lf 15101304993) (lf 15101304993)) (node (lf 3375437) (lf 8191327239711350259754) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221568645) (lf 810731499300257803) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 8855473066865280729112) (lf 1351843) (lf 1351843)) (node (lf 113813212455107) (lf 1117010363385856086) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177901) (lf 7969660049559096819724) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473613) (lf 98965375107124) (lf 3288473613) (lf 3288473613)) (node (lf 130303739076749) (lf 810742496966901804) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486623764) (lf 1130507969470382092) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136905708339416) (lf 7305676346494193844244) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 118207768879251) (lf 963886877818667092) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148162708) (lf 8265006135112823734324) (lf 12148162708) (lf 12148162708)) (node (lf 136903762026649) (lf 1130500274633703462) (lf 136903762026649) (lf 136903762026649)) (node (lf 3227943) (lf 7305766421785276301338) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 7084324427007554584600) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624206496) (lf 1080990361923141690) (lf 106115624206496) (lf 106115624206496)) (node (lf 129757540286628) (lf 5534689829625983565832) (lf 129757540286628) (lf 129757540286628)) (node (lf 3440987) (lf 8781695123058330501190) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9739988966106397196292) (lf 1035911484024225803) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 7084360458003596869660) (lf 15503581351) (lf 15503581351)) (node (lf 112713566560397) (lf 136347495776346) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436235982) (lf 7453178237092054122508) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1812111379) (lf 98965375500340) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 7822284272944942678060) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 1130488178931875862) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 6051225692985136201750) (lf 3227907) (lf 3227907))) (node (node (lf 2214797333) (lf 117657073172566) (lf 2214797333) (lf 2214797333)) (node (lf 8120705077) (lf 8855392017465150701620) (lf 8120705077) (lf 8120705077)) (node (lf 15101304989) (lf 999892583617118250) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 8191246169420499304480) (lf 3375413) (lf 3375413))) (node (node (lf 6375596055) (lf 810731502924365848) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 8265105220901695832128) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 7453160220494521352200) (lf 131407277777063) (lf 131407277777063)) (lf 3391851)))) (node (node (node (node (lf 548899) (lf 3408249) (lf 548899) (lf 548899)) (node (lf 123708011454609) (lf 9150449835259330035736) (lf 123708011454609) (lf 123708011454609)) (node (lf 127008023044291) (lf 963882476483821644) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175145191) (lf 8781397851398063046664) (lf 16175145191) (lf 16175145191))) (node (node (lf 95118293049477) (lf 1008892087498440732) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831877675) (lf 864776896402423836) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 138004682154094) (lf 14966972619) (lf 14966972619)) (node (lf 958563) (lf 8191327223218675843084) (lf 958563) (lf 958563))) (node (node (lf 46732801187861) (lf 131950724382778) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702701) (lf 9150539918246993887276) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348821) (lf 1130507970409906202) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260687) (lf 7969759134248457289750) (lf 3260687) (lf 3260687))) (node (node (lf 972861642219094152) (lf 1117015861950873696) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074925) (lf 1080962874132480052) (lf 4094074925) (lf 4094074925)) (node (lf 14967029966) (lf 1071961172771455038) (lf 14967029966) (lf 14967029966)) (node (lf 3547567) (lf 8191327237512327004198) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 8486466127796380549144) (lf 11476983971) (lf 11476983971)) (node (lf 1477237858288304136) (lf 9150548947436481200212) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 13355938164705535475754) (lf 8560289124092278980616) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1187975) (lf 954857688331354156) (lf 1187975) (lf 1187975)) (node (lf 33538124898341) (lf 1116978477548650524) (lf 33538124898341) (lf 33538124898341)) (node (lf 131956429389968) (lf 1130531058946473992) (lf 131956429389968) (lf 131956429389968)) (node (lf 958549) (lf 6272586620770541846548) (lf 958549) (lf 958549))) (node (node (lf 117110136348821) (lf 105562445267008) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 918833285130829876) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 1130531060557086752) (lf 8120967257) (lf 8120967257)) (node (lf 3490077) (lf 6272613645666841002010) (lf 3490077) (lf 3490077))) (node (node (lf 10403070090) (lf 6641530511643681980440) (lf 10403070090) (lf 10403070090)) (node (lf 12886466734) (lf 1008922871206674490) (lf 12886466734) (lf 12886466734)) (node (lf 7181492323) (lf 1130534361910591562) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 8560181067388035842110) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074183301) (lf 864774700399067160) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 9150666008041444212760) (lf 11611185285) (lf 11611185285)) (node (lf 112163810721930) (lf 8855473100950141190230) (lf 112163810721930) (lf 112163810721930)) (node (lf 1957999) (lf 5682272791614206427148) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 954862086109429812) (lf 9731940489) (lf 9731940489)) (node (lf 1062944631225090188) (lf 8855247897879028072492) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530389) (lf 1130531059214909452) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056429) (lf 8560145015501272629268) (lf 2056429) (lf 2056429))) (node (node (lf 117657878806662) (lf 116557561544788) (lf 117657878806662) (lf 117657878806662)) (node (lf 516135) (lf 9150449850652492824628) (lf 516135) (lf 516135)) (node (lf 1117012018962530456) (lf 1130514568285077542) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3162411) (lf 8781505947684724785178) (lf 3162411) (lf 3162411))) (node (node (lf 990879889489084564) (lf 774702704831594520) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953452704) (lf 1117024657037197370) (lf 12953452704) (lf 12953452704)) (node (lf 61029942616135) (lf 6493920521460625080328) (lf 61029942616135) (lf 61029942616135)) (lf 3277151))) (node (node (node (lf 106507) (lf 1080947482781679640) (lf 106507) (lf 106507)) (node (lf 15637733541) (lf 810733700873879580) (lf 15637733541) (lf 15637733541)) (node (lf 13758931085) (lf 1117015860944126048) (lf 13758931085) (lf 13758931085)) (node (lf 1080995317645164718) (lf 7010483400919983849484) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10134659219) (lf 1116991672963498036) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 8486367059599694495788) (lf 16040468655) (lf 16040468655)) (node (lf 12617996333166656897046) (lf 1130496975025029142) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3318163) (lf 7969687076654419230742) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233353) (lf 123154362794074) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638710399003) (lf 8486466143189543338036) (lf 34638710399003) (lf 34638710399003)) (node (lf 1826911) (lf 1130507971886301232) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 8560054952304818077732) (lf 3506485) (lf 3506485))) (node (node (lf 35736342732825) (lf 918817891968040984) (lf 35736342732825) (lf 35736342732825)) (node (lf 8338874188302428700867) (lf 9150548936441364922432) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 5903651732698609958920) (lf 131407143526567) (lf 131407143526567)) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 1008911880453062800) (lf 8486421091800106762264) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1035945575395639430) (lf 1080976068271882316) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145191) (lf 7305703361494888349704) (lf 16175145191) (lf 16175145191))) (node (node (lf 6346382602072256233604) (lf 1035913685531148316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 9150449837458353291292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 1130485978969063432) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 6124994653782087483412) (lf 2056439) (lf 2056439))) (node (node (lf 117108257235091) (lf 954868683179196480) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174686383) (lf 1035922479141044268) (lf 16174686383) (lf 16174686383)) (node (lf 6510288983) (lf 1130522264061280282) (lf 6510288983) (lf 6510288983)) (node (lf 3227925) (lf 7969849206241004863510) (lf 3227925) (lf 3227925))) (node (node (lf 32437673631771) (lf 126453166194790) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 954868679756480570) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315872) (lf 1130522266879852612) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293511) (lf 7453277332776530870314) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 9328607239) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 1035911484024766488) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50032947060803) (lf 9150593983432754987092) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194667) (lf 6051198665889813790732) (lf 7584194667) (lf 7584194667))) (node (node (lf 1695883) (lf 1008900883591462956) (lf 1695883) (lf 1695883)) (node (lf 59926672416805) (lf 9150620974244193681436) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107619411) (lf 1130488178260787212) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 7969687075554907602964) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957885309074) (lf 1116998270033264704) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170915) (lf 1008905279020417076) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509781) (lf 1130500274499485732) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244321) (lf 6272640667264605274138) (lf 3244321) (lf 3244321))) (node (node (lf 15944730714125) (lf 7822122132363240767512) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592317) (lf 1117010363385823290) (lf 4362592317) (lf 4362592317)) (node (lf 15504007363) (lf 1130531064717836382) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 8781560010671462629438) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 954846692946640920) (lf 188423) (lf 188423)) (node (lf 1351813) (lf 7822194192156302082076) (lf 1351813) (lf 1351813)) (node (lf 59928551710733) (lf 1035951066443415642) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211023) (lf 6272568601973985820684) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715081) (lf 98965106933812) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 963864884029112364) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 1130491477332590612) (lf 121510330671253) (lf 121510330671253)) (node (lf 7449862207) (lf 8560181044298291658772) (lf 7449862207) (lf 7449862207))) (node (node (lf 1677910037) (lf 1117009265149542484) (lf 1677910037) (lf 1677910037)) (node (lf 4228177943) (lf 918833287144243252) (lf 4228177943) (lf 4228177943)) (node (lf 52232909840411) (lf 1130534359494672422) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 8191264180520473935898) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 810731499703140376) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 9150503900445091135552) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 7969660047360073564168) (lf 56631493189671) (lf 56631493189671)) (lf 3440993))) (node (node (node (lf 1155211) (lf 810733703893778460) (lf 1155211) (lf 1155211)) (node (lf 11879620745) (lf 8855247889082935050268) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 9150666050922397696102) (lf 1695823) (lf 1695823)) (node (lf 62129856913457) (lf 6125057699778824273932) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403111059) (lf 112159514787898) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 7822338316140471222316) (lf 12819226791) (lf 12819226791)) (node (lf 135804653084887) (lf 1130512368188047382) (lf 135804653084887) (lf 135804653084887)) (node (lf 3211529) (lf 7010483406417541988374) (lf 3211529) (lf 3211529))) (node (node (lf 84122774184073) (lf 126453166162010) (lf 84122774184073) (lf 84122774184073)) (node (lf 32439015923739) (lf 1008905279020679220) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338079) (lf 1130522265537675312) (lf 6510338079) (lf 6510338079)) (node (lf 3227961) (lf 8560262117887677497380) (lf 3227961) (lf 3227961))) (node (node (lf 87045020344130017658339344) (lf 1008889885857628184) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13758931139) (lf 1080969471202115648) (lf 13758931139) (lf 13758931139)) (node (lf 135805189808295) (lf 6125039683181291503624) (lf 135805189808295) (lf 135805189808295)) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 954846689926742040) (lf 2885984291) (lf 2885984291)) (node (lf 7047012421) (lf 9150621000632472748108) (lf 7047012421) (lf 7047012421)) (node (lf 2040041) (lf 8781505937789120135176) (lf 2040041) (lf 2040041))) (node (node (lf 7527046286980775231620) (lf 1116978478823964700) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95669055742090) (lf 8855392004271011168284) (lf 95669055742090) (lf 95669055742090)) (node (lf 16175079629) (lf 1130496974085505032) (lf 16175079629) (lf 16175079629)) (node (lf 2056419) (lf 7231799298206673846292) (lf 2056419) (lf 2056419))) (node (node (lf 86321931657349) (lf 105562445135936) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751766673) (lf 9150593961442522431532) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973401625) (lf 1130494776672829472) (lf 5973401625) (lf 5973401625)) (node (lf 3293463) (lf 8191237156723686408214) (lf 3293463) (lf 3293463))) (node (node (lf 50031738740763) (lf 1117019159478976523) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592287) (lf 1035933474257109050) (lf 4362592287) (lf 4362592287)) (node (lf 15101321433) (lf 1130514570432561222) (lf 15101321433) (lf 15101321433)) (node (lf 3195211) (lf 8560145027595900534826) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 702645114081869848) (lf 2483134469) (lf 2483134469)) (node (lf 1315075282931302404) (lf 8486511163792654336024) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 99739700883462732043010058) (lf 9150666041026793046100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194605) (lf 7010429357724455305228) (lf 7584194605) (lf 7584194605))) (node (node (lf 927837190414745734) (lf 94567328989228) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 97318390292621) (lf 7084360466799689891884) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 1130494775330652172) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988130267224) (lf 7010483405318030360596) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1237015) (lf 112159515033676) (lf 1237015) (lf 1237015)) (node (lf 3557072917) (lf 7527136372163099492404) (lf 3557072917) (lf 3557072917)) (node (lf 123709622509721) (lf 1130525563267301412) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195173) (lf 7010528444612839030810) (lf 3195173) (lf 3195173))) (node (node (lf 10478020865789331144716) (lf 8855139800492854706200) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35738356162593) (lf 1035951066443415610) (lf 35738356162593) (lf 35738356162593)) (node (lf 15637979301) (lf 5534653800828964536328) (lf 15637979301) (lf 15637979301)) (node (lf 3424599) (lf 8781695118660283990078) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 83572212580376) (lf 1237127) (lf 1237127)) (node (lf 12148056197) (lf 774704904928591900) (lf 12148056197) (lf 12148056197)) (node (lf 1495254455082844172) (lf 126450951569498) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 7449927759) (lf 5903651734897633214476) (lf 7449927759) (lf 7449927759))) (node (node (lf 1319057) (lf 1035926879402246196) (lf 1319057) (lf 1319057)) (node (lf 4228243499) (lf 94565114003500) (lf 4228243499) (lf 4228243499)) (node (lf 990909030104334484) (lf 855765300913094676) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 210014103650366) (lf 8781623037976501747732) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1677910025) (lf 1008923973604081750) (lf 1677910025) (lf 1677910025)) (node (lf 991285) (lf 954862083089530932) (lf 991285) (lf 991285)) (node (lf 1558297154224209946) (lf 1130511270018580522) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211569) (lf 8781650062872800903194) (lf 3211569) (lf 3211569))) (node (node (lf 2080595991) (lf 7896017195049270280216) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 954868681233039424) (lf 13624713411) (lf 13624713411)) (node (lf 13208364209916567142438) (lf 5903633718300100444168) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 3408231))) (node (node (node (lf 1155085) (lf 864776899422322716) (lf 1155085) (lf 1155085)) (node (lf 96768164659336) (lf 954848888547131420) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989319) (lf 137999447662624) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792527921200) (lf 7305658327697637818380) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 14161240211) (lf 9060433978) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 8486421102795223040044) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 1130534358420930582) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178765) (lf 8560009908611962896406) (lf 3178765) (lf 3178765))) (node (node (lf 119307280507017) (lf 131950724382810) (lf 119307280507017) (lf 119307280507017)) (node (lf 11584825526706189451290) (lf 1116991671688183860) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376054863) (lf 1130511271360757822) (lf 6376054863) (lf 6376054863)) (node (lf 3391803) (lf 7305766428382346068006) (lf 3391803) (lf 3391803))) (node (node (lf 87046201075363972785569808) (lf 1116976278525132824) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 13758931077) (lf 1035933474525855808) (lf 13758931077) (lf 13758931077)) (node (lf 9076843046387410583718) (lf 7969714090555602108424) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p36775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x114361868d1af640542e88d770d7a31d43298c769597330c35183451a6e0ac48828d730bb22b2c1a9835d19e205ec4e8510599861b443679037200635d46b884750c52115458051038da21b3c34f86970bf6180c30b9037200212ac1068475008e01aa880c47d090243fe6ba90371ae543f62418485090e35d46b9862907ae155c22250fb9646196459350f9917e196445e50f780ae00d4061815f212d40ae021902a800b01cc15580c7000943d681b8da2a1e7344c81b8d14a1e31c04877c81b0ebd43b603e90eb890a02fa874c80b0e35439e06683c12139439638d880b0e191bbe3778764a1c7438c68c81e719cd438e0ef81e319f943862138d7a800b0b6c182909d0eba001402b805b0dc233bc67b874f206e0a5c3148cf8a1bf01c40398d08a1bb342c0ef8cf0a12b01dc0e49094a1b71e7c22050d990321c6284bc0670156425c37a50d78cba02aa392c7f10e491e8e06890848147028c3d18d7d05da0c6c1d747a38f46028c36782ff0596435617983b2a1a714040a550d185ae0164865d09d076a0eb2862c2f7076507160e290b48f47431405182c31afa1e8c65880cb00aa432c69882c11ada0b5415283ad211e0ecc1da82f71aae0c143b086e90df20d4c67f90d1029203bc672803702d2019a868c05502a205d4033803719c91e8e8658d31218a012c3d1826d1aae433c0bd835319fd433e02e806aa19b0f0418250cb83d642ca864c8190e85431e40d8720a18b028c86082ed075e028c18d90c18d9e0b34168807b05e643023d1c0a30d9e02b405883af063e1e8c16690c385a2430611482a28f47028c05883af063e03441e740a3a13e35b405190b3217635f41558cd101a2427c6b690b3217635f405182ab19a201dc1538d430096025c0e28d1d0362028c84f8d6d216642ec6be82ab19a201dc1538d430096025c04d87a308ca36bc2ab8fff1b7142fe40c87908f4735f41558cd10f4611946d750bd90361c2a3d1cd7d055633440e48ce501ce01cc2298fff08de36e46ce909303c61e8a85dc2ed078a0eba3d1c3d5034610fc39287f10f4542e639981f8a16f02ac84b8732a16b01e40d550b3875a0ecc17683cea1631b8437a8066a15f03bc0a450ad8e6a206c38a50ab88a610fa84fc07b213d42a602090a782f601aa852c4650899428e377874a8fcf20bc41087e6a1431d2c05586ef0e21427e179829e8dd701e484140a3875a0ed4846908f076602d405e82d305ee0bb41798d571afa35b402c822100e61bac05183050eba1b843a78295213e36e42c590a11a3a067c0eb81971a62082452c50a1835606bc10480f71a62076467f509f83ce078c67f8d1d210703dc0d746eb876a1bac6988fff1b72424c84e80c7019633446589083012e080c035509d860a426e055875d212f206438446eb819a0c143ae87630dc21bac38487390156424c6dc858b0b2207ec0d890970356347284cc279079d425e0d881b3036a339466890958092025a849c47f08f642466d390371b5d423e05c83b2a11b02c41d9508b8d2e422630f86c2a10f135409c47f98cf61bc637887f8a10b0f3c1d750838d9e1a7c02280470b8d420636d8fd79fae1afa83fc255068941f603c81aea0f71a8434b8415082e124c282507985f60eba83bc48b0ce141d6297860d208141ce2b484d8a0e314e4362408d8ada0232379c6f3102d41be1939064a0db07c42cc506b8c161afa834c19d0375419e31a86d48ed3203c4108768a0cb07ac1e744ed881213b2831c22b0061418635a85410d89417e09784daa0bb16543d888210fa9416e25c853b20b315ac09184da8ed720ac4168766845b1b34116876aa0af04a41a34805900a1a52396c72d0f67204c3d946158c2a415635986c2a0a71f2c3ed8784a0a31ebc3e1c82d0f85413e276904d8f5e1eee41687ba8657204c3b5431986560c6405f408d840e02340e8504b8a3641260a184eea08f1a7c7f650458db219e4821c82b105a1fd2820c6bf0b2a12be40888130fad129e25380b3095d40fe35785110966131281ec017005a100a81dc2f3053940e62b2821288930f94224503780fa12341f28450a06b05d40778132a0670c243a1903190321d72817c0b3042540b603184150d6e104a815c05d01ae060403550298fe21c72813c4150bd317842f486aaa04b02dc05d8030845b204c411422b845608b4355502380c6123420950218d6a162280fc0d702f6084280ec497017d406e34c86a50a09406635986c6a02f035c0bd8212a02b035c02e9013830e01aa808cfff2011403e0578216a01b193436a450985de19ba224c07d091a1122281c5090d36140a805c5a70da9402665485571959401e12a85c8a00b141428186b720053fde03e83df1fed400e243806307ba1052800c48709593ffe2d18ffd8912162a7fdc05d090e10527fcc05d01b601aa7fbc461090a11227fac48708253fce25f84c10d523fc61a28fef84be092c0184fed8ada1b527f5c4390c723fa62ad8fe78d9a1f0c7f2c82d10393f8e17a829e9fc318e421c863085730ae47efc6cd0eb21fec4124fdd8aca1b527edc4390ac13f662fa8fcc9faf20340d4c82d105503fe07f81a89fab12ec25e80309fa73f4c31d8255171d3f4e1288255159d3f4631f83010cfd3f3e19a839907020de27e6c22f05e209a27e5c51d0a5e2f9a7e4cbef0a2e2ff235fc6ad0d7d) (ReplayFast.packedGroup 6 0x120c03a86e500b22c746b481e30aee432a372c05f0182033406580c71a42327c8548cc08aef2c746b4855703c601d402c86eb054a15dc05580c10196031c64f8cc1223644822bbc2a500ea0164385870d0dca1ba4390879f0e8e098c005800f211a0ecc0d1843f016a06c42298083013a3302160c07b05e60a7c15182c104860a04860805f0d9e0104067827b00d60b2c0bd82f3210907b60cb8b1d0dd6028c05082db218a07b4181862912f234142bb8d5292f301cc02c822115960a5c3a287ef90361d422bbc0a3218a02840cb81ed060618a414586cf0d3e1a5c2ab8c5f163217ec30c82cb049a319c1af8b7a860701cc58e90370dd6017c68a8d4f1b56078c24190d10182033406580c71a5232a48548cca83db01cc58e90370dd60b6c15282a7055607b43398301060615dc68a8d4f1b56078c02c8acb090642822bbc47d0c521fbc2bb80591b6225e22bbc47d0c521fbc0398aab00ee15dc37487471596341469980d5090e155c02584ad17ea025c4c9c209079d15de03b870d0156078c2bb81dd0afa340c62c8d0117ea012c06a8209012d1fbe0398ccd1a7e354c03b804b00b2035404d8acb08a611bc3a28d990dca0f5486d41ed963a1bac16d81ed08fa18a433087ef0dd21d1c4c98d531347016456549938d9e268c34686171326405c62f49a39346319480bcacb1b63155c68241ed85560a9c1528073163a40dc16d8ccb1a9e34f46d580591596012c24187450e8e1b9437487210e1a1fbc330828f03d92c76249910283db01dc81b86eb1a2a0b6c06a8487012e440c0d88dab0906078c05581a1019a039c694909519c5065e37580a301424314367869f0d2e180c0cb81ed163a405c6d890d38c3a1a3280bc2a7054a01cc84182db223e0c04181828f17fe317c32b80d5214a405c055819f0afa34647ff83cea02f01dc03990830e161c3437286e90f3e1d1c5658d4d1a9e34cc1eb8441009644426d8d10d18e52c76367819705161d0c0f6819700e6431434b869f0c061bac05080a3162e2b7459086290cba03548528d4f1a2a067c0ce90d114ba0334065911b202234a20f6c19700e6431484186970d3e180c37580a301420b6c36890c11b62074480b90f90556031c58b8add0766297405e819d21a634146808b1d03da434287cc073197e32dc65d8acb019a075c85050d3a1f22c5c56e8b2121f62974314849f033a113468a501788ee120c24091191992368c03e844d0556162c24f90fa9b63028405190171b62120c2408fff1b45405e375805f0d421a5c06080cb018e32447ff817b223601ac80b80170b52434a6d8d08d2182065c86286970d3e180c0508db1014543ee590865321f536c684186eb05b61a8434b8fff15560aac58b91270d8a14045928b130af214746d84aab80e632fc65b8ccd222e2b2a0cbd0c521061a5c34f86030dd6028c05082db032e0b046b08c9f0902032c88e8cc1006a10942108d651abe3fdc6b18aab01be449a555ccc11a12437c36881d11a4206d48928ab308722aaa893c6eb00be1b440be85a9042642bc0e9512583ae06d4055808722471c2440c86fea23b44740cb90c50582327c6b080770842357c06a846f009a026a88ec197218a0b04367874384a20b2a160c07b05e60a7c16090c0832f017c0cb807b05e60a7c15183af21820064067806b02f60f3a0cbd0c521061a5c34f86030dd6028c05082db0d9e437c6a28d091ac2120406d911b032e4474346827b059634d410e82630e861b843ae91211982031c15a8308a24301dc0208096832f0b6c36786771ad609ec1658d35043a098c3a386e90e1a447c0cb86531565065e0cb819d01560c0c58b511f8ca62f1288ecc61178e067455a511b80be1b4488d806b02f605dc0e7511b8da2010402181d2a14b1214852511988fa12046cf51178e8e078c88ac6e922271c3405542c180ee0bcc14f82c104fd43764058794a16735ac35e8d64a107016402d8d4c9597088413140a1a18a028c5659083018243740508041216543f62ec83d7081542ce02f90a7216502866a390d51ab208843758d0b00be030405082e500b232840648d231ffe09fc6bc804b21fa1b943a282630b9617641d98d73017a400c20c8d7109f610a46bb50fd80ee44043a8879f21fa42946ba86290aae0a5c22182a52223114c04d50a580ee429286ed0c521ba351a887c15100d544361478bc6a20f0f3c1d6510587ae13ac2055083959601dc8628d470146443486a8d59076602e405e90dd0442440417280590dd6342c84182630b9617646b99037220a35d405586290e161b943cf91031af2155c22283d10829420e3758d0b22020b9402c87470dd21c34055908303c6441c691510d80e201cc6858d5920fa0bcc884c02b054543761a98cf09a6f07146914acb814644048628d4705ca01648608cc3213e01bc6ac83ad159634dc05583b3016a02f48418d23221233c486e81e7216a35e4885c2090b1544263758d0b03c6441e7ff8d78a107075c0ec8d0b210633c2882c6eb1a16078c6bc910389fa163a69bd08f044201bc17280590e121c2c38686e10dca1ba437a87510e8e098c2e885d91af635cc81b8d750c520a5c1588d3704f632841a9803500ce33c40a88173029a13ec6bb4acba11e42341d690c1213e356466190c51a8e028c3678697018a030c6918ca1076602f48818acb04f6)) (q (ReplayFast.packedGroup 6 0x1e8c08891471a1e2434152839d17420c5414f8d09227a0d3c681914d1a09451e35186970dd6451c5d0839d19e60d6c1b1835316722f346a4834504de1b0a8a3c6a3121a0f2c0d781ab01e2080c1a389fb06ba2ce23d1c1110f46453c15286f707922e841ce8d6f1aba0f0415591471a49453e08887a31a1e342c1e483bb1741427e14d87530ea2202c40d87470ebe2b2c1ce85cb061a19cc33347a3854a427c8a88d091a160a9c1558d03196e012c89783af121a1e8c04b83cf0406453c4fd5151a25e243437590f9221606ac1d78cf119ba0f3c0ab820313f5453e84a8cd502d205ac64c90151a2d453634f86cf04720a9c2e182731a1545262ba86dca28b1a7c367913f84d644fa088c3a5228a1bac8a18cf3229a4524088514da286452e375914186a633ca38acd8308fa364237bc07922810446375914319e6015c03c82a50d2e35248a58d3904da089c137826b19460a843618d6f2266057c6ae80cb0556019c66386f72262206c670871501ca04441ad835f180d452e83e86a304720d148a18079054a1a5c01580f1054233846ae833f054e2d2c6b7836304e61b0c5c85149a28601e4152835307960f246a4831504d6071414f8d39198e0ac46ae5147838a331a8a2c3a51a1e450e89783b2a2830a84015907ca2730e9489c513f84e6170a89ec397079209ac89dc34f1a0944e61c29137866a0dea89ac2a71a05044603c913119c204440d881aaa26301e4898513380f200d401b8cc719c244c607881c7035944be17d82ed000944b619a83a506f54256068909499af05640aa8cd7038a32ca40ec81d0d9944ae17d848b22531a04336482b905a20ac36e51279a1218a468a5009a012326288ec69f0d2e445e338866d0c2e17fa888c48b017d443616a82d71a89442e17f800522070bec1d940a188fe11ec05050fb819e448287cc0f120f943de87b90f9196606cc65b50f9837206d466a50f799ae34040db8cba99eb02ac85e87508dc333d43708cc0a1e3358c81b8d60a1c711346418453006a021a84dc80b0e8d404e06580c7192133d615a82ab1a691be639b86e990161be2181c05906050ab63148d4e832f11f424080a19a9e40dc6a64005a18a028c0508197055a33d40028d4e8583138c275858f1aa5001681b8d4d090233b488383ad07660ed405e82f30582351400286e899eb065c8479107211a0ecc05a80bd213640dc228801b07be0d4c67b8cf50842107464b901319f5426e0cb82ad06a633e2842c65306191df6416877ca02f17442ec8da49b63037c2d48218990701f481b844d08ca33223cec0cd0196326a372c7510afb43bc18442ad855a028c23e81970142441c1d6908d07660ed405a80bd05e61b9467786290afa001465a81c519ce320c15282a719d6012c04b82090b1633f42ab879c990718a403a82db210a25e23cec6a30406072451c834706ba2dea2bec0a3032e441c1d982f30dca33bc31480bd075a02843ce90b5038a08248608cb50b160aac67e857d16311e760cb91071ffe438a372c35305591b861538cbc855b028c23e8075032e028416d90c50d9e1a7c34b8c8319da43546a28629220e0eb484683b3076a02f415682c10dc2001464e8cbf04f6071434685fb1aaa1b0c682867718e631945e58c790b9a15641bb837106be3f4c7f246e180ae032c0af80ab213a43dc38482a5197e1b8484a86f519b20c0e01b80668583077c0f38d051aa6442c85a42ad9a8a1b3c35182cb1a6609fc1a282a7159a0d7419f89d3030233620cbd0c50582065a154cd4f0bb2367a0cbc1970dd6028c86290df0dca0aa415683031a9e19643ce4c8ba1e2022262cc81b0e012aae84d83088f3b43140508aab014640dc6a685cf1aaa19543ce4aab818e1ba23cec0a3218a40dc6a684812106028416d879d06121d743708db116324294860479d85561ba68528cbe8607028c86286eb032e0aa415686e521be028416d80590ba21e7481b8b1d060636b46d582a70906078c69e827b1952032c374479d8146176411080a105b6367c5558c59052e1d3c370875d075a0ed418280c70f39316632c80a29557028c2ec80a105561e768528cc8855b341468a85d9206e344a154c6e50dd6437c0cb85cb014243140518629055234142e885d91a36344c15682a71a0609ec64c805f090e400c20c8d1109f610a468b42ad8442405a154c0a30dca18a423e86eb21be065c05082db218a0e5c6458c591aa62c748418d4d0b9e0f5c6aa82a9055a19d455583090eba1b843ce8db108892aae0668fff1a3d0aa637590df0c5231646a98b1d1a9a173c8418d55190618a423e82db0d9e2aac86882a906e236c456f86e10596093432a875d16720e241834db18e121d3c14b8299043e067c69980ab04f6032c64e4c8b81461b9437590df032e02841cb85d91b62421415682a921a2322c58e8c8c9fcb1a543668fe51001436e35690d18dba432e3668fe510552aae3678aaaa153332458e8ccca10b0884314901785b60a5c3a786e10eba0eb41da8655060d36c60cb80a30dca18a462cc6cf0aae2aae32a90d318c9208e41186cc8dcb1bac86f81970146028416d90c51a8a342402c85d91ac240dc58e86e51ac635a423e81e30dd302ac38486e10eba0eb41da8655061915de06a81ed8096025a0cbc6eb0146028416d90c5032e40dc58e81ed058235146b48d091ac6) (q (ReplayFast.packedGroup 6 0xed418687610eca202c3e887470e222b2c0558d4f08fe46146cf52018aae4494245866d0d0a1a048f9920723f647fe245866d0d0a47cc8ff9201017e0184031911ca40335d43679200a40f155c8789205884e35aa8f9c07b054600848f9520386ae353a900c07719960b3415588a4a3ff35d46b183970d9e037c06a8d29079a47de66582cd23eb0aac8d651c780fa471c22651f38d9e01ec14f82a3017e08a48f95125a24a47dc05c82fb23ea362a8fbd1f723fb0ecc6c551f786ea47d46b48021003a0a8a892c19d033e01c402a912523ee0b4c17782fb05ea46bc6ae91a51ade030c01a82ab224602128fbc48b0cda47dc8fdc07d089a114425191f9804602fa8fbd1250aae46e61d98d82a24b155c1ba91250042007401180b901760a8c8dc51f58d9e0dd46b4807b05ea0a7c1518229091647d28e3c4a3017d44962ab86cf06ea44948e3807b05ea0a7c151822923e2367c24391f58cda02fc34291f381aa0b428f8c07b05ea0a8c017849108a147be33891df8b960f6a892c3750aae06740cf807100aa101423f912501be122c8f68d63231201f422680c3006a02fc229808705a6448a892c47f080a155c0388055091647b46b18d21231201f422680c9006a114c89282d305b2477c33651ed89161a7c34b807b22b20bd488b51e7a2d2479a8f5c66d230a1a146b951e99b7213ac67f51e79aba47968cc8d68a3c7429466851e19b5e1b5c6d551af9b16331c2ab91aea31335a466085572311477e3428d58a3bb33fc6c880e906ea069a8edcd27223206d464151d999e633e48ebc43d2375460e36b91828e271c4c05551c186ea18a42ab8559087a0a6414d8441191a0e4c8e051d599fa155c67c51d39b72155c84851d199fe11f467c51cfa2d235848c291caa39b473416f82e11b0246146c851cda2d235746b091852301472e878847d1ad947168c091c4a39336046c590370aae360a8e3d0f10aae35a28e2cd5d05c236428e1c4530899463e0aa81449a8301540ac81449a5f109c02a826b04e635048c78d2ea383089411186411fc946fe08891271a3946f66658cd10aae46ee3148444a3030b7c8c051b988a2358a8dbc3931fc910f616f8375001a003c0d3843d053546d636b8d78a36740dc6d5518f82da463a88cd1191b4e11e46d751b18e1202aa8d7d0a51b0546b61df837515a546ae8c382d91ab946a60558aab0e1220643ae917d1aba0a9c69c51a784420f6a879c47b08fe43ca8d2c47b08fe360c8d1d0371b0146868d082e505ce35228d0cd5705c6364287ad0f51b55467e151821b04c5467636b8d5c87b3176456543778c522eec14b8443088a0dc41bb83d8a14318a45dd43dba142098a1ecc64107b20f6c7f2519b8fa21d2c13151998dae35b28bcc47d090245e28cbc6291ab9200e41088030d2946561d28b9aa32701548c751918dd21d828c7c03900cd46362e58670a31735b415e8d42a31342946b150b180aa42c28c3c2df05aa35ba8c2c5f50ce1460e3148daaa26300d401b8cbf226233628c0c2e71ad945fe8b486cf0ce61a342fa8d611ae6349c6c082df019645f61df830ca2f70d446c150938906424a8bccd29206e349a858d0b10e1145de6b7835719e145d617683b2a2e70e745d050bd802202ac85e86e2a2e31c4414a87578fa21d5a15ec229057945be05e84ac8f331e2c3cc42bf80ee0afc14f5123a24602aa8b6c70b015545ae6ac83751add45a603d9158857b01ec15e82a099f734ac67d516786ea0a528b2c4b70ae215728b1c2ed075d45860398294a2bf0e241c08b38a2a7454c055515da0fa03c40ea4cd7905e1dfe410877e835701e40d586d120fa03c40ea807f0dd6335c669816519d1456e30886c28e0f1d5c3e88706858715cc83a41ed80ee034c16181eca2b308bc17882a2a2af07ac1e551558d9a203c410881ea16f42dc0fd51538fe21c3a695cd2b19d205bc64b4d2b82c2057464d4cfb99f634ac0ac8caaa2a30e5c1e5514f8d0a19b2379c6f30f6d451e2578598a28720bc3e2c8210f8920464098810a27f1c4405550c19a1e1bac6795031a17643024bcc7c10fb620d23d8c8210f6115f60908346822304443d19143228e1bac8188cf3229e34940ec80571ade44fc36881af035600ac00f802d01e207548a98d5d0afa25e46c8915108ee11f42288d82a2a30b5403990e692f3122c06a80be8afb35bc6ae82d500e6033489f80bd08a2360c8a882f91a9225e411085cb052e199c3a886730af945466b78d5d05aa01cc8a88d90a2a71bac67981d900ae1bdc1518095017a0b4c17a844d1b22360c03a915188fa439a8a7d13f2062453c3758cf300ae35bc0d781ab038a00ac01680f10362331c670806f018e00f4042870110361c2c8a882a3017a0b4c17a84511b22360c23e80ab1ffe079c6c551518d461b3c1668af1068e0d6c566514f9ade0ed41e681af0356071401580f10362331c670806f018e00f4042870110361d7c18282d305aa0a8c6ae5031873a40c28a3d1431a1e0e748a18d0f0f4640c61e491468e9f1d3c8188304a29b2b7c1cd8af0a28f0e945d0513f8d9e01ec03b82cd117d1e8e08891430f4544f689783ae8f4744f468783a50f4544f637587a30d3e1b3c1d28cf306a644fc6a447a38d462b7c18d830f17420ebc3d186eb073a33cc1a9835b1a922ce413583448f470e746874111a286) (ReplayFast.packedGroup 6 0x19c11d80e702a20cf4212842119b235448438d4a997b0f5c03d805501561c3440587950bb2102c271858f017a0a8c10d83da98db01ec03880550156029417482bd057e0a7c15182a50042086c6369211197a367a908c4931b5b038405f4cbd8e16206c371870910321bfc03880551a76332401c8dac98db01c402a80ab0e16206c371870910321bfc65e80390af6353c65f83d718d915ee02a857a997b1c2c40d86e30e12206437f807100aa34f465e83d7006a31b66368084a41f0b9c03881e100aa02ac386880b0f2a358c6a2920f1ac22c743a9520f80aa0f5c2ec840b09c64836244858ea40f02948c68d6d00f645646ab92072417369c58e920986ae33fa903c4251b6a4816244859f0b15462e38488190dea35b403d91591aae462c174919305460544010802b06ae052467f518d892e46348b482f923c746143388d610bce48128c6c497213e467c8c69207235e47b46b051af880a11e48d7519f85b20b8c6a3518da13e125c0f0807100aa02ac386880b0f2a1d1c8f192091ac2467c17a918ca413125c903cb1d1b3247e617a91f2a33f01546a68d6100f60bd48cf51e3892e163c271858b00aa47041eb840b0b96109433882f52387167c6b251c1880a46be8f68d62a13f125c6dbc2ef229d36666a2875386ae33ba2bdc5d907b511960a8814c814b119405282b7a06e368c2108ff71b3102962bd84651b7201c434f86971b560adc06080c90196030c6968d79199a42ec03b8d8b057e35a431483751216029417580bf090e368c13985f91b6e173c5e240a5819635e40618ccd057e35a40528db91aa6088414d875310161d1c84f86550ba22f2c892c68b1b6d427e052805515950ee66a98db90d3e1a5c6d1860306ab17645e242bf85d20afa15bc4651b560adc6c5857b22ea001215bc57b08ca36e423e807100aa078417380ab0e16206c39087510f3e0adc8b48d690c520dd48e0829b0016068215bc57b08ca36e423e807103c2015417380ab0e16206c3a88d53056e35a4314837504420a6a15bc4651aa615ec6dc847d00e2078402a82e70156156484f8d79056e19cc1aa80b1017a12ac22983b88bab189c7f243b988fa02ac385881b0f3e194c32a8441001e0f6a1aac07b00aa0a8c8f9821b090e0f6c2ec8da2856f01ec17380ab0e1220643ae8c8d061a2aac1dc82a50542086c11483db1a7e17541aa82b71fc9427e03d870b10361b8c38488190dfe1194038805505d20afc14f82a3199a0a9410d80351b5b4494042843718db066c00844658af6427c2328c6d1b5a470c06190c5235d470e232857b213e31b46d680a305c201f484981e300e20154055870910321bfc8f190c51ade470c8d75115855644528f1d09f18da471e1758d949b5b078c0388dad05d6481c6d682eb238d36b66d68d95238f1b5c84982df00aa02ac38488190dfe35f403e91e323870aac2429115a3864492636d09f0af631b48e39115018646bc1769206a22b15ec84f846518da471c051807d017a11441ef82d3206e078c03891f905da483488a91fb8bb210846a551f9a41647228e3c07d017a11441ef9037238d36b606186d723c531b684f8c6d1b2a481a636c4650af647e405182e1213e40dc84981e300e20154055870d1016482490682e100fa15cc7fb848523f611342288023017e36b425086590caa31b2906c0051b0148266ca909ea3f315ec84f846503c601c41ba86d723f147ee24291faa3f347e406191e2a3f3355c11082df206e01f4849805501561c2c40d8751052a36546be918905560f7c6688467089d365603e848501c247e4228446588ca427c03e8d95241202f4179845123920f7c905c4211afd48266ca909f00fa0a8c01791fd890a11426c8c6530caa447c0ce8ab28147028c6c84d9588ca35741d9909f00fa02f422883df1b29119623280bd23f9481e8529200a3fb15ec84f903700fa11441ef91c78dae46266d384211b39119684f857b231211948b49198a31301f406080c323120a8c01090ea88cb15ec1cb91a1213e424c0f1807100aa02ac38488190dfe1b5c2325125806a0222232c07d00e235b414f82a3054a00bc114844f1a86114c23280390112334284fc557224a427c2ab857b1b4946e613985f8a24b15ec2ab8da52371427e8978d829b4b1b5c6d74711869e353a2bdc57b0e2201f481b849108a2368c1ef84211b31366e03e849108a2008c3b2d1c70cd91c462bd912500e201546d5848b0e220b4c17782f905f60bd46bc8d531b1635a4065822103c21d946d18d9b0876427a6cdc48b00aa0f6c2e5866720061a046cc842b1b6d1d96245847907b6172c2e986670d0236da388c48b0af636ac89280710cda1a143408d7923e636dc6b4871105aa032c33885cb00aa109c6d191851aa6088456583db0e8e10ec405875305351c460f091fc8af71c4417a82f905de0b4c05e80b50aae078c0388765206e113485284611b2a48042bd86811b36364c2158da49b37109c2108d9a8af7015433385cb222a15ec6a6511580aa11fc88a8daca403032c0618cc29b5b01543a384211596352a6cac55721e210846af476585ea0be417782d3017a01546b18d751a9e032c2bd86650d0236b42138d9f200610ac6ca457b8442199c2e5857b07b51c462ab81e300e20154900848b0cda19c433986850b9647cc8fd8d831ac635d41d780cb05aa)))) (q (q (ReplayFast.packedGroup 6 0x6647ff8d291a4a0bb46ca419983361014112823f01461204038918500aa02946a5879510161c340558199033e075c3c888190dfe065436884311b221a0c03f8035010e10e45428fff03a1352e2c58d4b07a20f5c63d91c380fa11428c2c2d305c20b948d08d4500f603848bfd08f017d352e240858f09c6162c02a840b084a17646a54bc7a23e2f1a871c2db05ca351a0cdc0a50336030406480cb018632046cb807721c612246d48fff1a4e347c8accb1d06ae33a2871c0a5033603240618d9700ee032c640868306ea03041128da9214a36426d4c06105d602fa6cbcfff19753646202869f0d2e08fc3018fff1a5234c468f862906a932067ff8d228d073ffc69082bf19750a666b682bf19a108fe34f869722b1088e39087510f3e088a0cdc0a5047e0dd414c843100fa40dc247844d0b16066c6408683238e45fc8ef865d21211a0e03e80a5091e114481b858b00460a2c0ca86d10d9e36443418d73190601fc1558fff059a349c0e881b514a5364603e848f089a40dc21881950da21a7c34b90910c06320c03f8fff093e476c0e88d91150d32060528299179701f4247845107be1c8c2c5419b814a0a64247858b00fa11441ef844d08a640dc11f82df03c201c402a80ab0e121c3440c880b0dfe1c6c3918d930076066c6a891c71ae6320c155808883370a6403e80a5091e11441ef90370b160f4411f82df00e2078402a80ab0e1220643918d9300761c2c40d86e30dfe0884008819b21c51c8e21284210b3e365a14cc23f06ea0784052807100aa320423b858f0b16138c2c88cbd0532367c0318b1d09ea33e46d480e902c2051438c871b1032202c39987230342242c7ff8d2903fa06d41df8ccb1aea01dc175921097570be48c2490ba40633e214cc0a5047e320465e84770b1616442c7837505be0784038806508fa10cc21d8bab121624348e1917f223247bc58e84f50e321c747ff849f094220643f88d3119f62f2c05f87330eaa0bac0fe8299060235f28bfc2f922fd470e486890b08ee47c434191c323f70d5c6ab51f1872e0e745d08fff0799477e1cb8d731ffe349c1e691a7877e2e828bfc49f0cd91a0e34f869705de19b433892110d0532f623b858b08f231ea640c23f05be0784052807100aa02ac385870d1036202c39087510f3e1c6c6408cbd0446367c58e849319f2163c07484e309ea05140b08da8997b320411f82df00e2078402a80ab0e1a202c38d870910321d741cb80a5197a47bc8bf8d51234e0d5c6cf8b1d19f145fe17c866d0ce2477c2f38fff22fd47be65e858f09c601546d391c309ea03a40a281611b69477e17582ff23d5469e0528cbd0b1608fc16f807103c20154055870d10161c6c385881b0ea20dd41cb8d5104420a6c21c83572386469c8e586671ffe127c1e6839d1729472e02a91dea34f0bbc8d351c39b4e2c7467f51a7997a482c02a91ee997b124c24b8da6990308fc16f807103c20154055870b10361e7c3a88721014a32f411182250b1631ee212859f1b51089624480a484470dd416f81e100e2156421e862908820a6c486829908a61904005821f044a088c15281a103620e4c0418fe518f63204025809e9b670aa48d34cbd847e0dd465e8db31b5e0be48ff4db3814a470c05e82f91916162a65eccbd0e2208fc16f807103c20154055870d10161e54385881b0ea21c841458397014a10f4244873d0b1e162c17e84e30816109c21285cb0cce167c3408db2997b08fc1ba8cbd05d6470c8ff8daea38708fc16f807103c20154055870d10161e54385881b0ea21c84052843d0e7932f620280a50d3e1a5c65e8daf092e4566177866d0ce21a0e34185fe997b08fc16f807103c20154055870d10161e54385881b0ea21c84052843d09121cf42c582ef1917167c2128db48e7b0154244858f0b16138c20584250b9619c42cf8db4847f07840528071047e10c403e9037091e11342288453005e0f7c65e846523e20a8c15082e9054a45648488d731b2600ec6418c8b0e79456681b8481231132f6247858f09c601f422883df07a2008c0179037072e0154232915923e20a8c8d082e901561c3440587952312470c65e8d4ca38701548fd840a88cb123c218846521e108fe052918d240e08fc240911923962c7403d915923a241ee1ab8196847f481c17381e1014a01c402a80ab0e1a202c38d823f22d231b46b08b1d092633bc2c780e909c613d40a281611ac931b68b4848908cb162c21291c2847f481c17381e1014a483c6368465014a0784173807100aa02ac386880b0e3608fc6a8c0551a9a2c742498ced0b1e03a427184f5028a05846a8423f80f60b9c02a80ab0e1220643ae8397047e02e405e858f197a2c7427a917720f6421e15082a5073a0c1283dc70d10161d1c02a802f0436098c2e5907a997b01ec38488190eba1bd46b9873d054a0a8401582291a760d5c8c98cf702a2052239ec2e7060a0efc7ff8d26847f01ec14f82a3054a086c114823f092647ca11fc70910321cf469d8039047d119603d82e700e2078402a80ab0e1a202c3a387950e12206437a8405197a353c15482630436003c00183570546102c0338cf90172138c2324cbd80e2015405583d7197a08ec05e858b084a352e2cf8d50847701ec385881b0dc61c2440c873d0dea01c402a829f05460a9400c802b043608a469980390022) (ReplayFast.packedGroup 6 0x352a643c0ed0916321c17c91eb0cda1a048704c8781da122c6b781e1190e02940388055233e351c055870b10361c843a88cdd21fe47e46ac916b236d33760768d6f03c20294038840523da45ac0d381a5084a108407180e701d206c46bb8d7119ba33c40bc805109aa04d28a7c35719f142861cd830ca13f13ec9044dad853e0a946d6507b8dae354a6d6c07100aa36861ce909c9b2f46d42c784fd22ed364e339839d061935963298c5e9a7735bc8da8d7c83db319432c8c6082c335bc36b8d7c81db029417f81ed00c245a417580ed08ee05848e791eb1a76028c07080bf0cba25f269dd093014a34ac1ba8c8b120248420b0c47705d610146ca8db7223103b60f682eb01da07848c290bb1ffe0dda076c1ed05d60ecc07681ed05d645a403082ff014a01c402a8d6123d64734055870d10161c6c69d81611aca364a69dc0a301c2365469d80be9b2746746b64d618912122c39e8c6d191f1b5c6954c6d890e360239ec48b090e369a21ec4871ac103b60f682eb076607b41759169014a01c402a80ed229e4714055870b0e1a206c405879f0f2a323c21e82b70b16471c6368c7b07ae322439e443d80e201540f6916905d603b48a791c501560184052843d1acb0dd44808dac81db07b48b4807100aa03b424591c501561c2c40d879f091607b48b48489056d03b60f682eb22d20294038805509164714055870b10361e7c0768c8f9aba028c6ca8c891b0503b6038805501561c2c40d87510e42029421e8375177610840d381a50dae367400580ed01d6323c7fb82951b4a0e4c31d862b1fc9189e1b9836f0c47189c3118fe49a7725dc6c1416185d645a403080a51a56163c8f791c702c20dd45dd89010c5248446cf416189c601546b084fd09ea33bc6b280e902c20512695cda31ad236e481b8375214236aa15bc0a500e236e46b482b71b5632261eb91ba887b1b5c8c5437783c2078c6c541eda2ea02940f680e106ee11dc6db87150e46468a1bbc1ed01c20294038805506ee362c3c8848903ae36dc2c791a10e46138c0558d810e1a2c744058cf30e36480a1bbc1ed01c232246a480a500e201540f1843d1b6e468405180ab0e16206c3a8879f0e46360403190371b0625dc05f82e91aba08841bb497780f6465c4be47238146352434f8697080a1764301897312ee317c5dc80bf0ca60ba46308d5d06260a3c58b443d83da3524052869f0d2e121c2458d810c06028c2ec8c5f0ca631843458d9083db07840f68477087a163c2c5909f0b221c8c6459037163a13d48e8839d20f601948f78db51ffe1c646958d311032481a645c4770b1644647fb859f1b2610a46d0472388ee162c20291190baf3fdc391443d887a424c6dc848108fa46cc3aa443d88ee36da0f6c1e100e2015421e8489213e4684055870d10161e5438d85d71a96354421e848903c201c402a909f234202ac386880b0f2a1c6c2eb8d4b0e12206439986f50b16164403283571ffe167c0f68b1d19d233ec1ce81fc83db349c6d0816f03f2464c0d881b51a7607b466445d78b16322c8f7443da42a36dc6cb81e100e2015490a8db7234202ac05285d7080a40dc21e921b06ea460c5dd521b80c6486636b8d6923b703848ef443d83c201c402a80ab0e16206c3cf87510e4202948c5909101c20dd4110843d087e24040d2829508a6020c0d882a5013a33422ebd1a1014a1a7c34b86030eaa175c2ec897318be2ee41ba86d70ca635a48ed8c608baf1c2c40d87510e4207840528071191e462c1ba8221177606940d38295177203b407583930c76175c7f252158916468490a84870ea9485634f8697080a180c6cb80a5242a485e2ec83a5177148560f0807100aa02ac385881b0ea21c840528db9191e462c2428da506ea46de1108bbb034a069c14a86250c5603b407591b6a4271e4c8f8c81b0f3d477e03d82e9017d113603e844ca3b70ba403d829f221b0c8c05f50e581ba084a6cbcd530dae355a3aacda30dae369a112cd45057e32fa0cdccc7057e35720ccc1e1014a01c400683d7034e0dd48e040a5814a066c0cc80c10192032c06187911902365c1768077091245fa0ccc755218a44343aa9169033208940cd8d811ade40dc5d591ab0e2a4392886c75505d60ecc17f822503321d5417591eb238e066c38a91de8eab1d5488691db23e1481e39981fca40703a46a051f18c9e00128edd175221b1d543278199033636048ed90370e291d560cd80a3220602940cd82250b1e162c6db81990b22138c03880651a9236046b78d2f0f2240dc58e91f91ffe443469581d71b0633cc6ae90e5087603a41108d410e321c7440c87f10e661d540fc819d0535477e8e690e4a3b74684872c199014a08942c784e3033601c402a8d81163a13d46798d8701d2077c0b090e3815643940a24199814a08942c5819b033243142128d2e9b23109c6c64199833208940cd80a500e201546c880a30902352c871879510161c3405581d7000a1e4288bc69f0d2e0b4c88b4d91880a0294112858b03361a7c34b84251a5e0bec88b4d2f8b3e361a3c8cfff1a49066620280a5044a066c03880550332471c1758fff0f22028c88c8d9105c2461469780aaa30b075c1d98d249a5f1c2440c86f51a5d36468b483b31ab91e46175914e83331014112819b014a01c402a823f014612048c28d4b0f2a202c38680ab03ae)) (q (ReplayFast.packedGroup 6 0x3b40548005220602a60b080ed014a069c054909304760ab41ba8bbb0cba36e47ff83cd1a6210d61df8b9a855b058405490930e2a028c6c590370902322a054c1a702c211dc054806117560be46cd82ad1b0211e46c142ad88ee19b46cd80a506ea47fc5dd8901086a02fc2518ba68153069c0b080a7015211dc02a8065055a160c8d28d491b1636042c787911ffe13f427a84e319e633ec0748d410e321c7440c87f10dea1d240338acb0076172c2bb4583814a03b4232c3c905cd0ab615681a702c211dc23c847f08ca362c6c185d70b1511960b0847f08f203b4052837508ca2f2c65e446585161b3c6d590a5059a33341558ad8855b03b46b78161014a0ab487f847b1af20f567ff83cd05cf0e748ca42ad82c203b423c847f1aea2f2c6bc41a782c203b405281a7212608ec15b848108fa43d47ff8c8b079a45e481b82ad1b050ade0518db91ffe0f3469882ad877e465211dd1011af9069e0b080ed033235740d390f1086211ec8c68d68834f11fc8d784651ad1066623b91f882c303b40b08005220605860b080ed014a01c402a8c87033245a48d580ab0e16206c39087510f3e08ec15682b7034e028c6c090371b0625dc31491bb08860034007845303460a5c0d882a50556331c06a809c834f35848d58c8700e20dd45dd8901034e069400580e701d206c414a82a505560a9c64182e723b21b5c3148d2b163a367a15bc2ad0476321c038805502c203b40cc9169235602ac385881b0f3e1c2440c86ff014a0adc0518c891b0601f48528485222a331a15bc2ad0476321c038805502c203b40cc9169235602ac386880b0f2a1c2c40d879f0ea21c840528375177624040d381a5001a002c07381b1052a0a9415582a707aa0b9c36b8659056e102c1ecc4e30b1d0b9e6728cd11a86013c17343d5814a0dd448080710166122424282b7237a1b5c04b8ce5009e350a156c23b190e01c402a816101da06648b491ab01561c2440c875d014a35b46ae91ab07920eec8428bf48477321c038805502c203b40cc9169235602ac385881b0ea21c8417c823b055a122c3388bab0bce36446c042ad85f20184052807106ea24040d3800b052a0aac2458671017e179c06a8ccf1756109c664423b85f245a424591e28333321c0b080a500e201540cc91a101561c24385870d1032206c40586f50eba1c843a8879f0e8e08ec1ec82ad1b02352405190371b062b2c8dd85cb07aa15de8018d7e855b02941458d612342321c03883751776069c00582950556320c2bb82ad1aad15de6438071014a0dd40d3800101c623fc02a8acb00ce352c0a8814923b90f6611d8c8700e201540cc91a101561c3c3f887cf0e16206c3cf816101da02941ec8d8118da35246ae8063206e47cc6c180b10aee400c6bf83d5087e10a422984191b0e12a427184f50b22160c6c5457780f602ac385881b0f3e172c1ed821b001e0a8421f82a508a62aac33984aa87b308ec643807100aa06648d080ab0e1a202c38d83d91aae354483d43d98476321c038805503324684055870910321d740b080a5191e0f642bb80b9017a172c66e8d4b8cb219548508bba99bb369c8018d9d0852106484f8db4991f08ec0cc80a51ada43c4218920f191d15de03d80ab0e1220643ae83db0436421a1ecc07b1b5a058211dcc8700e201540cc91a101561c3440587470e16206c3a8872102c2101411d857706ea35241ec80a28aef1a5c34f8603014a01c45dd8901034e06945dc800b01ce06c432c829519ca462415282ab00a23344173c0d5012d08ee34b81990d3e101430191a1190e0584052807100aa08ec6a48d5d014601ec2ec8c5f07b6086c32982a1054a2aaa11dc199190e01c402a91a101561c34405879505ce355c6a2823b1a9641ea11dc0bd090a08ec1eb8d4e85cf029407681990d2e1a7c2028603190e01c402a91a101561c2440c875d02c233746b291f30162364c34b869f080a180c0528577014a1014038805501561c2c40d879f23123fdc6d783d705cd359690b8d6c99bb0664643807100aa4684055870b10361e7c0b080b7017a12246d68d6d233a0ada2bbc5d91aca31820cccc8701da01c40cc848b19ba461c2bb8d811a9208848e5866720061a046bf842b1b1915de038805501561c2c40d87510e42122c0b080a506ea24040d381a5001606c414a82a505560a9c2bb8d5f80aa02ac38488190eba472c6c9866699bb122c0768cdd1a6747e46ae4cdd990e0664245816101da01c402a82d901561c2440c875d23f243c46a28d9300e20154055870b10361e7c24580a50cda199c05891cb0956003c8554c8783c2075c3c8837683330664076918702c20294038805501561c2c40d87210ea2321c6a483751202069c0d2800b03620a5415282ab054e15de65f85771a65321e386880b0e8e1c2440c875d0916015456585cb0ba6199c3398681061a0e746c64199880a02940388055091647b488b8d5d03c202ac38584270842206c6b58d5f0e421e7c3408ff7033219b48e080b105cf10fc22984aa82c303b40b080052206058607680a500e201546b781e1190e35f417380ab0e16206c39087510f3e05846b990ff19ba45a48eb8d5899bb121c6b78d7d1b2e351a0b0c0ed1ade07840388055190e35f417380ab0e1a202c3ca870b10361e7c66e916902c2109415b92051aed33766be8d3b0912) (q (ReplayFast.packedGroup 6 0x3b405080a503561bac1ea80a101da06ac375890b0142468406e80ed0356029408882c10aee08ec23d847d08760ada2bbc6f716321bac2bb807500aa0a946d0457799e20d5c6a342c18dd62f2c3aa41ab814a34746898d05014a32040528b1d0b0503b605080dd014a04440769169087a1bac58c8721087a46042029119058206ac63d8ffc835701e40d780e30dd6460420280a50222015434b86a100ea15ec055870d10161c6c244858f0b16138c28385a103560512160c43d00f206bc07880e30dd6101488c80a502220154160807501561c34405871b0af615dc31491e9231e33922bbc05519b615dc6b4457b8dfe33fa160c0551ac633e46718dab00e6055427590e2855335d46ac86291af903b620280a50e3a1bac07680a909123192076c0a10e3a01e40d7802b0d2e1bac20286a10af603b42c7897b0b1503b605091a101ba1c7403c86eb163206bc01580e301e215ec202911900aa0aa4055870d10161c6c16080a101ba468438e86eb05522c64202911901da45dc37b82a50e790aa63508697080a142c34f860300ea36bc67c8dab055213ac4b1473d880a1a5c34f860300aa1cf484e8aab0bb20e6488f40ed8e3a01e43758b19035e00ac2bd84052232015407691e50e7a01cc6d9457b817a15ea38ec0a522750286052848b0f3e028403082f91756344c03c90b5035e02fc0788c6c81431e7c24580dd014a1f3c37580a107ab07940ed80a91ffe33a2050c0dd09161e7c3e780790dd642d458c81af003e03c464182f501c6467c02a80a10b1e138c3a98d4519da33646a7807302aa051438e87f10e1e0f540554753891603743cf87cf00f21bac0d7801f005a1d4c20a87fe8ea7122c05080dd0f3e1f3c03c86eb216a2c640d7801f01e2320c17a919f0ea601cc11091cb229e0f5606e80a5022210ec1ea40a181ba122c3cf87cf00f21bac85a8b19035e007c0788c8305ea467c02a8c871a8a44c46768cd91aa601cc0aa80a1212d321e06e848b0f3e1f3c03c86eb216a2c640d7801f01e2320c17a802d233e1d4c3ff8415229e088403991cb08f60d5c67e4c83817e31b63688c6c8f9f467c0528d151a2634143e7858f09fa32061ab8ce68f9f02948fc8d09044201d468580cb015234648798d5e8f3f122c36887cf00f242d40d7801f01e21e7c17c80bf18db037c06a81d48f3f122c20287cf0dd6319406e8b190f3e0bd4076890a98cb029434b86a103ca076c0548ce90b1e162c62fc5a10a0d2c6606480cb1a6e4802076c3d708f201d48cf8079035e03c407186eb00aa02ac384870b0e1a206440d880b0dea1b8c38d80ed16320b066768cd90582463a58cc079035e03c407186eb00aa0884008803706ae334a076c079035e03c43758cdb19de03b46a247cf8916029468a87cf05f219c42f384271a351f3e06e80a51a161f3c2c584250b3e345a3e7c0a51a0a1e7c17a8d09044211e403a82d90196015405480ab07b61c242e588190cce1d746c9479f880a44722ebd18723563562076c155060503760528111034e037468780a300f206bc01680ed0c520afe8fe8d8281db037407682e91ab903760d382bf0bae45a417580dd0f9d175e15f80a50bae1e7c03e903708a2344c01681ae8f3f175c0d382bf014a044458c86eb01ba0ba43aa879f1ac62f2e37580a5022218a46cc4b19814a344c21e806323b5175e15f80a50bae01f4228802d07be41f44b9c4211a21175e15f85d70b1e138c2c58405034e468434b86a112e61bac4bdc59f0a0d25ce2029119014a015468e8d051a2a10f42ec83d7057a102c6818797043a466a2ebc1a7057e02944b9807d08a200b483e85d692e7069c15f80a502221a0c06e82e923ca460c39ec6eb0ea9037636880dc887b02948df42bf814a044405e82bf22d225cc39e843d0c5236542438d9e92e702f405d81a722d21f3c05b81af005609a434f8697080a46e23e7c0a5022234746ca9126857f029424480bd016e069c15f89730dd606bc01582a31b2a1f3a4b9c4871a250afe05e8d95014a02a40d391a1017a02dc15f86eb035e00ac2bdc2a30f9d0afe23b80bd016e02940888d1d1a0a34548938075057e0a8c65b821b018615ea47fc6d721e91ffe1ab8cf68f9f02940888d990eaa1e7e314890a8eab47ec67f472183ca33fc67c86ff8c5233ba341c0a50baf34742c1c6d71a3115de275918e855b0b8c6a240dd80f242d40d7801f01e2037405f4225806e055403340dd81a603740ea41a7891636da076c0a51a1e357403c9109035d02a60f281e919fa1bac68c40a58152030405280ed240201dc002816185f6122c8bf40eda2ea029605480cb019203b40d3914502c2029405480cb018603b406480c10d3e1a5c1128cc7014601dc8528d830c522eec4bd83710532121c05f830f062e0c5458c8c6517ea19541e18c5f0f1a17ec3c786050ffe3f4214ccd4901461a7c34b86031b02176462f422581520304052816106ea240447f80ed044a0ab405f422597761a7c34b84870c062ee432c834f1aad058605480cb01da03240b081a7990234ea0b0c0a9018603b406486830336479c05480c3044a032434180ed053202940b081a724361d52156c31505cd069e34f8697080a176430189732431058605280ed0d3e1a5c24386030eaa176462f86530dae109c89281ec81db122c6db80a9019602942328d6e8153) (ReplayFast.packedGroup 6 0x5546468ccd036a2a3c53d823b15250dce6dc8cd10aae06d454742a9869e351a14ac07b0d9e430c14f419981420f3401082fd0332066c114805d052a01dc06782c0852b028401083cd03321b4436782cd03a20aa42c1819b01420f348cf84890b16164414a42a98d9e0b346b68c851a4233041df81b5151e295453d8a930ab218ec1c283730ba908a601b8cb1193e326c3148375234d066e050843483330aa48b5917280431b3c050819b00f60bd414f82a304520b440cc80d1004244420ccc0a103361b3c03d82f5053e0a8c11482d100420a940cc919f03c201c43418623006e327464d879d00b20efc84e4683806e3284311c0cf2221160e68f91f5197d15de36782cd006e327c3118ca0886b0d3c1bb419b83361c421eac0d7219d0af6304904481db2e6c01b8ca900ba1b446d585790ae62e645ce80ed0b5506ae6b18d750d9e47da0cdc0a107aa3ffc15e8435033615dc232804100ba037c7ff90a7035515de7ff80a1006e4024232419b86ea02848cf81e100e21b3c166819b0556031c56c88a315be155c21d8d53015608848b844359ffe10d215ecfff05790f5624580a1233e07840388037079a0d3c64e8d451a8e347c02e80db06ea0efc06688f117422e6c21d85570156354c384858b1032164439981fb03fa06cc0da815119b232fc024806a852b01640f080710da21b3c16681d10aee0dd4110858307aa1a0c65d82ab018e2b7c14a843b19e91a0e31183750da207441df91ad14f60aac37090f7008a0d5c65a81771ff1188e01b8c9b23ea32422c1c3751a46330c0da83bd14f515de0f080711ab2330469081b5018e0efc228c1fb15262a3c39c843b22a510f638780aa886b05546bc43d597362b641df82ab19750ee601b8c9f1942326c804837508690dde0aa8d52857b05546b4419b999a05562ab846481db14fc03540a984fa09dc34f86cf0b85028606e80a100f60ba4151802106de0284145815503360af469c803f1a9201640d387150146360c03891a100f60ba4151821b1b020f5c2ec80a919e603a40ef80110dc6206c38587930156441406280ec815300dc65180a100f60ba4151802106aa02a20aac0a100f60ba4151802102aa0dbe07082bf890e02fa0aac0a100f60ba4151802106aa069c8f080a100f60ba414f82bf0356055215fc0a100f60ba41518021057e0d5607082c1891202fa15fc1a7014201ec17482a301520a6601b8cb104471b5c656415586360b9a054c02b00421a5c3508149029e05fc2804089a2460222050c69f0d2e055405091bf03c2077c1bb8d831a9235740518cf3163a18a43018d81053217640cf8bc48143088c68781e501520284673422383c2077c1bb8cf301432c74050415582aa088c15bc34f06a233b2156c037193a0d5c64b423b86e60dbc2ac8622844745046a441ab8aae47541ab8d5282ab08ec0d391bf055a0afc06c82c10476069c8df82bf056e2c7420282ad01b2017c0aa82231b0634948e480a312ee18a405f911b03562ab40da8cc684472c7420291bf21be0d5447f8375163a036402f847d0c5224245dd890d0aae088c05f8d2d10361c2c05580c5035633321aac375163a101406c805f1a62474c48080bf223606ac54081b519a10b0611f817b01b2017c0a48025062a02fa15bc6970d3e180c15680d9056e360c6a48d8101461c8c2ec862905810ade34b869f0c06036402f8375056e353c6cf8daf0bb22f1c4838303862e02fa15bc3750d2e1a7c30182b70b1e13e413e83030c522f1480b8d4d0b9e3552181cda71b6a108c6dd42b786ea0adc31486d707710ade34b869f0c06369c6dc855704fa0ada15fc1a704760ab424482be85832f140ce911b15650afe243827d057e47846c142bf857e362c6dc83750c520ee215fc6970d3e180c2ab8d61056e0a6431480a2856f0dd436b8bb91aae174c6dd42ad806e1a7c34b8c9d194632a465883750c522eec8048b1d0c060d54653423fa236407a0a6c05f029908ee6a2834f1ab906ae06c911b061e44820aac15505be0b746a44155855a357206ed13b1a1d029605e83b28143125c11f4037806e44bc1d98037814a00dc6878079035e00b415f80a5006e43046878079035e03c4670815501ba2c64899811100ea02846a491691aba175c31480a3044a06ac02a9096844b11dc23c8bab1b0102860528037218202840d5c1e703b203b63c88d8a8143037401b8d6f014a43046878079035e03c4670815516320c0c37a88190e321c2416b807501c60154055814508ee11ec271858f1b1500de01b80a1044a40dc03e8431014a03b48488d13035e00b4228848f11fd03b603e81ab01d90896030849105f21d92050c037206e02940508d131a9a1bac3ff40a1806e01f405081ab835e00b48fe40a1814203b605280ed23860f7c4b940ed891e1a0a050d037014a12448e1802d07be41f468884211a2500de0528111014206ac8b4843d0dd61c8405081ab22d210f403c81af01e2037458c86eb014a04448c080ed00aa08948488cf919c6358c01b815500e642c486b4225814206ac8b4843d00f206bc07880dd16321bac05281110552460402a806500ea15ec11280ab08ee446423d847d087633946dc81550b1e3ffc27a83cd1a62062c1df8a04844b029408891690af6015438488190dea08ec314822519b508ee38488190dea01541128ce48357))))) (q (q (q (ReplayFast.packedGroup 6 0x33ba055c0371946328405582d901d902ae03a90b5038606c40e286eb006e328464b90131922325416c805703ca00f40cc80850e02206c38580ab08f63ffc6564199806e0a9415586f7193d05568b4805b125633dc06e857a81db1bac01b8ca10f3a325c64d81e5077e43e464a80e502a600dc3758c9700ae01d485a81b103ee1cdc39c880b0fe21c6c38781450156138c23b847b0b1e32b2035c021032a01ac3d1827100d645a401b8ca9193e069c3148cb080d700840ca806b015343041a98d4880d7008405486eb0559008601b86a30d2e1b3c010916900d6044463e8d0f1a2a326468491bf0c4a18ac06e8d1308f203b4685815504ea09b47ff86c30792340c16583451a320eec1538197157e1554569833307063f920aacd0b01ba344c02d8d0f22d2342416f80371932437c68081db019a0efc1369135213903b60358021006e09c464c406b804245a401b86a30d2e1b3c03580ed1946360c6ae81551ade09d413686c3079234e41658345054e065c2ab8fff1b15065e5638b1b06ce2baa0aac037044503b6035802122d21a5c3678155032e0dd40cc827504da1b0c1e482cb03563ffc07641ab9aea08a469e40ed8d460d141ba81ab01da34fc114c3bb054e2b4a0d5cd7901db155c0764199832e0dd40aa806b006e32841e4819907762e6a0ccc0372021065e010916902aa175c0f0806b21be00dc35186970d9e327c6ac8d6304ea09b436183c9059634d41a283bb032e010484a8cdb067e2d3c80a90b2832f330437080c7229a2bac453843b21390556010806b034e09c401b8cb11ffe0662076cb9b177a0d9c59a406b804245a486f815500d6360c6ae80ed014618a405191691aba35bc01b8ca30d9e09d4136868d1b1a34e41658677054e2c9a076cd6f1a4a03340eb8037194645a42eb82f901ba08946c0805b091619b4339826d235101ae0aa83cd004245a401b86cf032e32a46ba8d291ac606ac1df83750082033c5d080ed00d636bc329865917462e7c30b868c80d701048b480610d9e0be406e84970cda01ac13682ca832f00840aa83cd032e1a7c367827504da170a035c0db00d6036c36886970d4201dc890809b039e446c24f8185047d065e8b48037193e328464d83b90aee0dd411483bf05f2125c06e8ba1173619b465384390d022e54657846f083e32920aac021006e088c0108037032e069c0aa802104e208ea11fc5070b1108ee8b482eb00c200dc6588c9f0c520dd4486835482ab008401b8155044709c465141558042055401b819784e232a20aac02122d2069c1e581551a5a35a41ba83bd032d05568cc83750dae065c1de8d3081bb12545d540a180f63f8a010c0dd014200840aa8d49079200dc651914101ae08fa0f6c0471ff105560108d49014235bc16b80591b0601c469281d7019a055438a80ab0e12206439981ed07823ff42c88d2f02e207f20f6cd2503ae01c46b780cd1a92016416b871501561c2440c875d01460f346c180371946362c2ab81ed04f634e410e83c107b60c343288bf483db028c6b7869f0d2e1b3c34685fb1b1a19dc0f641559ade349406681d7079a352416b805900e20f0414c8d8b092e055405584791b02088c1108d32844700dc65180db092e0b5c02c82230ce608ea0aac497019a0b5c38488190eba0c3433981550cda0bd46ae429980e211ec2ab909d123e2e6c5fa82a5051e3f8c6ae429585ea19c211dc0cd03ae00dc651858b0b1e2c742c88d2f09c633cc074815d028a1c6440c87330eba07e418481b1036a0a948908cc68447125c0eb80590cce3ff42e58d2f0b1e2c7413184e319e61d2c074815d0fa21c7c0a241558e1a202c3a3849705ae016433986670b962b2a010c1551ffe00820cdc5591fc90086010819b23c1066601b8222832f2e6c5d085570c5236e20aac0a1079a00848cf81e100e200dc0aa8ca91a9e35d46d78d2900b20efc06681971b4a36ac0cc823b0b160dcc39c87f10e1e1d8c055865722f908ee23b8450833335d469480cd00e21b4466581d1052a06d405e8a930b1619742c890b6832f35d469483bf006e32a402e83cd05fa358c0d5837500ee010406782c101d9055605083cd0042066415481550532065c1dd8d1f22b234c463f8d1f0d3e1a5c3018d270bb22fcc5cf823b17fd065e8cf81e100e200dc1df80cd06ee355c64e81970912162c1b987390fe21c3c055805721062c746764377819a0efc0f0807100b20ddc23e80ab0e122064399843508a20dcc2c5445180b201ec05e829f054a427221ac1e100e2033402c847d01561c344058795006e12242c784e306ae325c58e90fd194d0dde02c80cd077e07840388037196212242c583730e721fc438780ab08f2482a1b9c591019e010402e910f03f90a662b7919f03c201c436881d1052a02f42c5858f0b22138c14c8d1f1a6245e465d8059018e02ac1ab870d19d2202c58e879521fa349a14cc1e100e20efc0668299197e06d443e845085330784038805908a206d4668847d06ae02ac65a870d2152202c1eb85d90f2a102a0aac0a100420dcc14c843506ee033c020858308ca078403880cd00b2467c23e80ab0e1220643ae8733079a05541df805d0c4601ac0a881fd22fa164433990008c471564646869f0d2e180c6d185d9173e189c5ff458382aa36e21b9c3cd0da207441b9843582aa34b21b9c3bf06e6) (ReplayFast.packedGroup 6 0x261c4ba8bab0d962f1c0df8895120a0df43c286f711fe31f25e3c7290efa2eac365807100e625d403a87c3178e15825d5cc8117762eac640c97502061ab4038807500de20742c187c30dc223fc0df8c81129931f663e894c9917190c4cc89950c63194c318437d80e201cc1be83970736249c644c2090795321e32e87a6990b1ec42ba8c838faa16521dec52f0779320663e8894877b0ef44ba4c7f8b6a00c263ec12f024623841b48866877b01c403a85730abe1bdc3e288350faa0ef42cc4c7b81e206b2636c5730abd319625a87c717ff1ecc26343bd83d61b741cb83bd0796249a5e5c63313292f1e349837f12092f1619383ce977722545dcc38712092eae482838311c204841b28866963b18f422d48098b6a202258cc65d10390c4e189910c95b3190c36a4acb821e06fa556c07100ea158c5564ab386420f3a556c97511fe2532540c61b0d8525ee40e83330efa0dfa4bbd1550d7d25ce03a806f08b524ae40887e892170c6c1e4481f80e201bc1c681f3037902a640f80a906a63e02484c489094a02fa47fc4b50ac123c602c879721ba428c88988a3800e098a43ec07508fa1c32046c56d011a02fc03b81d08aab1a542aa479f83ee1e7c042482d809a0262414c82d03be20a2416c82d1dda079c7a6482d83ca07840f48ef09053078c0f08f18904f037c16048258ace0752410c0410131207e0548f14903703dc0d5481981ee06b2409c64d08e9202e05980b10cd903f607e81ac901316cc01848078292053c27c8192838703c40e181ac8dcb0a9c10f86e4900b15ac36a48018eb2100a3ffc48708291fee09c87f38ad607423f8c4b909b11fae24a84148fcb15b40e247e3845a0d023f0c05f017d1a2634486d48fb7030c01a80668fb302f425447d18ad21b523e7c2ed06a91f2e3228fec8f8304d409e80f306891efe06c90ce8f6f191436a47ad81de053a3d5c05308051ea602f82248f4b172c20a47a3829600b41dc479f98b21cd23cec017219d1e563c683788f270b5c2e886770cc11e4617d901c83f31be40fc478f890e12a23c6c77d10391e2e1ee84f507711e2616b85d10cee40cc13147878e1a42e23bdc0ef02911de617d8777892a02fa372c2d50dca0a5a3b9c6ed0ab11dc61da83aa8ecb0354237809a844701cc153821f04450f5602283d48eb30f8c1f086aa858f0b1c36a4755a1961b623a9c5830ea31bfc2ca474f81be12a23a5c4b507e613123a3c045219d088e16a822287b701641ed473f80c6409a39ec043219d1ce603991668e630b648be472f88f64412395c56d20711c8e7e58fc886df018c1b7472183b23502033c05500cd068603881a0852f01cc14b41a380e2068a042c06f0109110603a84408817016c20541a580e20692131c05904c5051602b8144887f01d421f444380ea110a043c06f010d022e037808a86831ac41a044c98d5e1322266c6af0999132e35784ca898f1abc263429b80e60a6a222c0750889131635784c48e3f204c402471d90261f8238dc8130f7d1c6640987728af720842bd471790421ea238ac8210e55114640584508e23202c3bb470f90161c5a386c81923611c2e3c7878c8e131e3c3c347038f1e1dc2380c78f0e611bfe3ed87d88def1f6c3e546ed8fb61f02373c7db0f6d1b8e3ed87ac8dc31f6c39746cd8ff61faa34ac7fb0fc51a0e3fd87aa88cb20b4232465d905a1f9232bc78b0fe518ae3e8877a872b1fc41ca46278fe21de2311c7f10e71175e40d873e8b4320a43664583904e1b322bdc81f0d9915de41286cc8ab3202434a4555900e1a52232c8010d290e563c4839480231bb400844518dce0042227c6b520e1112e03d903a8877018c7fa409f80ee027a04dc077013510d60308fd8883701f4225441980fa113a134c06104d10a8e03d82a2853b01ec14e429f80f60a7a150c07b0541105603184148293017c0a4414f80be053a04cc0770131025e03b8096813b01dc04e414b80be052a07fc07901fd06b603c81ac882f018c20b441380c610621dcc06308250226218808887530f948114377808e40521b9c0611f990c2601b8cb085fb00dc65642e7806e32aa15bc03719510ab601b8ca0855300dc64e4299806e325211fc037193108ee01b8ca28453010406790ce844b0bec88842238e9e0a5a0e2c6490da905d602f8175215d06be3fd87588357017c0bd8148834f069c0da81b31c89069e73981b71d81066616c80cd077e0c120aad0ef0ea103b62d0821281bb018c20d40ab81be12aa054c34f06a23c12044d175004101ae3c587a480430084375806b22f633e2035c021032a04440358079006e01d405581c5216a06bc0d881c30056007c04490c1194635bc6638ce100ae035c063803d015245a46ae86290556028c04282f901ba089438180bf04d2360440584970b961e548828d8a8153008404481950151022601086eb00d60f2405581c5216a070c0ca811105ce10ec21c819922d2175c1a886cf22d20b3403a8cf119a632d467783bb007a031c155815515a60ea404440ab80ea00840ca811100d602ac07690c11a4a35bc02b81d9229635248b4826d0bae357469c8629054e028c11290e681db008403580ab032a04441e482e7087606648b4826d0bae0d4403a86eb19d233c407683bf02a9066601086eb056d03b63758ce919e233ac0ed80cd077e427415282a70dee)) (q (ReplayFast.packedGroup 6 0x64c03b80791a1643dc6824d0b86be21e41a58277079d341619a86ad070e06741bd870920ce1682681c07700f212d429284c71a033cd40dc8e6899eb02d41d98cf499ff181467ec255050933d603e802102ea00940a486d5079618d467a812919e133d667c817502062ee46698cf70d5a0e1c1b18919096a33f467a8bfe99fb16ac2b783a521b533e61b1891e99ef0d8c4404ce78ae615725dcccd3004a05240a78ce7177233e467b8bb9004a0524673814f20b6334c05b80b5003a01dc03c83ab0406023467981cd02060484356835f11a2233446e88d9096a149426386e711ce01f403d80790c7210e47d18f5506e2160a67bccf719f7080c1e54cf980ee01e436981d102ea074a67bc07d0042416c03d80790daa33cc2b6836319ea245448f892f08723e8c7d983751ea933d648c8525124533ce03b80790ace08140e84cf186c60d7c4654cef926e33b61ad88ee977300940a48ce7029e416c6698bb9040605d46528957126e1abc1cc8381066a0d6c477834b049a33b25dcc0250292339c0a7905b00ee01e40e681d102421b4c3688ca512ae23bc19a86af07060d6c49b8bb9079e0e5c18d8ced918a08d44d34ceb8de6131a674c35b118d339e03b807902f205f40e64cd3816a0ecc6694ce58a4a12d45ffcbff1045329e65384c499a700940a7814919a64184489835f118e338e1e58175178d338675881b91cc933760d981b51c7d336e0db8e7499a700940a4814f19a641844894cd98ae62402669c36311e9334631d86590f2b15ec41786da846b18ec1478794846708cc11a86aa999f11e41eb840b24261112666c47d07ae17642054cc985c607a48894cc7824a0d2a661c68b090e12aa65fc82b101932de02f8cb6997b159c29b84b920bd32ee8a1855c996f018c281470785561c1a65ac04f02711c1e042870722c132c62fa8268995f077c07481a099431bfc2c14c9f80f60bcc05f4c9780ae438a647c2d5060a05548b04c8d85aa087c1538296991703dc0a748398926104a246c48d1071321e37b88351907194c36c4c6d858a034c04d4bcb851e194c7d04bb98796072c36a4aad8f9e0f3a4cfc1a90db1261e2a486c892eb0e5c8ab4973841a158c64f472d841a1cb24b1c5671175253653f838d172d249e259850f098d241684c86c8912b143c2ba91490b32219e37f8834903f15242b385aa8fbb080c396c31b079d1c5634e83468c63158c36a413d8ac6136209bc13d002e04da0dec905112a2ee40de437d8ca61b6a0dec37d037a1fb21bec9750e2a06f631886e100de241444a8071037a06fc37f837d133e14343968bcb130d1cb6482889506fa267c2a18549129a042443347158e2a2534357872d12ea160a396c715129a20d431886cb120a22541be899f00e201bc28687dd130e152429e886712c6042425981bf0e5a131a3eec6cb120a22541be899f00e201bc3ee881f037e06f4493810903d6219c2a089728fbb1434482889506fa267c38087dd155a2f2e0f888670a82258c5ddc5750b292ab638087dd0a1a166a38ac905112a0df44cf807100de2ab436586310a1a150c29c8547130e258c433857503e241b40de87150fa92ab64ba858300ea01cc3478bca92eb24145dd493d84b60d12482c63112ea241449e898692e7258c8a89148920b0df44cf8975120a249c0388075041214f42a18963129a15e447f86f7106a454436e490586fa267c0388075127a261c29e854312c625342bc88ff0dee20d436e839b120924f6286807100ea15cc63687c5190520e61f284148c633234081807100ea01bc41c89870c622ab44a685690ad624f444a897518da1f243e686830e02116c36581be9177192c36a46318c62321c4a684d90d4225cc36a4839907201b46478c971176322c1c9838b112a249c1048c9f8b560f3c3e783ca992f323c318864b0daa321c35084d91299322e1be899f1916187c3634c8b991e18c434d8697192e1b5426c8c8b129a1b3464cc6af0aed323e2b18aad129918c63188c8707f62532643c97500e201d465088fe9333040c4cac6af194e1332318c3f100de01d449e8c8d191e266422e87a70cba135c643837d133e01d403986d50d2e26543638631193d26661be899f0c7a32744cc4c8f927a0fc403a806f129a323c64c845c991f01c403a8c8f0f4d321e03a806f0c6a322c643845c995b15dc378867e9957035404d4ca387be100a64ec61b0d91323664e894d00e201d46518c8c99531a9c2e34ca78dce160a651cc9d129a32863e486cd06fa267c65183f1191632843e486cd00ea01cc318899499471f1c3d9837d194e267a556c37d133e328c4c38aad0aca1f1c49e87b307e6329a651c07100ea328c6464ca7a07e258c652c6b50d89328e4ba87c50faa148c2b985949943266430d85c10d321b1a64ec07100ea01bc4ba8c9d0ad2158c49e898718da1f243418c9908b5327664e84da993f186c4cc4c9d8d360df4362899e8c6318dc3184c8b80ea01cc31a8c8a9937096c1a44c998c72265264bc63b1329325612d834a99230fec26f4c8f8f86323647f897491c30a0417c867086fb0df45e3835f11c13206193868c92e701d403986350c92190c49e8999132a25cc643863098fb12e426e4bc784aa0d2a319c5770d9a18ca1f0c6a50b86170402983e108052eae25c84da877b0fec2e3437d820601c403a806f077a) (q (ReplayFast.packedGroup 6 0x34e60d486da9a3f0e945e548d1866a1ab442c478d9c9e0d4c73041cb9a421e344688d2103951e36690807700f215ac0e8820303970d94431408d8d7a01dc03c878d011a072c68f856b0406074268fc6bd0f1a34463568335113221661d28d028397072c1b2883e8ab318ec44c41cb80ee01e42b581d3025e0d941af8848811b34442c888d1011a216429285590dce01dc03c836506be21240e581d3020634e20e5c1cb178d02362c888d1070a1ab405b80b5003a01dc03c81cd011a040c68f86410b062164373852506ca34e626384b510bd344644385250ab21b9c292888d096a131c0818d1091a302dc05a801d00ee01e410181cd011a040c090835f11a134063208ce48f1b340435e81790b221ab4056807700f634e43c6894e9a730d941af8d3911ce21a469fc129178d34e62c886ad015a01dc03d878d8a5e1e32680c6bd02f23494680478d870a18ec3c68d3e9a030d7c29283850d5a340430286bf101e15ec30e8ce29a0314941c286ad1a721684384807b036216441c286ad015a01dc1b28d3f11ce21a467b8d009a7f0cd40d88385051e340c1bf83511cae3c3c0da81b71dea3a640c182128f9b239c3e682551a7b1a9c1a24d398c6a190467a8ce5200e337623586d48ab30e1435688170b0618d431d83350d7e0d7c30287cd0b5a156425a897c8f9b34f447346bd8d5a0cd435e88af0f9a21d41c3835f1142337445c85251a722f1c08184c70f5e1b9c23288170b0616b435f86350c0a34f612a85c29a030cd403c837b072e34f41a7835107920f2c0c18ee904d60d2a66ec365108602d4455c20d1a091f3603b807906ca0d7c42188a1040604840e646bd82f21af41b288428d7b22ac03b80790d7a21d409181d28d7b22d40ce88ab0d7a1f346808cdd0a1a08346a0818c9a0334fc45c8545041a34046a0c35f0252228269fc8b522ca22cc1af84b90a76228409484da8d7b22d40ce83870d7934f603c83511ddd22ae45a86ad0ad615a443a88ab070e067422a8d3b8d7a168269cc4b51169115631c88be85672c6422a8375056534de12882c89a6b334c0d981b71ca134ce03b807b0642344a690c07700f23482698c63b121934be2b1853717550ace03b807905661152696c1b91dc934ae15882a71d0d34a673c82ab1ee1349e1478b1980f62c6469381b5036e3af2693cb1900ee01ec71d81b31cd9349605a807d1a470ecc0104cf799ee2262690c5670412074242cc36510b1347e1b2885499cb18ec49f48d1870a1ab446e88cd11a223643208ce49a1f10e42ad4d0d8a4e338625a84c699a73a4c71881b51d292ee62598515098d1fee0a18515021213bc82684c68e331c0c3dc435980ee009400a80790ff60732159cd1d06ae3a4c77281b91c9d05e615980b519a62ee40bc8d0f076600940a4814f20c2227c1c3833519be0dec3c0871919c201e4012814902a204fc22a8eb102fa06ac7a58df106b201dc03c8e65018600f403d8f3f016e00a416e822100ce1bd486482630b96109420a8f468567343c0bc8bb919a600940a4814f016a0eac1594cc58c361b1a159d061113e331444f8387066a0acc384837b19bf06744c142b3926e0e1c03b807b0b4218d44c1819d05660d6c462892311dd331603b80790d5e1ac46628d0d12ae23bc0db812919bd0ace03b80791cca01ec79f8d0d0566168268ec07700f23cb475681b91cc1346e14789a69a3315dc37886789a0f01ec03c837f1a0e1e32689c64705991e0e36687828ff31fe42bb4d0b864e0f2266ec52f11712c6603b807b00f2398c79781b91d5d05e666983a502f10e8658c862e82f30e845dc8cd302f2337436986ad00ee01ec685887506360b32685c3351132340e1c2823499bb05e466980b50766337267bc19d12f933d6450863b11cd338e67189a50c7e22fa671c6370c76230266ecce319ba0f2418d832706be23ac31f88a099c305d41e54cdd99c60e1c35683350b421c241bd819d06be2362491c24d059d05e65dc8cf7016a0eac1d08bb919a605e467c445580ee01e41d1ccdd19c105e61c38335004a05240a7807d00ee01e40ce8e651e920dec3c087b306c633c40bc853f0ac615941d18919122a040c25a8455099505e603b80791cca02b410b89231e6206e475881790252340c48c43a19772334c0128149016a01dc03c83a102f205f467a8d0b0756343c67b819d19c1343e1d28cd29a1700940a483a102fa02d4682c3b3079533d60128149074205e468243a199ea0e84682c35f178e236266eccdd1d7e06dc73743a1804a053c67a8bab1772334c05a83a107560e8e1d183630a5224621d1ccf7004a05240a8807b00f206746808f411e96407c16f83a31a250e860128cf51772334c0a480b5074208341d98d051a16064a682c07700f206741d28ce199c23cc235ec70922590e8667a8bb919a6341468883a1178e343a1d0c335033a0e1c01281ab029e2eac03c83a106f61e0440887b306be1af425a85251bea1afc21584c48d7b2f1c46843a1804a06ac0a78bab029205441d083a31a2614941cb807906be0d3c35e88d106960f2413c826b1e79344e05a807d00ee01b401380791d6e3d547348df5069e00f402a80c300ce3ce437a826910fa1c347ae84790bea3d4a688c35f178e21e2682ccf51772334c0128d050291340603b80791a023ada682d1511a09343e1af88dc9a0b) (ReplayFast.packedGroup 6 0x224c1d88d47129610244b0494b873a2492449c0bb0a8216346aa85470a1a1b0c34e86b31aae25842048985129616543ea83cb0f62080c0c1892711260d1c08788de92c302ec2c6806112ba25842ca87d303521b642ec85cf1f25355e1cb8d570812354c4ae4d579aa626126aac06300c2017c79183531f15212e28680bb10c21b0c35a858d10960e5c6a9484b80c2017c6a383a51095354e36e8d118ea220d2682cd051a21354682e84c49a9f2194204885a9a9b192c12d8d4b99520d126a4c06300c21dce2d885fe89db1dcc2764d45896613b42ca8d438f761f4a6a0c2d707b534d610e875785ca098a393c139026615ac26c4707a04a1052382c0b3016219c20d0c37505561c140d0800100161c1a382c7270e4a1d5c382873900060212383c2d50e0d34c602b81e7227d34b61f686aa9a3f074487c88249a3b1e1437b855c8f931b343e44d11907a215c08788449a0b341443b810b110934160848107119d1f9e31b85731a0a1a4431687e70db134162b98c8711f5334e1c989709947170c2e08053194525c6320808312cf15dc341845e91fb0ce408e834891f715cc2ad48378ca216bc31647fb8c9a0254166478d82060d2a315c0110b2f01dc03d859706360b222cbc25100211566008810580ee01ec3258922811b151c3624011811a2294008891306be0d9446381051099149e03b807904060732082c6ad1a6209545e383450206048409486a710f623ec1c9857b1046203c3d981050c0a132e29486be820b17141f884cb096a2402008c08d1a221fec00881050a4d043605b80ad095904160bc80b50d6a408447e83b312e20d446a340119a2202340bc80b7016a004436286b3120e0ecc48686710cb20aca008c08d0ff600442ac88fc8023143404687fb120605e405b80ad00ee00a400a807909c6004408282030b2e043447d856b0b0e0ee486781d31e4637ac26a84211e3d165e2b88900821b12cc08281eb09de1c6c3eb8596820b01dc03c81cd03a2040c2b588fb120212cc49385710f5e1eec277401189c602343fd890302f202dc05680150022151c4808587109a084c86785711a89004604687fb10f6138c68886bb114a05e405b80b5005223ec4b383b90022060c682401182a201dc03d878d00223a5c7188e99069e0aac74e83c51d3500462718903106e0ed405b807d00ee01b403d8079021a043c0828011036e24042c385711a81004672b8e551cb2396c11083d7002218ac1b6478d80ee01e469a878c92cf23ec43d80ad00ee009400a8079109a084c09a810919a51fee0bc807d004a005403c8d21039621ec47e89670a86152447d8135109a12cc08481430ff63a4c75185571201259e0e588fd1a2205e405b80b50d8a1acc48386710766243432c82b302862134457c20d07950ace78e834f1e1502360bc82b31a4202340e58d1112ce22cc45786c51a3a22fa457c87500fa009400a80790a86152409a88af108612cc08481430ff63a4c7518557116934760bc80b7016a1acc45e8671076619641d28f1d1a370d4c7c449679a2234840bc80b500f6259c44c828f07660e9444549679a22072c0bc80b7016a01e468d819d0766163c6a08d1d051e15e44b34d1d80f601e479b834f1e7d346e1d28d1b12fb0a3c4be4d1b9a2205e405a807b0766222a4afc1091771222e7bd83531e1902361598d21011a02dc05a807b118a227c445849f13560ecc3368d1f134d222e4a180831a3605e405a807700f6395c1a883b31d010ace04682b31a4a222c4ad8983118a01dc03c895f113e15ac0e98123025e21cc672c35d11dd257e4a18179016a01dc03c8083033a393c1a883b31cc9256e2b481c4928f16bc7f2488b811a0acc4ab88c5134e221e357885d866a2162159c2b30ab31ad4293cce50d850ace6a48d4d0566156469288b312be251c1c2888b0a4e221c25a895a8a4f02d42938d4b10b9222e31a8fed1a01221e357807700f21af42c181eb0dce073408184c68ab301dc03c856b089e07440e98203025e21741ae88d4856735346a48d1102f20acc2278d1d11150ace6a68d49056621d4448888b070a329428688870d5e21d42ac8752856735346a48d1102f202d40568025002a34748308213026a0ecc1594d1d816e01e44ad85871a851e3603c80770f1a34741a98d2d1d2535366a490890d6a256c2b9895e9a9325c46a44d4b840634126a4c4e31a2205e405b80b5076616346a44d11816a009c1348d1120a935261d28d479e320d4c7c24d4582863bf40b68dea9a8706746a0cef106a63cea4b8c5750af225c2688c0b5004e18641344ce5816e02b43e6c61b09591af66508598839714f4652408d82f2349435e808d03961f346a18d1119ca341e318897099cb0cd41c286ad00ee01e40ce8ce50b42341c3848d4106f60aac158834f06a23ba4773826b1dd5339603e80770c8233942b483fb08e9344635e808d02f2072c3e68d430d5a0d7c1b28d4512e22364688885e9a8b18d419a838500ee01e40ce85a11a0e1c246a0837b05620e5c1a7835107923ba41358ee69a8705e4448835f06ca21e441f8d118a8a0834094818c99ef0c9c468c20d079d1f3635e88d1011a26244a786bd011a05e40e58d11070a1ab403b80790f9a24fc32080830b421c2467b8d408f9b1ab424f8ce30af6203c29486bf06be181432487cc9a830cd4727835106f5)))) (q (q (ReplayFast.packedGroup 6 0x8640e8512186b60d7c1ae8a0e9e1f3c3c23a4a0786b60d74503511f86ba21c2829c64320a51f9e21c87e6a23b151c36450f18ad643c288dc60520a92c0658086390c7618dc58151198b0615d488bc5170ea12c9e593863b0c6e2caa88ad1150c7218ec5825115965219046114d118aea146468886d8a21f15d45f2510d891612b2884c4b90a721362882c35f21b5440625b8579190e156a87fc5790db143f63248d96a1e3151c87850f98c324062610c08308b50fb61f685c0964f31e431f8b2896032c046108641164d43de1ef8418933f19542ba899e960318f431f8b008f8f1c6c3e350f58ae64342879c389071e2bc2878c12309c143be1c78a5ea1cf0e748a450e3871e298a870c1230aa1437e1c4838f15e9436e1ad8bfca1af15e42b98c4ca19b0d6c5fc50c38a1a43063568976a17315144b950b78b6a091c2e1460f8c8616c430785c0a1671adc35545dd869e1fa438e85dca0bf190c82f50a78c86429a838d07114a20e2c53350b187120e441c78a54a15f196436c50ab896a329a854c52517fd429e82f8418a14b0d8c57350a18aea1b6284fc8150d2a176a232c33108c931fe2d786591e690ffe2e485c307fe31fa5ddc6ff177542762a086b50d8d425630d8d72998b1ad46624ca78d5e329a7bdcf7b06810c0e1948302a127181434650918096027a843c20d0b55421634e86c2a10712cc2634d2d87d634b2840c5770d9a16bc32c862ca0f718ec31c8ac088bb020c22e507187260e3455f506d87120e3c57350698106160c371845ca0bf0fb41ef90538c3a1702828cfd116d20d6c5f14fd186be3f4281dc31d0e8540e62d8860f0b8540ce1cb83c8a04f1adc2fc502381c20f32810c51d0d7d407e24284aca03b02cc8e146038d6e180a80bc8ff2101404e30286bea02315e48684f0f890a470a257c599095e1afa782cf0f1e0940261b18b4a9d833b041ad900186be24d27fac6ad0d6223b27f2d05306fd2e6e1c18b9a9fc70e241c18ba49fb30c6c1684fd786c62d227e8c36316813f361b18b469e2b20d436c4d2b9e2a34aa7e4c6970da93ece08886d49f4714fc2804f938c0e1afa7c4c6a50d3214023b5c76b0db53e1630686be9f0316c430985f885870b0c5c14f7b8d26131a7b8c0df09593d761c88389152d3d5653c838d169d3d4e30885b11e813d3630f82510b91365e3088d969e9714346524f478caa1b627a0c6b30bf123fe32986591715130626086aa898b12d426288fe9e7b23ec262d05109893cee2bc8c489e7331bc2b98c669e6f15e46a347ad8f5a064279ac4090bb53cc61ff825d84ba171a78fc6ad0d5e2da278cc6550db53c561c1839115093c3e1c8838915253c362d789e49e172cb41c38a66951b3c2c1c8838915193c2e535838d16813c1653a838d16953bd628b8c2c9de30c841e44eef969a0d8c5c94eed821e3bae1af89549dd3335c36d4ee7872e0f32772c9eb06c627624bdc38312f53b06464836311d934ae59c838714e907e606481f89a3f159c68f41a185b20682694cd2b1a51332602c8cc89d7f03348664ebd81b61cf26cfc38720d1039e0738d9e8fcf194c3f3481f840a207a661c0e119851ce616f87388e6303343984eb181be0582397c05b0e5d3abe6978d6a906f18dc41b4cb185f232c274ec39d0db9348e05c80230176470c6914d6f8a7235ba22ac64108a91e2e249878a9d371ac41c185769d3307ac74bc2ff079d3a5634d86c69d0f186482a4e798d4e17fa3d6c14d0f5a064a73ac0d50139066615381989cdf0e0c1c089d89ccb013c09d494d929a0e041c38a8c9b470e441c98ad099b7368c66d8f349cb7158c26d416b82d6371a410c0cf1041395e35587591cab16e40184e4f9fae1b62714c3dd08751fae2f287ea9beb05b406480669b97123c2c54dbb8ace360a334c22704d1199e33380bd0cd136de6eb815f1d4936d602390ce9b6736cc4a48519128936ce292851312b91d5e2ec87569b5f15b40ea4dad8ad2137a6d5c4b5098912c6258850a9b4f08746a04ca19942166a2c3c59f0b0d36962d286d48f3f03143cf4da3837206cc7344d6b80be018c6b585029b43079c27581449b3f00f40db81129b3b17046cdc6a509bd366600f80130276151409941f982b207e40334d978b621702264c7b1099136561478fce9b2719546c8c39d0db51bce37986be9b1b1aa434e850a9b1708841ed49a385ba268a6c1c6470da9022604482b69b0307e48c94d7f8b62170a300c6a50d32141a2fec6010d3217f26bece3503b238c26bcc035212d35de004840a992312e42b48c909a931adc6a44d758c8617026aec05f00ba35726b9c6b50d8535c625984c49ad306440c78121201d35866b086b51ad135be35a8d649adb148c288895c9ac335b46b48d651ac135b64308d691aca148c42b4d6b8176162a6b4cd690a3e14c44ae4d6990c2145c42d4d6580c6017c25c85069ac314ac29889489097018c02f805d1c5237ac2738e228f9b212c05d80af0f9a1b224b0c1631bbd212e4b0884a9abb355c6ae81671abf056c6e34d5d80be355c02e8d599bbe055c6e54d5782da05a40af8e9492c302ec2c684f72111212e425805d05fa224e05d80af09521f4405d80af095a1914254484b909605442a686b50d8602ec05787cc9097187c449884a9297267c3e94893a0aa02ec2a0858d0a1a02e4030805f1aaa) (ReplayFast.packedGroup 6 0x3eac7ac8fb9018e06827e6d1051f99302e321861d249a483c60551a58b92170c2d98402a2433b948904c0ba3f647fc8d28c0aa3f70d8c1af91faa4bb190c8be80470c3a095c92dc289050a0bac85b8268a45b190c200917c879b32041038209093a48b41e652598a5e14d44315257a17600826c4cd8921a11c8e3918bfca4ab44c491d52538be61aaa928c2091049008e00980230805081e90c820701aa4572927c207079d49361939219040e2f1290ac4012429449e2b591250246449a925c5b50492170a924c3672265491e0ea81d101e232d262ec0510271311e86b8c4718b9491634f85c0a4430a8c3ecc0b10fb1113622680208e47437c5a78af517ae2fbc39186b11d0319042ba875284bf097c910411983aa074408c8e80a4870e0455e51eb8a5247aa856d0ad02250ab688582aca483190c89851c387f212ec26f514ba1e646ec1c7914a9edb190431d8bd289831adc2604e8180f200c2694cd291f2a3a0415a8f6ca24702b4891505fa0be106424d91c2a47f12242c651e7824208628acd1e722b148f61478378a4774864382868ca4731c1490c523580a617026dbcf3d143505a66db816902ae37a2912c0f70291424e3279092a2bb45740e852078a5e14a45d74adb871e0e0c56d51a59e3e4694903923516fe2ef49128c66a40f48e42b983a5240d48e61d28bbca46f190c36a86a3068948d688a91a50ae6481c1c290d0a4370bcc15151a5960a2c6c587921b2349488e9118ad0a467470c010523187d6106a917c6a9068d302e58f838b183630dc62e864118153c7e3588f1ea45b0bec338522b8926105290cd2190d1948867f7921f244145e61ce9178a453190415d522787ba487a912c3331a05488e59e828f1721488608c83469a7b34f42e1521f866e0ce4018521587f248523b2c04d0ec9487658f8523161d486e58f85731635486624584a8a42f12242544e259bda13ac7125079a2621a3483c8020a42b04bc8fa5179874a2e92623c575188d45568bc91550a6230da8b1d163004147d647e8349066e00c2518ca3123e9484e2b58fd50062046c26d51ffa3fe2ff20e9d07d03a54846090834a92f71ac44bd520fa2ce0d6c902d16b17c6148c5fe516b8a5245aa8ffd20523fd482e4f0857913bd48261d28b96a40f2ec45de8bad234a2f0a902cbf90ae62ff2079c0f301ea1aaa901c0b30431480630886b30bfd204e2b68812a3ff2f5c5fc91a517c547f61cd8f18a3f72d1c5a28b3f168247e62b991a4a3ef2d142bc8b42a3eb47d45f14a319462144c518852d140541163299044a3cb14745b94a3197b214845004a2594622892617cc2f0a5647928facbef0a2a283a8f9c53513b947be2948535139547b629485351439474e01291d2960f2c1c289852d13992c1e5838521139530b6294851d185947ae28e8bd8a3d318143644a318a56144451851e78d6e17ea512cc2d0a3e2892617cc2f0a3e28a28f2c5111465478e0a485069dcb1aec1b28ee4a263159c36a50f3a1e644c28f0c0b10761477634e86c4a3b70a1c3a38280a09315e482451d986be2b028ebc36306be2d2a824c4b7209147561b18be0a3a7005409c9124a3a3194479a51a9a352207274bce970cf51f1e25b87c6a39f128424c80bea39b15ac26d47c98f923f6a819c3272065395635b86ab0b6e39528e5c51d16d925e61fa84de89df25e42774e578d6e395a349c6930ab945161b289e8a24344848a251c986b62bd28e2d1c517ad436e86d8b86a38f0d8c1af8b44a38b0d6c5ad50cda19a2dfa3e3c1430f8e157269ccd390fe936be29c86c6997712dc2bc8cbb0db902460488daea3830d74515471f86621c7a8dfc195039d46f629c8baaa3772b941c78b3e9297252c2cc51b98246151c26d510f8ae6443a8dbc5310b291f1e3e384eea36b1f24316477780c61dda8d9c103099946c60e781d1009204e28d7c365144d123e247844ca35b09542e251ab890a11328c2c7c3032a460a3fcc3010ff13f9e7f39184a3531f0c2ae4c858a46321481f51a78d861b2435a854ca34b0fcc291905da0ba36aa8d1c5751e8d1ff637f87fca3430fcc653519f8ca636428cec35b17e9466e1f88ca6a3330e5c78c519787e640fa641c56f190546561ad8beea31f16c42e2518d84062f128c5c6432071462632185c8a30f193c3028c80a25b1a0c3da4f3d896a10e429183f31e79302e1f990aa9617302c32086391615302e605863b15ed41ee83d912d1599461625a855c81a3073c0e980d10135460e25a8fdaa303194c33c517f8a5242aa673c4b519cd45f630e82570b9145ee1fb85c6a1bf437c5a7838b15a145e62959154a2ef18fc86051738b6a091c2e3517182ea40128b5c52f17b5459e8b38b870a462da28b3c52f0a522d828aaca450a4628a2772d1211dc9454e2598ca6985330a4291852f22a530a6614852922a945960e78c8b031930a6614851d186d45661dc85fca2af017c02e818ea2ab144462651538a2e30ba8a7c05d00c20a1a046c56b0246151c26d869b0119452e21c914aa29b1ab42bd514b958e0e2c5a251498b5e1944317514593d60d845a750e189b2438426f51438c1a18245c651418bfe17e4133866ca27741d45c851358a62145c4ef51338aea15cc5b55131959a0e2c5a5510188724402897c60d171d44b63208b56a24f02b410c8358a24b01e403b81d2a247)) (q (ReplayFast.packedGroup 6 0x13ba27bc05f00ba1f344b584ef86ce13dc48d44e992421f3427488d306be25aa274c9210f9a02ec2c6815700be007c42584e9130213bc4388123113a06b44ac895d09ce3d640ce891092bb017c28b8f2689df146c0af8f2689d3055c031806100be14647e08f8f1e4e13a427749498d8a2572159c94905661f347604949856625246aa898f1c1a1ad41ad88d29c1b0acc6aa835b11d935560ab89350f9a1ad42ba891a92930acc1b1835f11910ace159835f12913526199838306f5263e2ba81568567055c15988d3017616342ba8d5502ae0acc4698575017616344a4851900c201746a4898f1c19352602f805d09de13a46f5898f884e236c65f44ef91b61b741a984ee93170d447bf49219242055a4c2c57510b525be031806100be3c7478085d91e252526159894892bb15d44b54949817616340ab894912d615d405c806100be236c1d98d4692b315d46aa494982ae1f34490c5750ae6256246dc06100be21861a8834f1e0d0ace05d86b505662184476835d10e214ec2c58cb690c30acc35b835f02ae017c02e88df10c214ec65b856f032207ac297914720d521861b2884485671ad40ab805f00ba007c00982b310c223b4467852511b6211409c816891b7017c02e84c7803e004c263486186be0acc35a886122ae447a430c05f00ba007c009813b027213de101819085671adc35a8157017602bc28684f710c223b44ce895506ba21c446d892103060aca490c35d10e2055c030805f00ba0624101889d021e3b142b9898091b723b41ae88710172018c02f8353069e236c1d98f1291b7255405c805f00ba176436d882f106a1ec437f88db0312040c26684210766378a46dc1eb0b35223e08784cc90c31adc1af815711be143402f805d003e004c1b2884520d6205c37f8861027606240f585990ae6235a430c365108a02ec057820305672f14256415782ae263c1598f8c898f06440c7820302750ace447898b10c22614159895d00c6017c45b907f0d52141c285850d0ade131c40681a91e8d22de34e907e911f055c4c7806100ba0d7c1b188db12420c9c12a827e90c3184c1598d4912b90ace159806100ba48040ab835f131d0ace4a482b3028621843028157131e138c030805d04fe0d7c1b188db124248441a583270636223c094898b116e0e4c6d991769293055c4c7835f04aa236a159c157131e0acc1b288608567055c4c78f8d056625240c18bc692930acc0ab84e300be01740c481290a95131e0ab898f00c2017467f86be8567138c0ab898f0176017c15988610a421634793857912dd0ace1598157131e138c030805f00ba06440c7810323f625246d984b32426048480784c70dce205c1a78f17078a404c143521382ae263c00f801311b604ec1b38203124147ee02f805d031e055c4c781291f1b0d7c46d42b380be018c0308f0300ba378405d80af084e102478489850c2e12b20abc2b30f9a15bc031806100be017400f801323f63e344ae86b51ade32dc28585410d5221840ab815f1b9a41fc09c51fb8566018c030805f00ba378478184270c3e3c227c6c2b30f9a02e4031806100ba13ac1a88f7f23f6187c4c282871f1a0ec4304832713150ace1a992130c3e018402e8287017602e4057806300be0d3c25683270d0a0ec42fe82b31e36173c4c252138c3e018402e82870172018c02f8f25069e3c4c1d88e87064e2614304898aa40333f446d4ceb99d61afa8ffc64706421a328fdc5b100c6018490051d385fe0f228dcc64b1b36171a7aec4e31b662554287898e846708cc1514f559eba3d52891c6b52245204e04a8812a2fb15ac8dc50b18c8645f2838d0b120e13cc63268f309e9b192c7a643bd8c920ef28ddc64b249536060648d80a2c71d2437d80670006098a18fc49f08350c4618f8311017d452e1288d7ea24714f4363510f84b60b42882c6430d1943ce0288402a14f053c83cc339068d417e06f9110a08f190c30e85c2a073151472d5027870e15ea7dcc545210d3eae0f985989f4f3e9c63c863d18453e9e31b8639184932fe65f86be9caf0b4416783110545359e2b986dc8047190c30e8023188f095469e482980f201dc891472380ee01f423a4717a19e0a221dbc35f040f0d6c49b40d18822198c81340238046190c068905f0ada0eb401086d483431a6c34e810081a315b430e86431902411c36a85c108de11841fd915d0042080c8e98eb08047190c30e802304a20c7481c85c30d3e4952011c023214e190c0d040238c861874011856b040e42dc91683cd1ace183c1f880d0832f0dac1b3884881a33b04150856b224e00c4909811b0a1a034407b91210ad6416c72b81eb0b12065c88a90df0e46311c1ce882921a1065e7e68fa71f561b2c87985990faa1f4c38b81a90dba0edc8dd84590872452c0cb4fab8d5a3a3c35e4fa7a492443a72bc1d50312033e067809a9acf190c30e80230ad6081c85386d522c648ea414c6b12446359a103c327040d0f362d983f90b81008e321861d216e0f841e6860f207216c412b8ca3004606860d083ad004244c20d0c2091789008e20183dd0052008c81e9221249a0eb419d80211cae06c47d385890a96483c1d68cab029e41f441481a123f6311a7d3c26b18171a142fe43cd8c86187492e91a51816159c1e690a720f244c413b80889d1f0d7c83d43cd864e0f320d0ce8f1f4e) (q (ReplayFast.packedGroup 6 0x13d41d4473384a2192c168470f84a2192c2e146f981ae084a347c56907f61362261c60923a1114602a805700b63792222c1df03ae377a21bc6d303a110ce8c89192880f15cc36c43a78ae24102067c6d30599010602080ce85c7012c65542c7a4660f7c010428d9a5e158c29b805109b107fe6b884b3209d07ee1d2833506f107e625b8d0e836b192c8a541b38d5e1ac44ee41ad8c9217220d2c56b09bd05760dc81b31cc105161d28b9e822718dc08986cd0c5a0df434790ca822720cc36d40ff890e104a075c6af0af503960728e3881cf391c75b81b51d85039675681b51d7502261638764810f0bec33640858c461d8a01ec15b02da05c46f4403583d600d4856803d0ac6135476785aa807b3fdc04483ce806b00d40b380c5215a051403f9251006a00f42618591076a039404281eb23a634bc0ff87370e1e044c07380e3029606b46ee40858b220ed40628035007a05140b286f903fd00d60f590ad23a601fc9288d2f028a164404281951e2a03fc2cf8087242600d46e38dd909d6357c4dc4035806a03141da81fb0e6e1ba46fa40879e2a38a46e98ea1006a07640fc40859a5e38a40f580c5215a474c03f9251028a01bc1da85911b92075c0fd87370e6a1ccc62c80eb1ba600d4043808502ba3b547fb8e931da10576152845300aa075c2b1859f0912373426d8ed31d4248c40b780e91da226ec21b843308a21c3410d828d05a60a7476340eb876a03140a28591215a34bc0f591d31b92075c0fd873518b247c4863807f24a20b8c1cb83a701d6167c6e6815c81d7324c6ec8ff708fe37541eb8557088a068c0d2800101d6340c04243a7876a03140a285910ac642b469781eb23a637240eb81fb0e6a3164863807f24a200d40438085074e16ac2a18ff7080e05347538e931d45101e3208427084a32bc0ac8385218227021d3cd2f24190b8e02d83b5018a05142c890ad1a5e07ac8e98dc903ae07ec39a90c70e6601fc928806f080e2a8c171859f1fee05742128ecd1db23a9423c83a7195d05766eb8dc702ba139c4dc4aa3954603a40d18ff71b9e167c6e88dd70846376a6e8c425084e3b72551cdc7084e3aa2203c05b076a03140a28591215a34bc0f591d31b92075c0fd8735218e1ccc714807f24a201bc6e682e31fee3b2c6e78aa3034a101c1d3c3a70e19373e6e784271bb2155c6ea4dcf9dc2155c76d4dcd9a5e158c2cf84db097a052a171c3b5018a05142c881d703f61cdc37490ad05c63acc6ec42e380b60ed406281d703f61ccc037847f0e1a3ae46e882d905c6373c1398dcc9d730ed406281d703f61cdc3748eb3806a37d2749c55702da26ea6e4ce2900fe49446e48eb3084a3adc2cf8eb9029a43ac74984eb137105160d881b5037247ec6978e29028a43a407f8eb7084a3aca874c14523f634bc0f590ad23a606d40dc83b50b22167c9008eb903ba05348748e92a42707740ec8ea6a40306c485a50e9806a03140ac86f903f905168fd8d2f1c5207ac06290ad23a606c40da81b9076a16446e98dc91e2a371c0ec80ff0b3e37642758d5f03fa1cdc874814501c606b207fc56301fd46468c88304a3f7158c0f584d50b5606c485681b523f63b3e24491d9079d03fe07f84da8df31be40334ecb9ba23b2c2138ecea3f742d411f51d98daa11b434480e10955474e2a28192a2c3020c4ea4d5f82da357c78a8dc8a28f059c6af50eb9d2605646e44d5f83d6355c6af50d387f200c2647c21f054e323a0a9ce3d1c6e088c71d40e581ca054a3acc02f005a1d62856c1eb21a603641e7415383b2054c0dc803d215a07f23acc33b0eb1434e2b181eb1b6a15142d583fb09122f14255498b86a6262a842c9e30aea277a78ac0f702952c0e021813895ff002400783da931f190c4c749858b62261257ec22904fd2be6077814a95ef0d8c1af8b3e8cff0bfc33f45cd82520d2a264c4c9160a3e348ec44c99f1a2b0430286c909922bdc2a3835d1391132630286c30d6a2be43598aff0d92143434c8f8d158212cc2e68afd0a9227240a1810b0c12102458184f10c8617043de83f10991173630286c30d6a2be42598f8d15820cc43598aff0d921434358857509da2eec2e68f149f1b18147c68b052027095484283449f1b18147c68aff0c0e2c0c807c255200f190c69e4fc184ce02fa7c7d21f006204541a34f8d84aa462c3068b029eb316dc20785fe87c7190c12a90b7200e170c1a483e300a204540184f078d521a742824f0184ce0eca762c69d0689176e601837c8aab15542ed4e978d6a4222706c6951065300e1cb91d2931f0c9c86949858c26170a470c32723161874346848b11c12576743861f12b30dcc14049498ca60f2c1cb837d10661bc474b48db98060d6c5c6443f80f2037c875408b87ae11e402d807503be1c4c8b6806b0fde316421f9161033a022a425c0db00ba0b0227bc07b05e202fa277c0db0b3e485a274c4e909de0d7c46944ef89d225ac159908889d313a405d858d02ae263c28688db1aa513a605d858d0566055c02f805d09d2063c27784f7109621c4490c9850f99212e28d816889ef1b144b544ef80be01740c784ef10b614cc0b444ef80be01740c780610a3205a44c28f8f06a63c9a274c0bb0b1a055c27484ef0aea1f347ae805f1e4e01841a98f8e89df007c00984e9027204ec0ab82b311a613dc4a4805f00ba) (ReplayFast.packedGroup 6 0x349c426472380fa01dc03c81a71d691af61c78874840f081c03241978ad20fec391406d80ca01b40cb8455040f081c312c60d00c913261b4806488ab019430688ea840f0da443741a386ce0da44294197832e34cc008419780da01940cb885306d2232a067cd0108aa1322036c0b7016a02b40148559043208440368643075e48cc898406d815a156410882190ace4494097810519c6040c03680650d5a033c429891f123222a429684b5070a2ffa067c06506d61834437406d80ca23d41b5884c80cb068c4c181a3040e227c032806d1226033c2ac899110e602b403b8079126e08644148381039a15ac2b6810312ae250c3578d0d0dce160c0828454819f068c0328207113e0d640368065015a086406783270219033e0d18207113e02b4032806d0432244c477838306661ac403b807b0c4a1fec69980cf05923e9c892823902061f8a312c625034607ac47781a300da019448988c50c760e0c358899110e615cc29886bc8c4b068c4d342078346269c0d1806510e601b44c881f1015a06c4109820700ee01ec03c8439128620ec797862512260a3c462864d124518960d88873004a005403c88ef0266041c755420780fa01e441d8f3280cb01b405b858b040e019405b8029205a0ee425c853b02f214122adc4390c7246d42ad4207834601b44d3899112ae1abc05b80b500fa01e44c1858b0ae612d4392866d040e250c21c8f570e66244a103c957096a15cc357807d00f21914103889f1116244c0ce83871eae18947f3488b913e01ec03c8f4310770674489472592ae260c25a89910ae602dc2c586af12261c940ce889f0e66250c32482068e6701f403d8feb08720dc47d242078ada148c103472580fa01ec03c8f431ebe18a47ab42078e460fc46a841a380ca00a40128015004e446c383406d80ca02dc014860500da448c1dc406d834601b44628207093e250c4d38913051e260c21c8913126e02d403e807b075e17b61cd8f9c840f231424f894300f6269c03b80791a42227c0418913051e337c731406d80da019430282070346191c3028597863a1a320d1c5ed118a165c0d145ed8346244c4d38d21113e26ac05b80b500f601e414786530cda337c7a241a3816a0ebc0d142078bda1c3a0d1c9370346244a0fdc64d1fd9068e1c089a71356081c05b80b500fa01e433686530736363c7db8f4f2196194c36f8557130501b60328029002a009c012870680cb02d40d181fb004e09a4036806519fd07ee3029055034601b4302891303f610f449e8011118a39e449b8399134e0a3c03d84271f3510f634e86a70bf107ee0d18105122600444628937070a193c4d3828f03f6335c6c8429386361cca103c637134d068e0d188ef0c56081a148c08308bd06de03b807b1a25068e302862b034623d405a83af016e009c0bc86c3074a1acc35a82690b1e247479b891e834702d4302862b075e02dc013835b118e0e6c0bc86c30d661ad4134858f11aa3cdc46c419b92fa2402074c28f120210e447b40c78c862382054c28f1225022e2e98e26810306dc735406d8c0a01b404085b101161c3c008408b8b621c3c05a80ad065a462c12a905519dd02060458e7900da020405b80b50ce2066c4838de48117192c03b807b0115020603b807b0102192c045c251059d020605a802704d201ec30282770102404c4d388c5122605e473c8011051e24dc1cc888a810302d4056860500220cb432185c30d321b0c677406d80da3a8c73c406d80fa01dc036807b00f234dc05489291076269c49b81791226238c1cc8df11c22370c70d8e151bc60a441478293018e11e41eb81df01d2022c21e90bd08721c9404081a2925302a469b8605132e41540cd8928932f02a405b80b50c0a4154338819b220a265a0cdc0b5016e19c40138269033637a24cbc0b5016e19c44cd89970ca60e7470f4907920e066c4cb48e380f601e47098e191be5066e2e98de6815333b43028e0519d20e040bc807d00f601e41cd8e61054a0cd48098d2904da0d6c36180a911ce33d4359828f11b2238c79f8d5b0b5e066a694c07700f634a2730ce050c0a404c751835b114133a67028605202633a2702cd3711ea34dc3028ea3125e22a4147892f016e02d403d86c30d660e9470289289a6f01dc03d8d37002133b64d380b500f6009c73089371d462314676826904da462c4d5830112260e641478f9499db39843028281126e09546764ea380ee01ec69b4e79816a00441d54e0b8d3a39e238ac6c9030a1c543614e058ce219647d04de7816a02dc33880b5004e09a403e8e0b00f6381470785cf132d241e0bc80b5004e09a405b807b0ce2379c7518e050ba60e944834e059c0a18a47074ea39c2218a470f4de7816a009c134807d1c36379c1ab8e0a9d2712e429b85069cc3242c0084e2191822694147890e9c330dd470c4de99c4e17447044de580f6384c03e8e211c4e18a44d38f53132d0ffe32483fe867700bc016833a9bb719242e04dd9849a48426ebc6390d6212dc21c871f0fd218b26cdc56907f6366c1de4dd58c7215ea12ec64b080209726e9c2cf1b9f034c04c42498b6a09241de4dcd872615ea3f0c4950fc1372604a8a1a9b6708242d54d5f84fa0f3a687c46f105932be134827e992736cc4b54aa19542042c53c4c598cca1a325cfc28f06fd2a8e1d283870f291d8e32886788e6b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7417b82be8ef310ac20a83dd1c810e7e02e807b05ea02fa130c39f04c205ea0d5c01d0ba6174472187791c9905ee06b8e3906a638c40d5817b0f39230603982211a8122fe17582ed117b38e41ab8e3e84373934240847d0436390a45cc6730959226e44d88b581b636f244dc5f5113522960a881590ee30524718443385aa0a9c3b8843290c3138c2758860845f0bdc11748a1886a0dcc44dce430bce22662138e4a912f0d4c71c400b8016098a448c05d01b202fa446c4250b3e391a445c1db05b21c32117c22f0545220e2f3866a91031094721487b884a391a43cc1d903ae38c4719817f09f23c5243ac2d7073d21be1e081fc90d338c40bf8e4690c3053c71848558846392a3cbce3106a60e7a1e9c3d30bb21e5c8518d348ebf09f471e439f84ea38e2185c62905aa01cc64682a70fde1d7c8b6839f061520ee20f8e408ff7173c3148ccf09d613947188e47083e109c7208dbd02fe07b23f9c0731b1507de0b691630c460d4c0fb8e3103621fcc03888191c651fce38683db0dea000c6fa47e380e601d471d8e45090a327a399c04504f6036c7258423219e391c0bf872488c3122402e80db05f61e4400e91291c95112e2308e40843740dc72240078cee174410d8073000e38ec3c482f3054a0a7a10dc2d700b20f6c555821b04420a942258e3a8e4b0d4c718472386ae38c235ec30d078238d214bc221052e1d5c721429784420b9413d8e37054e098c2e5848d1c8a18a414b87ef0ebe3fec01681ab1d7e38d21e9c5d907a61204205462589fa1b5c724450b98be142a303c32901b60a222f6d1550a6714a429a852f144108d61c283350469149e1b3838507162cb20a2c39d028913262648dff02be3bea264c17312c111561d28b9c86d319a4144436787120e3c1c18ad286b339bc4f6838913ad0736028813a836b21846a341a7937a2a740858a7283370e946a940cf8d62334a032cd57228e356200ec0cf0c8618146238065003a33c20cbc4b9216500760678643003a02dc05a898f1a4a33dc5e286d50ce2183c235874e81d304bc1ac40cf81d2007403286ad016a02b403e807700f6033c0da8ce3039a114c3128953134a230425a8439032e3884487889b1d060e140d388eb03360ad47cb832d0a4e348408190a91319069e35681210a4e069a0cdc1b50c4a230400e81cd01d2243c1c28453032e226c671806506660d9c081852703350d9e03286ad0fc507360da8625128223040e689330716033c4a981b519c603a403286050c1614a44cd90ab0b620c061f88dda839b06d400840cf819e0464074801d00ca18340da8933032e226c1018368836b0194302860b0c1a06d44cd40cf80ca033c306836711d5033e08c80e9003a02d4056807d00f204140948559065a0eac18080cf06b2059c0e68f8d10ea10e41cc819d1e91059e0b388a886b315ac892430180ca18344d241cd80fa01ec14781cd128210e42f6420782424492074c0e919f20192074c55901d10736147807b06020e647ca41a79266243c4d288c107020cd41cc82348347068c1c886bc834721e41c988a083370d9c49940e991b20d7c032406d816e02d4338401d80da0074032860d12fd01b6036801d019f0194306890e80db01b400e81a308a901b65e3801d034601b403b80790c0a033c31288eb1136095421b8d3c819f040c00e80650d5a009400a81b1070e06740998135020a338c08c81970c0e160c3708d9f037e033c42a80831085033e08c80650c0a033c0f8819b0ab203a20cdc105117a22e445485b1006a46b20cbc8c11c42066c4a041198c92065a067c6ad03de160c37081ba803b01b403b80cf002a009c00e8029034e04642b68567016e02b425441a780da0d640674167910203a6497891f122a23d4147819a81cf01dc03d8922819f039c0d1806d004a005406781330399033e074864301ce01b403286ad020a033c0b381a710f6220c44c8875051e10e41c282071122207431987c30d2223ea103c07b00fa041443a889910f60a3c6b186430c61069e036807d00f2069c7c688bf1086229421c819d1a2a3ccc0f886311171069e036807d00ee069c10380830992213448684391ce6332c0f8863112051326036807700f2067414781111cbe21a40f886311311081e47b828f127d069e03d8079033623dc42a819d1a123cbc0f886311275066e03e807700f601e40418e831cc610e40ce890c82cf01dc03d885f111a24e445a8083033639b466081f11a0d03a607381a300da009400a8135039a0414074888d116a066c58c40e980da068c0738015004a04d40e6807d00f603a441f887b1106226443a8439051e3b240b38f6081d301b403b80791632069c39180e9129e24fc48688bf0212020c0ce8e3281d303a421c8f8c839b236443c88cd11ce10e40d340e7834601b403286bb00ee009400a8079093e19140e6884910f204cc46e853301ce065c2a941cd80ca127c92c806d0d76182c322849f00ee009400a8079032e04d42a980e7039a225a073ccdb01cd073612a918a8347081c19e806d004a00540d181cd036204cc0d384c90e4619140cb472390be215421c8868834f01f403b8079034e1c8c79981b91ccd07360d1806d039a01921b4c07700f21fca0e6c07700f20da43f9883e83470cf40368015004a04e4103806500ee01e40e681a306d22acc41f88691086) (ReplayFast.packedGroup 6 0x15e0038e31112e015c724807105e238ec03982dd05d638f43f080071c620bdc71f81e5017a038c0658e3507b2077a065c0571ffe3922038c0571c9201c407b8e43000e38c400f8025104e122471a80bf03b2036c6de81590196138c27385871c8d032e07b8e43000e38c416e80e3192e01d42108e451fee3902038c01f004a0304160405781ee390c0f18e3900ae1f8471e827304e221a202bc0711c66032c01581e31c720bdc13490d51c7601cc2e580071c62079c07b8e4309d6015c16e80e3003e325c38987990e5e39140ad843f1c6908be039822f1c750ee61398e4a852f172c6bb41df82b6325a0d0c5d9020323c457f840a80e3001c7188897000e38c403882f711b901c6038802b04d101c60ca80cb05ee0a5c0038e3103be01c407b8e4300ae0b740d08e4d02021634240826f1b7a1c3471b86f502be464a0d0c0cb05ee03dc721801f004a179c24581a11c950a5e07b80070fc2178c71e82730201068645c80be8203068421e85f90d4a040207bc0f70197032c71f40f781ee078c7808e3883c7001c39240fb9c7e327c71d40f7805a10540038e31005602f4134889681972384003c0cb000e393406ec2f91c72029e17d88c6800f032c0038e3d05d638e4007c2ed118d001e0078e43000e38e406580bd005a099c20a400f800e38e40078dbd00aa03dc71980cb05ee38fc1788e3b06ea1f84053807105ba120489f86ef07761f846478261120d003e07b8e330196001c71c82f71c7e0bc471d83751c7e055471a83bf0fc2323c1368e36800f1f8405380cb017a03dc719807105ba00b40038e490906003c6de80dd1c861e943f087f31c760bcc46340dd8fc217646d387331c6d003e053805901ee38cc03882dd2226437489f90a301ba390c2ec8757001e000c205909709c605440a640dd819602f407d80f9005a32cc06e873f0f46392c27d81e1885a391a06ec02d028e0ee2003c02d000e12042f78e42800f01643f080a7019603dc719807101f603e416e802d227e428c46387e1017a02c417980071c76392c11082970eae36f406e8e42814f032c05e80b101ee38cc07d80f9005a007c01280a703c6075c0f08e491c6a38fc3c881551c9a36f406e8e43084a391c27c858e81bb32cc0d584fd1c9617a406e45ef89fa10ea065c0cb076638fa2f1c01f004a030488840cb8f3a03ec07c802b196609a40658e430be217dc35540cb996603ec07c802b04d217bc72680f71c660b7445a858d1b7a032c2f181e309123922065c02b019638f4242848904e639147248e4b0aae1fec1518e3a8bc732cc2f7858d1b7a3934240805b00e2178c486458d9c9a120402d840500e205542c682751c6a38f472581d70782033489f86ef04c122d600f8025017e22d4012801f017e030465980fb01f200ac13485ef1c9a120402d80f71c6601c416e85e311f6243684b84270072241e725890184de38da47dc025003e02fc0eb88f781be38d22f1ccb302a2053435b86ab0bc6226245cc0db084e36f244dce3704de2262434c8991b790b7616e88691c9a0b848b48e3a90d3122c16e82d3003e009401580bf054638ec16a8e3d11360ca433545ef8bde494a16ece3905ba38ec169802b054521561a88749a3c238fa006ce39043a390c3ab87490e9a426c8148799001a215472484e509d621a242ac15108c1003624082e50bb2054402c840b0012003442a887588c2392242ac15102aa38d40ee8da1222638c4066817f1c7a391c13e88548ebf0bbc888458d84fa09c42fe44ef84e638e2230c13f1c86055471a848901b6118472388790b3e12b427781551c6a1a2c71e80cd0d02393416d848104f638dc33980db00b601742c68e3909ee38ec03982a7155516363458e3d0d02393416d827b1c6e036c45c44ef8912036c2308e470b3e12b402e8e4b003a02fc27783171c7913be725858d0912036c2308e470b3e12b4277864505fe1a322c6c05d0912036c00e80bf08c2391c2cf82f91c72163427c872488c304fc72188550ebe09ec71b80db091204fc721887504ea38e445c8e4d08c2231a45cc1551c6a0f0410e80cd00ba1d5c3a4909b0c461d843c9830d1c7622e464f85911c7e076c0fe48f5a0fa38ca09fc8f5005a04fc71884fd029d04fe47a88f701b6006c8678155027e063247bc49309ea161a47ac49300ba48ac47a8e390bd6392c00e80db1f8123d624983b909fa1c92471c5cb0cdd235600d90ce903711fc721848308f6393472283e50fd51f8606680cb1c6a05546de479385aa0a9c75f426185b6098239cce412006390a211c56309bd0dde0b68e34860f1204241847d1c86392439a8e44857f120c13a82711c9638f416d8677019a0f0469886ef0619098633b830c8357018c00e80bf193e0b4c17b82ed1c7638e471e82210356098c3a6865708561e4c720862902f73fdc722415582aa390c1308e4b02f60ddc211417b82aa2354721415582f605541388e3c82ab035c1308e4b003a05ec47187e11c9a0afc71f8677090e0eec0bd826d1c6e0afc71f82d901ae017427b8e3b10360a9c10f8e33060e055439c47e185f21f82471c17b057e38fc470c3511c6123761a88e3e91b3168c2c648d59c82098420f8e4a919b225c71848c7869e38fa3cec34f1c710afe3ce82751c960afc72190150847108c723479d808e09d472582bf1076390a15fc05d01ae)) (q (ReplayFast.packedGroup 6 0x17ac2468e450c5209bc71d87e11c6e0eec1114085810a05ec02d82f11c760be47268629010a120417b8e3f017a003c3f082ff001a36f402a85bf1c6e054c18583bf0ce604fa042c00d010a36f202dc06121da39140aa805b1c8505560308487017e00a400e8e4b0bd61ffa02dc061001e016c724848909ee02fc71d801d014e39343148155091200346de888d0959055600e8e4b1c761f8433986e51201016e007800d1b7a001c21384251c96029c7238e4d00b607740f38e351c6205f40a4405b85b60f5c23c80750fc200346de8055000e444c86e805b10c2102a02dc2db0fc201d40068dbd00aa1c4c035887d0eba1bd41378e37232605441bb805985b616a46d883b5061a19cc32884a708a61102007ce3d00b6018c02c800f1c9600346de8cb3014e1a2c2438e4d23be0b742568e3b05c209cc71c822104f2098c71b90c900721bd46fa8e350b52391c21482de80b7003c725805b09dd02162108e4080b7390c0078e4b0d16016c0068dbd010a032409fce35001a36f421284ad0b52391a042c00f014e39341728e430902392c345805b00b200346de8007084a12b4723888d0b52392471a81dd10c2040202dce4300b2003c05e80bb016e392c0068dbd04f209cc71b8e390072029c7268d350e9a43243cc86f51bea38d41aa84851c9239143978ccd03c638c202cc00f00b238e402d8e430bb201c60538e4c80b7016c0078e4b0b96330c801848d00e1016e00780591c72021405e805a810b003c725868b05b901ce4528e3480e3192423a405b8b96029c72685d91c86121c1b78029082901661dc800f803a003c02c8e3900c20f642438e430b9e016a02cc00f003a17442e98e4d1c860bbc3bb400f801e00346de806301ed003e0078e4d003a18140068071010a38e42fe805923be02fc71d81df05da01cc4d18e3f213600346de842b085a3904723878b060e33247244085801a36f404280f681bb05440a4408585d600741b74071801a36f402c80f7001a1de46de4059801a36f421384871c85003e00e8070801b05c4725801d02aa38d402e80591c7a03640388e4d001a121c1b782ed062e12b471f86d71c9211842cf84e4801b016471e82711c7205c4725801d001a003c448400d9c86016471e82771c6e09c471c81711c96007402e80711c9a174469a874d0f32001c24284891c8a3924666872f09c638c4006814a80b701c4726405982e2392c00e81551c6a01743f080db00b6121c05f82d3010a393406e826d1c7201642e883c109ce04fc1308e490ec21bbc241909b114644fa06ec1711c9602147268677003a017406d805b090e02fc16987e105fe055471a8e3701ba38e427b82f704ce0f1c71d82c90782139c03982a70dca229c555865b15dd03760b88e4b0cee0b4c3f081551c6a174410e82630f12426c15387611c761cc41798e3e810b05c4725801d00ba036c02d84870109016e06d81711c96007402e805b1c9a122c042c0dd017d016e02d8e4302e2392c0aa8e350cee0b6c41d81ed02a2118472481dd04ea02142c3405b9c8606f40b88e4b0b22016c0a881ed107506f606d81711c96007402e85d30b9e38e472682f92221016e72182bf1c62036c0b88e4b003a017416c805b00e601d40de8e3b1c8a121405f84f705ea17f216cc47f10e9016e0aa8e3507a638fc1df82d900b6036c3f081711c96222c3ae827504c219cc8868e4c87a7016c06d87e102e2392c00e81551c6a01743f187a91c9a19dc16d848104ea1d7438681dd1ffa392215fc8dd112e017406d87e302e2392c00e81551c6a0bdc42580bf1c92122c15f8e4c84eb1f840aa86bc82e31e5c302847709c609ec0538e371c9a05c4723817f09f607b472182751c820f4c71c41718c0a029c726847701b613ac72484e704f638dc0aa8e3500ba05c42c9841d090e09f471e85870e761bbc3c98e3b0dae327c71f441d9c861424023841d1c81161e3f0886e8a1318140538e4d04f638dc06d90cf04ea0032275c1551c6a118427c84e489cf055471a81dd1c9221e423084e582e2391a23bc007029d10fe86a83c68837077471a43d981c236a21cfc4331c750c1621284290e710b068018e40814f0b040538e4a83ef16fc13f40a7814e1a0440540a79c7a1a0424580a701ba0c1405f807b1c7607dc4418e38860b391c02e8063110236f20fbce4701ba1a04245839f060a0f0471a815503ed0e7e47189a2860b0b5c3f0909b0ec20c141538e3704f607de6de8429084a390472183dd0fd5029e340848b095a38f42cf85a91c9238d440d81dd073e38e40fb85cb014e19aa1cfc2f9110507de1e087e100b20b5c46081f71c760e7c6de42c19c961a042458cb301c20b0413e85e51b7a390c16e842105bf476472042dd8956159425642c18916392c340850883c7001c27184e5029605f472341df9b7a03dc6de87e11c7a0bbc72682ed1c7e032471a81df03c605f40f041e3800e18940a541df9c621f8445f8e3c81ef109c72140e380aa0dcc3348e3b1c6e01cc16f8039212d01c6070875e80af01c402b80cb800e009c00a802900fa00747228e4b08f2390c2f2870680e3018444b40579b7a01c423b83531c72032c2cf890900ae19ba065c4770b15015e2fa85e71ba2390a003c025003e00b40038e3101ee390c02b8477090211fc23c8e4d1c92391420d8dcb239e01c617c82fb1179) (q (ReplayFast.packedGroup 6 0x9862a186c884b310e43e4862c845f01040c44227874a2b8a111c82f0efe1f14349837a8443088452a838114a508861c5838514f5086e1c9838715c507a6031922683cb00640158134834f069c0f28109021e27920f2ca23020e2d8a0f1c1d10092073a0f0c28f00e5077e2c284870a05076e28e8409213e41aa0dec5630252136c35484bb097a3fbc1a441ab8c5e1e0c1bc41a19012096c038408584b61b4c0428ca90691067e7e690da833315cc4a5417d8a4a43020bdc6451fb905c690f834882df1714353834882d70ff46d641698c9a0b420aac63d2341054e0848bfe828300b400d8132827f042c54d810716bd042e084810b14dd001e0038e891cfa0a9c74241019576041c5c940fb988615d462b40f781ee3bf40af8e0081ef05b40ad8dea81c710242ef40dd8c8e1934255403d807a1322065c61d07c5030625c868e814f14ec5d5408587f2100426b91f480eb0e4c320906880e718dc8a440718c96171a035c28f066a0e941c2837880cf15ac870405b870a2cda02cc25902620d2202bc0d5012d00ee3258251130900ce0b4816302e605aa006cd6b09d1002e23390f680130e741d289ec800f001c7cc82b11ee5001e15a82ab1edd000e1778685065900060048e31000600041928854800300346de80011c7a0b6c0038e4d1c86109c053400780020b5471d82db1c9a0b5c21a8e388003000c06f8007001a00cc7228e350076390c0048e311b7a015c71c80010dea436486483a9091a138c2e5800b0e4100ce0048e31001a11f423d8032800338d402b8e39001238c40068dbd02b2000c003803b1c860304033805b000239048018e290b96138c8b190290e41015e0068dbd000e00ec72180571c6e089c1378cb11c96393418381e080af0024718800d1b7a056402b8e3d0006030405891930dfa1bbc02c8e3b033210cc71f40598dfa1bbc02b8e3d000e00ec721800301820dcc21a85eb1c9a392c33b82610e620ed43a4405781c2000a01dc0091c620034240847f0067393402b8e48800f0024718800d1b7a057c038805900d638e41178003018200346de8055212e00cc01d8039000e3902038c003001238c40ec88f680d7002439240079c6e089c00180af015a00346de800700620f7413788991c85016e0068dbd0076000c060800d1b7a001c03380df00e5016671f88e10013000c070847700b2390c27d8e471c7a002471c82d7001a36f400180c101be016c71a83050c4605bc2e5916280b711dc02c8e4309fa392427d8e471c7a00346de800301be38d40b781dd0b26161a02cc00d1b7a38f40048e3908ee138c02c8e4909f221ea02cc2d7000611fc02c81dd11ed016600180c100e10026003814908ee000c00680091c8613ec02c400982a2000c060800d1b7a002437a91931135002623b81511c7a138c0068dbd00b6392400482db05aa39344508e3a801300346de8e3d00060304058806b1c7e00242e5836904de0dcc1cf8e36801311fc85f8003018200346de80550816002406f841b0e1901ae23f90bf00060304058800d1b7a01540f4870d052e038a02dc003001a001c06f880680b3037c0c9400f8a3214945ec4003819602147218063001e016c71c82d7001a36f43f084870006029c00e80bf05ea38ec02c87f30b9610ac1604059800602147218063090e029c00e80bf05f604fa001c0851c8600346de800f0fc2000c02c85cb2006390401d806b0f421ba407b806680d70214721848700b2172c20a83d101fe04047228e4d00c6000c09f8c9f1c7618a40a08e4b019632cc220845309561e3c343806b1c9207748058e3480d713f42d18d7c80b304047228e4d010a390c2438063000604fc64f8e3b0c52016c71c82210196003c16b800713461d143a687ef23e2195c14d86610ce612ac2298443033e23d2001c1011c8a01d40428e43090e032c031800f00b638e416b87e100b21fcc00180fa80b3003c02d8e3905ae1f840808e4500ea00346de805501961c4c0358e4d10fa1d740428e43090e172c801841501fe0c1472083d11c8e00ec27d90971c6205440ac80591c69000e065800f00b638e416b800d1b7a1f8402a800707b6000c1ab909701ba38c20a0c1011c8a39340428e43090e032c007805b1c720b5c0068dbd0fc201540d58e3f027e21f41ce875d04c104fe71f848703ca07a40ed8e311c9238d427e88d8820339340808e3f010a390c1d4805b1c720d5c3128e308203021472183e5090e032c031800d1b7a003c02d8e390fc2327c71d843b091a172c7fb88c11c8210a472384fb0e6a38c40f38e488197086c09f8e4900b638e408087231c7e0214721806301961e4209fc05b1c7204043918e3f010a390c031848308f6393472282fb21d904060428e43001a36f4003814f09f613f47238e490906393421680a6810b00346de8007084a391c04281011c62053c0a484f902fa106c724410180b6225a07bc00702a205043b84085800e021407b84e3029d03de080847908fe391407b8e488203003c02d8e3905ae1f84038c1010342174c03840f7891200346de8421111a112c2544085919a016e02d82f11c760be4726800f0fc200346de80851c9619dc07b8e370dca18a47228ff70856390207bc0851c96089c0068dbd00b602d4030800708563904029803107ba03da042c05b05e238ec17b8e3f05f2393400780851c86) (ReplayFast.packedGroup 6 0x113c5b2803707e2192436a8d971712199c5bd86550ae60f646dc403783de2e0c2b683770f361f54217859b006e059436a82e50c6a26521bbc7b106ed0f460f78441094d06665bd81ef170615cc2208b8f03de2e0c89d8441171e0f44220819920c22e440f78b83171e3e1440681a9080e2dea0ccc9e703de2e0c0f8819916f5106e220841b171d11062208b910c36112c6b98b708897263c32781ef170610a4221d0a1177620d2220cb7b03de2e0c4c7864f080e20d437f85730a5e165221dc19d19cd10d62ba83a521a110ce2b98d52860b07bc5c1852f0a620c145c8442d8caa0b62172d00d05c910a60f785171705102e327898e86af07bc5c1840b106a468c1ab440b83de445c5c143d987b22dc21f1c63d0cf10f661ec8b91171e07bc83a8b8287b341845c781ef1706279c1ec8b891e8e20d437f91b687b31ad430883d909ea40621ecc5b10c221dcc7a082f908150c1683089e683df04445c881ef03962dc20f7c11117223a1c2718111172207bc1828b8f0cce2e2441c86550c12102430f8fc686231abc5ff430d8a86136a088c3e3201207bc1868b710b0a1ab42b788e511ce08342128a7502220f6447288e707960f3c1cb831121a20e4c5664425955a3222186c42516ca144c186900903de15bc182912f22a232fa186c42516ca144c1828205041a3c148978305171e1ab40f7856f1c9e25dc32a863f061910962a288e511ce0d8c4b98b4a8843151482c441d833a46a2205c4970cd90f9625a8ce10aba0f5e08191be877716c41de42c187e246ca0f7c1ef07ca2e420f7c2c10a8614f45b283bb03de2d2c5b886af22be2ce45bd83c38736404217dc6db208619f20a9c6af02a507be1dd8b4b058214f45b8854316ca0bec4f38305171e1b2c31a863f0c7a2b345ab8b3907360f5c7f68a7503de04245dc87af0f7206a438583c287af1a7c7988b7b0af23fe417e43bb858214f45b8854316ca0bec1828b8f0776102c31f863d07b22b345ab869f09423cc45bd90cf0af20bf21ddc305171e1fdc3fa87b10352465c1e88b570db615941cb8c8907760f5a205c305171e102c20dc60906ad102e1e8867887b30c145c7863d20ce15945ab43d18caa0d5e7438b8885830bec4f3830507a22d2c1ed8a7507b20f945c882c10ac62d9409b81090a560d5c3088edc85830f445a583e517220f6c53a82fb13ce0b045b281370212072c4f38b71029a050c28a8ea485830f945c882fb13ce2dec1608b71029a050c2bc851f1e4d0b0688482c123790f9617d83e386ca279a1ecc30523d20f621edc5671b650f4617d832186c2279a17dc2fb06422dc429f85ab041a2d2c1b183d087b344bc5c8432186422e441e9c54906f50c8680482fb060a2e3c10683790b562d942868549172218347c2880f102a203437881a9060a2e3c1e983d719120e5c19086dc87af044483380ea87a71b2c33f83ce87871b6c33a83c287a30dec5c842c189720b02186c30d15990bee1828b8f0da6158c2b3856516ca29d45ab82fb1696083431e86af079e0bfc18d8acd07260aec4b88cad04720fc430285c8878314a43a542fb860a2e3c2b28b570c7a158c5b286af16f6159c53a838d078240445b8836305f50f061cd8b388777044453a83930daa19345664357971e2e2433386551dbd0d561c9863f10450c862bc8b7a86271bcc8cb430587762e44182850d06ad0c161dd8b9106aa0c844f383050b560814189851d0a522dc45b28d2f09720b0409e43bb8642279c1dcc54919390ea629e8cc486430d845a583211722127c5ab861b22462dc428f814320aa09845c48b65081212cc8cb836ba09a13c21abc02306270c4c53a835506422d2c1828b3907360d5c5b28b7b033a32ec5b885371a5e12e414685ab09b240d4802435796f60fcc1908b4b16720e6c53a84531e0a0dac855819d216a279c65d84c516e2115c29f8357094a20b47a843558642158c2b3856516ca3c145ab8b7b0a520fcc8558dab20f61b9c40b906b06190c861d485630ace15945b28b5716f614a41f984b51a56329c83d832106a90ea61cf811115b10c4e1898b56873f1aec011437b8c3e1b221bcc5631f710d5632383550d7e203c3d88379093e2d5a1bcc3f306ef36ac5bd435591ca239c302868d094a127430580bf0cca2e22189c17b022329d40888b39033a2dea182c30516f50c3601d8b88860b239c24e88e506ee0c4c24f8b5706aa2d941f9830d060a2e44321856f1b561ebc37381a9102e1b6484986be86ef127c5ab835516ca0c1456683f317221ab4669802314e90d5e5bd8a75167242d40ce8e6886ab0d5424e858e86ab0c342cf84a50c8634bc25c828d06aa416486782e70c610d565bd830d0b3e16743218a7518f62ce40ce8d170da90c362ce83051722190c28e85350a522dc44f38b6520b62dec53a8b39033a3eca185c3fb0c1d0c1e1f8860e860b167c64e42fb83962e42178c51d21810b96566838516710b86325831b0e850b7e77780c386b60d7c604406f80de31dc32c8c7880df194c32a8c7480ab01bc02a80c31af10b6e35b850685770e4c0418fdf05750a56323825123160a5481d42d99a7219e216bc51d23d90b562d4874e858345c42d542bf8b6242ca15ac50701de478a158c05109aa40f409c42ab8c360a6a153c33307060d0214dc6430b850a5e13f827585ee09a2131d1dd0689)))) (q (q (ReplayFast.packedGroup 6 0x237c1a8868a8e5f3bac467472586be235a263c67d0432017c02e8723098d0b7616e914e8e47131427442dd9a4602ec057861d09560b740e247219a46224a38fcd230e3319247ee471387660f1a386c5350a3a216a33bc0af00be0174274812f0252084c33b88708e170d94383c35f10891bce10c801f0026264c37944a18d521282258c52f00c6017c306907519d615bc25846fd86be21da37ac21900be017410681888de7234409a46ef84060f3a374c53f0cf9131629d84c51d5d1b968ba83ca8daf3d7464946bd80c6017c6c64693870e093a301c06300c2193c32a860313390eae10c805f00ba080c1d546818a9219f233fc219015e018464e83270c4215248ed467d8432017c02e820d032119d63548e5a8bcb04bc2684169812a05a227ec63b128d131609484c4875704840c44399825e48bc0d242198cea0d8c33a868109fa086405d80b9015e0eac48883990cfe19f421385e50d2610244b5853f0c3a12b2349c61313390866340867500be017427e8219032113f61b1836110e108660f582190d261a0433a805f00ba063c102810302521af465b856f06c622744c084fd12211af634086750172018402f83ab06c625ac4aa89110a220e647c183531e2d0866349805f00ba35a43408675015e017c02e8219007a0d8c43841f783ee0a1a349c6811d8119fe031806100be19fa345c0610caa346c4b746818c3e1a02343c5431ade13a2340c0b90762018c030805f06a2179433e84270cff262c789467d80c2017c02e8e0706a6378a1a8c06300c2017c02e867d06a20d3c6f084271e0519d605c80af00c2017433a86810cfe0a1c128832c8d03187c340900111911a0612a86808d0b32840ab46818d0210bc49a468191e619fc302867512620d9442792110b9a21fc48b83870a52430431b892c8cff018402e82848cfb018402f8351069e3c222f2c06100be17947c346758cea02e402f867d124a182c47983ab074a19fc78d868112dd19fe33a867d124a23cc1d280b90756182c03083530c3a3e1a33ec67d00c6018430b87728cfb19d435d869d200241fc46446778aa200f233ac0b900c6018402f89350cea072c48d86770d660ec4492840913163c4c1a78f028cef2a0449a4675926a3554540466b8c6e1d8a330ca6107222b3a32dc1291929137609491570ab204a41a590570d52137402983390cb6434a179c2f3090508be645822e8cb70cdc82b46298c920fec2b48d9c892b0e4424a44d18ad613820f7cfbf1f6a18a47cf40f381e613440f7465780f202fa2f3d1330bce2dda06bc0d7079d18be04180008c4b100c311c6491afd1256447810f092918060ce8cba8227194c08945ff8ac613822fdcfd509bd0efe77f8f1b077e3c422adc5af0ca2156a2fbc5f707120e4454545f7967e0e3453445f5870e0e0c53c45ef86e609fa2f4ce251c5d11162228def03b237722f3c57916d913de7c9892b00e5079e27b901a83bb07740f38efe8bcb0d4c78d45e38706294a2d1c39315a9165e568835d13a9164e07084ac8b1b1a7435385fa8b0f02543268f0e8ae31a3c35283bc89db145c25b857109d915762ae85310a562d822aec9e30a462772293c53901811426128831d231210a416845038c6e00da27ec39b1b3e20ac39444fb8ca618dc68c44f98a522cc227bd22b0c01093e0ce84b51a3a44da121c243049e00c210ec21f043a3df20e6d03d03990ebe05a83ae827f04fc50f810f13c113d625c813c820f13d45508109020e2da227aca291382043c4f544ef86b629e2080c101149d06e607587d50d5e0fcc29189950b3606e44b344eb8d5e1ac45a042e585ca3a72273c61f0e1d139613991690591132657b91c4898b0acc6b244a18d3a141a24bc52916cd125638c8340891b0e6c6a444838d3a1a8c354823289030d7c01b447f81f2053a23ec3a50db911ee7c28479902a1bc48c04477822e049c01844678a222eea230c6210b2d115e0749126861b158c18642a5854a149a001c0e10005112e2b4897888831adc7ac428d89720a32217c61f2025021e34b869f0cce17fc24a9037010e0082112c0df2256348c112801d2176442c6bd442981aa343a18fc663063d106e358871e880f0e4456542d785ae30ba1f3c64b20750f661ee83e709bd0c8635686b116fd0c168e390cc83df013c83140a78252029a01bc1ef172200dc80442c38c9620120fac5751aa507be0fa8b6503de2e0c1908b5723f22dea0fac1f503de0c8425341f583ea113c5b841f583ea29d416181ef170600dc1828b4a83eb186c1e88b7103ea279c2a38e9522f90f4635a8dae83eb0b0c0f78b83006e2d2c0fa859b0fae1c6c5bd8571096e412a190c32106af19248458fec864300dc5a5835706410dde1fd8f4c86af0d5c8308b7086af0d5c5c78037169607bc5c18a7503e60b0c1bb86111712166c4cf87d286ef192401b8b4b03de2e0c0f986c30d320ddc2e04357806e2d2c0f78b8314ea07cc30d8357213a2dc4361861b006e2d2c0f78b830d3235d41bbc39d07f622545b24357806e0c845a543058aea439c172c8671f550b0e2148f4b16e100de2208b8f05862e440f78b83006e2dc42ba9074858700dc5b881ef170615d42208357171d06661f88cd2806f0c1401b8b9108822e3c5bd81ef05850596192924e806f41844f3841b033229d41e8856d09c611045c781ef1706) (ReplayFast.packedGroup 6 0x198c20885f88177007430280bb18b2018a342c04d03a9136e098868487eb15a435e84db09b20fd41ff46bd8ad212ec03083ff07fa13822dcc5b90d4a16dc1ff84da8d0f0e34110452d8da61a32290c52d13ba14845ae452d8a2614b44ef42bb8c820aea342c11d0061054e25981528d0318f4650467f871a03aa33ec4bf06a119de1078657864a0f3a27ac65307c5088e1c383a51ace15cc0ce8222806b34bc29b84f5020600d2301cc810c8a1d3a2fdc103192906f62a281bc837714dc27a4035837600d40df40338066264a2b0c205104a36ec0bd82e289d30c6c57e8fd889bb067469d43ab841234841d583da89a30a3c21c84b7033a3f942b044c7864a0c5403144c581660842261ce2b02be3ca2258c1230ad608142a281d50eca1342257c2850502011c3df41e5825e48ba079c1e50691034e069809c801b00340794477801a17ea212c00d0cad090e006824287ff003423b43ab801a1092181c00d060506f600681bc810b00340424171801a05c20d0c00d0341032e00680ca86a3003472a4319801a2022186c00d20bd0b760068f8e84bf003412f42a7801a487a10cc00d2429055e00683fe8277003485c4139801a1e4205fc00d0f9d02ee0068318817300347f740af801a3fca031c00d017d00c6006803080c300347ea405f849a0c6c1a5828920560f3a02ec00d1fe1007e3fe83e280270fd4839400d8026086405c800d0176007c1a582630d02150c3e086f3006745d4644401f817602e40e580bb003e167c1bd80b8803f02ec05c83ab0d36004c00f8681043201841ed8133061a017c02e803310ae34143598063015e353c2888ed280c302e4006806100ba1b04142400d854e0d4400680af0172072c6b7861f234d02be42d835d11a5003609c80b9001a02bc1a8805f027601740ab803d006604bc10986c90d8a1a6c16e4157801a02e42a18720827700342718351017204ec2a181568277138c1a880b90276055e4908156827702e436486c50d360b740064139801a138c1a882190172007c00984e90d0e1b1409d869b041204cc72d400d854e138c1a8800d0172018c02f805d003e004c2748139095e34141d586b30cfe12c42d480331a9e3b4a258c0b90d660d44031813b1aba1b044328d4f10d6182476b44af86a2086469180132262159c1048993248e192463643aba11202e21a8c0b90d02418427482a7885e02e2006c2190172143415381570f9a15bc65b800d06a213742ba8d6d12890d462868d6101710a9e28682190172007c009867d0d921b1434d869d027608241538347026a0b762df813c856716bc26142a78432143409d820901721b1434d8ca50cfa017c02e801f002604cc186803310ae144442d413b8432241405c40ed9bda05b477f40b9817602e41a8821881770b7410c83270176164a05cc2dd04320c9c05c80bb00be017400f801302760a9c1d5887101da0acc09a803d0a6e164a1d5c2a704aa02e410c82a702760d9416e832710d6018c02f801f00260d2c1a281350d3a1af4749856f20ea055a159c13b0172007c00982a701da04d425c80af00c6017c10988b70a1503b6057805f00ba0d1c0198d5d01da1af2153c2a701721c2a09dc2b306ca0acc05c813b0e0d0ace09d82a791da02e488f413b82762f1a10dc15f02b6380a09dc0b90276086c41e82a707561afc40882b2875702e438642b381720b7410c832710d60c6c42086ad06a90a9e030805d19fd086e1b2813b8172007c00981350cee086416e8327017602bc38f84aa81730a9c09d821b0172181416e8219064e0c6c13c82b30756131425884ae898b0864153813b0a1a1b5c26e84e889631afc40786ad096204a427444b192a222b4442863f204e23e21d5c2a702760eaa159c2dd017209e410c831b064e0a9c09d821b0c0a0acc1d5c3ab09d10ace0ab85250d7e203c3d888110566040c257c34b09d10ace356892712d222c41aa8888854f0b7410c9175115d04ee37484c5043602e430282dd043204ec193831b04f22544456863f0e5e1314031805f07560d1444286a90d3a0e4c86185068277055c09d821b0172181429286bf102e1bfc16e85950ade1af413c83448277131410d80b90c0a017c02e801f00260a9c09d818903d6055c29284af0ae61c92153c21b0432017c02e82030312040c159421b8172181416e82ff04320c9c18d89a9118618fc10d8ff511da0e3c656421b854e143416e8219064e26a418d88c30c7e02e413c860505fe0eac1a583450b9a227408186a712aa086c07586af0fee2ffc33d84b30c0625aa153c2dd04320c9c4d4831b118618fc05c827900c6017c02e819122ae19f41018103113a0e4c26383450b9a1aa434e89550a0e1b5c4b584b3062102e610c806100be017400f801301720a1412a82a70322455c33e82030276131433b42a78a1a02e416e82190636230c030805d050a0954476838f1fea0c9c4d4863f0472208c19584b102060a9c48844b181720864030805d050a09547fa805f0312080c16e82190636230c44e8393064e26a431f81eb041a1a1205cc0b90962131a345c25b0c9634f205cc0b90963018402e8cfc8173086405c86f51b320d468478c8881731c8c2a5872f01720ace1af82b302ae0b7410c8327096223a205cc2dd043202ec05c806300c2017c02e810303120f1410183270cda17f437e8eed11d2)) (q (ReplayFast.packedGroup 6 0x65c02e82a724b20d42003c8fd07f210040a5803100ee02b473c80e9000e08440b38843077e22ca379c7d1218110463798ae486a30134860405d8d6e32f429b84b91a5e0a3409e811d056a103c208805d075a0b1c1a880ad02f20844867803d107e213426e885e86a307a41a8405d8ab207a402e444b825248bc81c416b8d52112c0b547d186c63f2a3e7c4db01720d2a0b5c33709b605ac15347cd86c60d9450545db8ca61fdc41785db0cf51d66356881d0efa0d8c1b287588f470a9c3d14447888e45023e4c4bb00b90efe0a183be8f8b094418d82888f7f41b4561838b16811ee635d8b07071628c239cc7390ebd1eae3d58a87070a29823d5c38707262b823d2c6532141092e12580f28f470b74015805c8f4330145ea8bf70dea30023cec20d0f591e6e153805c84a7094c66346258c4a29441c28a648f330e1c26e479783e2166a3c9c35f14ed14965c2852516cd1e460c980ef03210da61c88a9482bb122c33640e586d20a1a040c0e502ba020479640fb81f615cc79d478f8f1e29741c38adc8f1f0e4c1c28a828f170d7c7eb42f7864e0a24143866905ee0f2207ec0fd18f60d1a12fc25f068a0d2c09582a686cf0d8c1b28a0b13da271c4438a00854b0d9c1529243157d1c963928ae68eb3282c4e3806b13d91c965cb806b17bd1bce5ca806b17a503ce19b80f28c4b0e4c1c38abc8a2714b437983c8809b144c302868b0f160134306860b0a2618943bb8365148d1896306878b0c16013428986250e9630e2312c60d0f16182c0268b23156a144c3928759183a0e4c12a852907e618923acc2550eb217223c5c5130c0a403a3acc33920fd144e026835f0a251c7e325871e8e93051c0f3471f82d20b4404791a48a13191c28445138e92182c00e83630a262d22331c3a503550dfe19a828f033a0dfa14fc64d0fa105be0b7838b07122b3a0b7caf3071e2d32050c265046e028438f829e817716c43a6404d8076198c302804d0b621d3405d801d0f161d6412a821902dd1e2e30680bb0cc61aec16f477784aa48423acc60d0d5a0d8c5798bd5152a06640b74663809a198c3a5c01d02de2f1c390d07f0e1b0fe419b84da8cc7198c30680bb0daf0d7c8a24663809a34fc05d8605009a16c43a6860d0cc608be2b5905b0246080c0ea822f039d198e580846b0eb102ee01d804d0e9602ec3028643079a183c8c586d70e1a198c1d687208daf183c3028643079a462c00e85b10d6e34bc36b800d075a0b1a05dc74b23160134321860f0c0a1ddc3868663094a02ea3bcc28f01063a0a3bbc6430c1e18141e6918b003a16c435b8d2f131e1b5c006866507660b1a3a5d18b04aa1d2c35d80230c1e0fc4302804d0b621d34356835f06c62bdc55f8cd314cd1d2e02686050b621d343218111864e48644c7848b01620ecc374404d80760134088860d0e9609545868777242246ba3bbc60d0c0a09546bf8649181a16c48d683f10d5a334c54f404d8e960954026860502221d2c19e860d0ef214a48c783f10c4a1ddc1c0838b15c11dde5798385174501363c5874b0eee0954302918f1afe192481e804d003608244c98c6d20fa10da3c5c74b0eee09541a283390c0a463c1a58051026a1e26457866111a11de631a8fd31afd1dde3a5811104aa18146bf87638c92129a312c9990695188e12a8622809b1894879804d24a11d7609b80008e971d2c088860d0ec51d2e088860d0eba0d7c01b8fd3159e1ab43a5477186be2d623aec1110c1a1d743b1c35f0ebf2b3c1c28b3a8ebb18146bf86350eb31ab41af8037159e1d2e2d0870900d62cea372c6e5079d198618a83b288d719843a5839314ed044601d918b022211ac35d825520a111ae8c5825508d51c7e05e915888d704448c5860f07e2190c302852908d61c3432786ad06c60d7c55f8037165a18ec3ab470d8d1a09ac386446b875a183c2d886b70dae0b1c56c875908d61c7a386ce290bf90446386918b02220c9c4c7864f04aa1aec011875d0ebe127c58586ad06be29ac5518b308ebf0d7c5ae8d1116c11d7635d80230eba0d7c5b08a6b1662088c5af41118e1a14a48c5860f07e21aec0118255131e193c3b1849f1d1e1d7c1af81108ec7183c4c7864f2316095429483f10d76008c240875f0c760d7c5648ac7157a088c528475f8d5a1d7c3ab8763070e0e0c528476386be42ac563475f8ebe1d841af8abc8ec30e4c1c78a648ebf0d7c8558b348ebb18142d886b70dae462c3078053093e100c220875904da0ab41634757870a0a3c6538691074115862be812124221a8c2b0474387ee376a392c7430e49172632485c88e9b0fec6ed47498c1a1d220b7c25502dd1d2e19e838f0cc1108625e873480cf10840334717865a1c5a3a4c60b17151d1618d89928e8718dc31f8b208e7f0e4c4ca473b96b200dc21c8b7c8e730e3c1c18ae08e6b095c12380308e67018439140bf879602fc2d547318c96443a0b7c01d0c0a17140b7872f8b6616d426d472598e618ec591472387fe40e2390d2330c61144e193898f0de6342a007c00f17ce144c5ed471f8c8635d43d585c28b93007430285c907ee055a386cab3003a1814385d1ff1d623bc2383c53b0181079e2d981e68937128c24d80628dfb11ac56c46f58c7210e484046878722043c188422184421a1c1c3839315a51bce75883ce8dd312a43a790228daf) (q (ReplayFast.packedGroup 6 0x13435686bf101e11943898313044203aa05cc3670a8a158c09480591cb6470c27086a9097a0fec0b380b906910fd608c824907e90bc6178835f16850bc6026800f06461184389907105e1191e324811907f61a3c8b986bc88c30c8c01d86bb06be0b7c3c58b430ca2076e2d781da864711841b38085064609540658533002a00a424f840288c3118419145a38c86187485b922d079a1cca191c085001e01341af8b43081e127c838872f05e105ee3238c95049a0c7449e817b024a0b44191809888c302142258366810b003c1b3804d08c202147e586ad0d7e203c23282210de618ec38984bf9152032a232c7b1020a096c6a6834506960fc419c83370206049401884cd07ee25346ea8bd0810b11840078367009a04a402c808504421bca065c0cb04aa1a9c823408580b218ec39788a902d50166042810504b6016464d91c308020a9a230c00f009a1aec3568fcb06be299c35f880f102a1ec434a84bf157e1e3401d905108c21aec321861d216e203c46583670d5a3c2c1e68dd507fe18a4264400f86ce1ddc00743138b46475427b8bdc801f0d7c1b3800f009a1aec5a1851d0626019c38b802305be3e1440788150f621a5423085b10c26376c1f88dab238d0c4e1af8b430a3a1aec57b806706261c5a033c567040a048c2a29164801f0d9c02686bb00ce003c1af87590d7e203c40a87b10d2a119438b817d0c761ddc3c6c78d157d1c5e3bb905088cb019c007804d0d7e205434a880f0f620d7c1b386bb08ca1c5c6ec878d968640fc128803b07e214cc230475986ce1aec3bb819e8e2f1ddc1524465a0a2048464a87d080cf3f2c1af804d06ce11942b581230d761afc40791c301d2232c38b83fb1b36108403347178d761ab42bd80230c45119602686bf102a1a5435d835f004603a4152803b08c10d9e3e6836308ca1f841b3446586c611941b2878d138e1c5c31d87588f1b0d8c1b3878d0fc11d8612d81050ec105ae0b583468ee70a9c1a244838aa6478a096c12d02360c62191c64701620c8c24182ca8c1700ec128864b06e517ee31b918086cf1f341b185fb0c160d9c3b983510e2718ec31b8af28bf70d8c3c68ee5009a182c35f88150de2203c3d88d4d03ca01341f887130bf613323c6c64b1dca039c12a876180b210041fc88fd0f351cbe31d863915c90d9e1b1804d0c163b940f280e90e5e0d9a3a1c63b02f91d065738be117ba07845cb472f81d2095435f88150de2203c3d8864b0e261e346a5471397c219ac5ee46238c6e18e45ea460b8c8618746238ee48b472e5c1478ae686ff2fc41bf8b9c8a6718748c445098b5e099a25fc63b1b9911960748ee486e70b2c168837315f911865a18b4905662d32220c3bd02321cbc6cd405991fa068403886a700b1103e30e850883cf16c40f343a78a320e9a0abc2af02ad0e561c2876086e3191c23042c18da24572157c5b30e85076e30581da84b318e412c42678d62119211ec78b11b5087e10f921c838719046104085820a02120d0c105034100fe30980ba800f001c0f2803f1a7e070c01d8789240e0e1410fc5290a5e2c220e1c03f03ca087c0e1921104064264101921104a615643d1844104ce09ac389421f807e079469f86bb038615f409082030f12152c23f818c838700fc0f28253000e15643d185b71a7e013401d85a30d7e203c3d88613235a0b045e3403f807e143401d81e5000e1f8c8f7853307260e141d5852914fd00fe0f286230ab2097c01687e30d7600fc35b84bf081e478c0198552807f00ec0f286230ab2097c01782a10fc60ed4003804d0d76052c2a786131f523ca412a81b1067a0d2c7bb82af043e08f43a0839506e23d6c0e181c71ed63a440ad81d9007e1e7a3f1c0e90c451f5e30985b104aa46b43e9cbc700a21f022d1c7d3070e168a3e9ca7f070a295a0a5caf920f2052a311c0070076188a10cc21907260e1454246238fa60e4c1c286228fa71f4c1c3836513891f4e1b289ac84332b7c1c38a5e83cb0794003803b0eee08820cbc5b1032d079610c82550b9a462c25340e9825e07940d2825501d1086601d8219000e1f4c3eb8cbd23de0e2c3f0c5290a6a28023ebc03b0442001a3e9c255000e00ec10c8221197a1f4402686bf101e1ec430985b1235a1e361f8878d09991f463e88ae7070a2e5a3e8c38b07022b523dcc613231d0866003804d0076088410c850d0f7204bc0f291cc8ee70d9438bc9b30726271a311c3651361086611086bf101e1ec430985b104aa46b41f880e90432188c1c28b971ae22e62311d0a51ae22ba210cc38b070242946b88ad681d303a410c45cd8c26188a1dfc3bf15e20e4c54943bf87160e3452f42cf859e2e541c38a8a861f0c3c5d0838715250c3e1c6838115090b3e1c6838114f9024e00d809300a23c3a003c03b000d0126024804309ca09fa151c2d1059e028618782a280bb1a8c49e40078c2616c412a91ad1afe192400385cd1d8a0d2c87983dd0c261dcc1338f8123160572003c61304aa462c2d891ad000e2f1c83f85591d8a01440f484af1f02099c0ae40078c2609546bf8649231616c48d68ec506960144257800704ce43cc1ee8f8110161c5a003c61304aa35fc324918b0b6246b402688fd07f2100402e80a1004e01ec05680b5065a001a050c2a7014200c202ec6130b6246b420083f904aa35fc36786350d5a) (ReplayFast.packedGroup 6 0x319a022cab9187a2c9c39f8b28807300e435d804d008a153c16b821d02960a06189826d04f6060a125c02d003604d210ec0390d76011416b824b000e09545e387c100a2352c3248297009a1ab435f880f102a1bc41b442138162084a0fec0a5211a12b2022c03903fa0874022834506960cdc0c0800706fe0f1c13a828086ff01141a5818502ee013435d8271062a060c4558c28808b013435d804504ee09b44688c290a9615643d1802d1f22053c1a98f28843b07f410e836d869606046af421d84f607f612a834b024a00e402686bb0d5a07f41068c29043a001c2ac87a30d7e203c40a86f104820f241b4c2ff06362c042bd878f0f56194433d42418c920fdc6a5421d83fa09541a2833700720f14003829683fb00e43c486bb06d100e601c8255068a0d2c35381fd0f8201442e241fd84aa0d2c1a286a70072049434585c51a7a00440f486d30c9207f40c28181079e0f2c17684a7109616aa0fec1fd041a129a0fec345066e0f2c1428275220610f20c1cf2906a63e4207ec58d1c16103433640c5890e164a01cc42f0c0a09541a2834b065e00e43e0854f05ae052c02187d7018a199c0378f2b02be38b2062ca4f146628a452484b308121abc2d786510aa900e612a8345066e0d2c217861300720f3c0c0829680730ed419e815106da1dd42eb8253068a0cdc1a58315064a09f4139831b053a025c01c8183041a30a410e4039876a0cf40a8836d0c4e1bec38887370eea175c1a282410b2203f423f80c503fa1f6c01c8e7706a6394a120cc290a96087603786671ef238b410e803904810da62a587ac81330d2c09281050e620b2c04c80b104650d9e1c984d086470d1c23f818886270d2c02187c083fb0db431386fb1bea1f6c72883531cd503162228313064603140fe4297852e0f22156c2ad0791014e028805306950d2613d8263030a0d2a191cdbf06a63702189cddf06a637da188c747219e04c41a542d98ca60b6213cc5bd0b520f3c13c88fd068a1aa435383370ab21f3c1f7846323550c3e1fd84a6859f270455189fe854b23442a4826304ee1e720f2c4b303c90a4669f8311187907961c38310837b06f42918511189506f677a8c3483430fcc148418b964e04147d3416f98f218243a587d718e905ae55c8c3d0d5e059c5938219179a137463340599a9a135402c41679a9a096c3e940498636325412680490f81012e6cd811907f615a432491c31e1e012c23b824900ad029e1f8807480cf416c033405d8232366c1de8117024e0c62007c36300ba062c053800f06ce01345788167077e05bc0b58bdf093e3014294917682df029c0078167077e2bc4497805d03160d9c0268f6d037a05bc5ef418b86c6062a0b5c11902d5062e0c580a7001e059c1df805d06ce01344978af117f605ac5ef817d0c7e032c602416b825205aa0c5c363014e003c0b383bf009a2bc45fd8f6d0229059e1b3877700b9045629790c0814f0d9c053810500b9029e1b180a7001e0d9c5e9805d17ea045431e840f1809045632d8bdf1a9a0fc4187917e814f0d9c6ec805da3ae003e1b1800f02ce0d9c02e80a7022a06840f2871303160884026816e83cb068408a822106ce003c02e8167014e013424f916b218218ec25f41a182ce1ddc1b3418b83ca1c943c18740822b0d9c02e8167020b041412d8171024a04540d083f70ee505c612d864d069205c4353917a82e3096c082834902e21a9c79840a78ad2029a0b7c5292181059e1b3800f00ba1c1c0b3804d0d760b7c82884cb0c6e11e20b3c05d001e0d9c02680b90e0e0e7c24f90710d760d7c0cf90510e862afa05cc03b04a20c741f3861d12b102165a28391151d01761b1816700ba2c0435680b90b421c24208804d010a059c02e8b0101721ab42bb86f103ca13d43d040b9801e02e4042836700ba088429f82050ace048441281cf00821bac0c5416786c60d9c05c805d010a15840b380ca810b0d8c02e816f20e20214026831282df0d8c042804d06260d9c007805d010a416c580804d0f7e05bc23c84ca810b0d8c1cf805d009a021439790710d760c8c860408586ce02e41af88cb0b4501761b182a5001e0d9c05c86ad059e0214082825b00ba188c2bd8823105e1ecc6a680af068a0d2c1b490f30d3a0f746418fa280bb02e41b380850eee0172042c2cf054a013435d905115ee14a404242f184a201c2167c2a5009a0dfc178894d059e14a435f804d101e20543d886f109ea0da2178c2f106fe02e402e836685e30dfc152804d151a17dc29486bf102a1bc420784f505e10dfe1b38dd9054a013435d802306fe0c8c35f437f8d96013440787b108f20da65f08bd507822fda191c52920a10c4e31186ad06be15ec59f8b4d0fee13d2152c0b9001e06ec32583f908320a92178c36916990a96318817b875a008205cc36302f61cbc15280b9044214bc5488aed0d5a1684384837e854b0d8c05c8367001e416c8b5417b86c605ec05c86bb240a196c1b3417b81721aec297819e81730d8c02680b90e5e05ec11090c082f70d9c3bb80b90e5e013415290c0817302e420784a681730d9c6ec804d0d761afc40780b9229a18e426440b9809a1afc40787b1001e0d9c05c817b1b560fcc59f8383172905ee5cd8b448173416c7e840858c724302007c363001d017602e817a801f003c042832305e202e41b391eb03ca))))) (q (q (q (ReplayFast.packedGroup 6 0x9c02c844b000e08841d6842f04aa0d2c1a2869d0d4e003c0c591790196199c0378d8f0f29032e3dc861321e60f747c0848b228102a61ce920880b310bc02c40798b6e40dc223405984aa0d143539047068a0cdc013834b024a016400383ad00f245e415084a70b9a09040de806f0cce0b747d080a9118902be0578b0e80f3001c00740599a7e009a022ca4d13fe293c5e589d4807b0e4c1c58a96804f06dc02c8007075a011400a8025015a02dc1088079026a158c01385430396163c2d54027808a001c056821102f2009c01e885306c621ca013c045015a02dc01380dd01cd009e0038045075a02b41088079002a009409a84d5016a009c12a87b90a66035a022cbc7008a032c00383ad049610bc12a83450fa614cc354869d0f721dec0c0800f0cce0ad48bc806f05ae3eea057cc3d1a062ec2022cbc7085e001c08e84c5019601642a78255015e0d143e087d30d3a006c3dc8415008904765e3842f0196001c1d68255068a1f043e986a721621ee42e386670c6a003c8bc806f1b1e3d8c70f816d059d032e02c80cb023a19d41a3411d819601642b1811d02621c8426c41318d521f22065cbc700b214dc26a84cf0262047412a84410f720c641a282a701fe032a02cc00700b202b41d7804302f202dc10a858b02ce052c07b83a519b2240a0b3c863109a20fc111885e80f305e403b807900ca00241d1883e80b306140b38185127a093464a81e500b206160c281e9178e3af400383ad001e08543bd803d001210bc2f689d513fe29346c2823483d306142178552830b2f1c12a818503ca0d120c2c255030a0d2c26a8532830b09540c241e58d4e1aa4386816a836f036c0214185868a1a9c1de84a68303105c9158f068297052c0b6815b1bc5052e77b815f1bf10046021822901b202c400840fd8a9a42542a940d7865a32ba065d1ab07dd031658a81f5163d014e21c8a3c80871d1c86780430695004611982c8800f0044003855920fe09545e380af0d3a1a9c81580c5030a05dc28380531abe1712062d02b008603f2008c0c5002101160ba850a802309540088007019615641a2869d0d520d2c1e7804502ea035c28540cb8cc20c541a583450022156434e86a9000e0f2c0ba836f0a15004600880c58d4641fa008c42f029603140c08011079e128c3db80cb0e5500460db8010837b086479c821c83030c9c062c0c5037a060206bc1e5009e0d0c12280d70bc217c414341e5851217ac13f40c5818a07942ac814b20fe001c354869d0672120c12987a304aa09020f2c14b04aa11020dec5cd0295060e3bd85048297052c253418184aa01120a5c3270149014e02981e8814b0f3c1e480a50e9d04f60ba9079029104ae041922881af130433e8030800f04ac06b8007069609dc1e7820307a904ae06b8007024204ac81580fd8cae433a06bc42f01ae001c019854b1a7e154206bc42f01ae001c07e813d07560fdc086825e827b001c1d580d7094d03f600383ab000e179461482e701ae1f9425340d7800e035c07e86430c3603a436191a70d2e44c207ec023000d035e10181210645001e0038d3f01fa0c4419280d68117022c55940fd800e03f412a834506960044386818104aa052c0038563068a1a8c36a82850d5204f413c87b901fd060612a83450d4e060486283c8830309cc2e2416f946615e451e414b800e09541a2834b01fa00443868255068a1a9c3548007029605ae26c86d30b8d052e0038d3f085e1542024c0ed0092017a07ec00704b60d1435180fd0ac622ea07ec00704b6192c1a283370d3a1a8c3548d3f1cae03f416582f30466084c1e340fd868a0d2c09886a7077a373a079c56908e9017e02f8e090b9e383a024c0ed02da057c77c85d31de500e617a829c800f001c12a8039178a40ac1a54039807209540798007064e0a2430b82968073001c01c80fd009209dc46883cf0792156475880a50c0503f601c8007200e00e407e834320fd03f61a3869d0d860c8c106854b049d022e699870a80bf17440454049869606045e24045868a0cdc14b40398c3a001e01c8007008a2894024814b00be153c0b7828080bf1b0c8d3869d0cee1d1c1a24049808a001c13d8312808b001c01c804901fa07944688277068a0d2c138833908fe040c0c2827d0e5a060c1bf85c900be011207ec007009200e40de854b02d6094c12a8345069615640bb81810f460f2c1e782ed04e20dfc07e818318f2182463a416b800e09ec1b6405f987a0fcc611404986921c52003c0390092001c512805f043210bc2a7816f078229341cf90c081db086c0764007809200e40b582a5115e083439683230206079412a8345050a0cdc10c8275000e314c61e8b27052107966168c530a2230f20b5c049007206f42178255068a0d2c1448285066e040c18d831504d2001c55c8c53187a2f3459381e4809300e43028255068a1a8c1318a2500920da42178719160205aa1b4c25504c61f4c3b18d4a84c709541a581030ab2181401c82530f46098c152879d0e5a143410c824106d1098e12a855904a61e8c1a581030c0a00e40de83bf04c609041e2821906d10f161a2869d0d461aa418d80998c9602621dfc42f0a9505ae1df816a82df01340b743c18296130a1dfc21921810e7e525863f13a50da658090c118a630f4148c4b30521093e853818e843b2ae461e8bcd049e) (ReplayFast.packedGroup 6 0xb848b484e88687102474543398ac61514399806107f2136219bc545059d062e320919707e6062a197c53701810c9687d80d321220a22191cad10c7e2e4a18ac6590c761d52189c659006d0b7616e85b50e990c462d783a085eb42bc7068c7e85e7043c632843a85db18ec01b41b98c8206e2173c5171d010b7615783ff0c510b5e02d90c0859f004c2b884210d1d0b3629185751a890b2e2b982bc859315d415ec59510ce3d1a153c65505790a96233883485431824079429d8c1210b214bcab9021e30f2148cc3b021e2ada141cda321c50a06587810f14c5009e01384a684ff05041ec427987020e0c5a74275833a2dfa139c5f5167a0e44544427184e22b441c28b3c84e30e3c1c18ae281e7195468c405780ae03ca105c535041501ee47f803680ef01ec03b82cc845708ac018411f88da11bc16091308123047c048426f870615ea131cfaf0bb23e1a0e3c1c70722071c1c78a5884bf0d7c1b18b4284b7020c21c8e8c84b3088411941bf820606740df42558a5247ca129c7ad049f036c255405b95b6016a009c4bb002509363578756849718dc4a441538a2a054a122c387083909062d88748846b09bc2724233935e0e1c4eb422187220e0c4d8421d8caa0f8a10dc0db2431086619d8d2c842b14fc843413f823e1a12085c4cd1b56042c09f89ba825b1a9409681a484231da435f42078c4a0e541c885e2830b1ab43ca40a7801e061432580a700760c6c377837283cb0b8418d860b040610fa0c2c0a7040e004402686bb06ca0d7c0c2802304160d7c35686bf101e079483d87390af50616008820706be41ec007804d0d76031c0c2916703cb41ec86086bf102a1bc40f2420b8302416c29789e2840f029c019800e83cb00dc27a81e4800b0c6c00241ef87e21ee20f4c56b00e204b48dc41e595820e1459741858ebe06120ebd18307ae338202dc05b1591068e0d18acf0c822d620e3cac7072629ba06cc0d905a106de1c8857a834718f431f8ac0814f003c053864b1fb20b8401d80cb8636032a053c00f018e029a0c2cb6702fa2e12053c185014e00440d1835f092d068e1af81851602029c0078011009a00dc0d1852915860e4c53541a38d5a075a0c5d12d08b9029e00780c7030a062c053801106be14bc5c240a78022062c0c2877106be1ab48f28a77159e1cec05381ba83170614580800f002201340d181c700220614026800f1602068c0db818a8347068c1af86ad006e075e2bd85da8347068c09d8535039307241c8838f135907264e18393135d071e1af852f16a906de29781b714b60e3c53841b78726071a0c5c0110902004435685770d061b340c58439106e06dc3dc83f108b106de1af852f1701062e1af852f16ed06165808011009a061423590c0830b2c04008804d036e1afc0c5880f160206148a641b78022013435f88150de206dc86084f521de00da0dbc80f229a205437881b6838f0e4456441bd960243020dbc3910bf600da0c5c35f14d106161c983911581060629791ca828b0264204814482db2a9c1118bb682cf28f421c8a1a82bb14ec63e415b97ae301c21c8bf882970cd41c28b9e827b067425b8258826b158c8e1413181c212a2082c105160a18f4595401f803e166a097c56d0b0d02be31f80ae824b193c3ca41058c8218fc61240e984d609bc34640b5873a115202cc083197100f601e8af5007a0162057c38b0ff1028e6038381179901f6132828280f329343298a4e808b151c64e4043a122181c04e402f894a1d1a013d01f08e9004612a802700f2159c91b802700f2004412f8cf3015a001c007807d008610bc0bc8667075a45e4037802f10e500462178010805f3c740af8e1e802300bc03e8667004e001c00783ad00f216448bc806f01d209543bb8345065e011412a83450d3a1aa47ba834b0eee028c0d8864b00220a8c70f81c703923d3c7b181d702da3602022c00f22f20eb46c7802f0ace0a8405780450a563eec05a85a91ec502d60ad816d1e3a387c1149225027a074203ed07f0c263a1c0138007020a097c05b80b5001e19b403e41058c261a9c08283dd23590416309843d1c160be40ae4087817a0ec203ec01d00fa01ec1d689a722f207ba03cc027000e01e412f8087001e15b422b842f134e260c4a189911e7a255a03cc02700f20414011411d9f7e3ec42138e1e80f301e41f483dd023a46b2073c5d10b9e3dfa03cc11d000e0eb4013800f00f20494074842f0eee45e403780e6824b10f483f411d80f2009c309842f000e003c1d6917900de03a43bb80e78aa617b47dd4087840e20a203cc007075a01e401080270fca039a03cc0e7004e01e404387cb0d2e2a02043c0270eee009c00380e700fa097c00783df073245e403c8645075a154c2f68d871fd901e6013800700fa097c007802d092219b4333880b05f2047404386190d6601e2043c007075a45e40438fec823b41f42b68469086e479c0e940878d46021c11d827b0689041664e8a810d3a15f41a3812f01f9039e21780270046129a050c00f22f102661d2839d173101a6034820b032101661c68a62804f009c02c8253049a041432580d7127a0cdc34e86a30d52028404c40d79ba60b2a065c8210bdd016602c82550c3a401a02cc027000e0eb41298059001e10bc12a85cd048201bc8bc83450cce1e8c6c7832f134e244c68188c480b3)) (q (ReplayFast.packedGroup 6 0x1b24286835d010e29ac5af85790f8e0674598408782860154130805f000e04dc82a80870812069c0a68ea9083e109c74f81ed1b8d021e259814300aa098402f80070d921434361835d0d3213c43de87b112be465c53483010215017e02a83990d92098436186b30a1a00441ae836114ce2d045a18b490966257c0a1840906d5015605e839901aa02c4078874722460534364859f0b52015407b801106ba0d848fb40558b2206c405e839922461b0c35980870d9216a42cf841301aa0b4c0a680b101e21d1c076869704c2159c02a833d04de18241e2849f1b760b8c923405581621d1c0a6808900aa00444f2405588a20b4c2b381b10b2218240b8840900be3d9c7118f2303b201541a9865f1f160be47e240898022277a02fc2d30b0215fc02a8dfd0f0e033470b82ef05d6017a02ac05501920dcc0448e7082e3490443640ed81da05c41ad801103b905c62288a0310a205c450441dd88a2277c4f2884702e310242f48fc31ed207742bf80c881e302f41cc86c30d3a0d1436485a904c2159c078827d051103c605e83990d86035434c82eb095e171206ac0bd07321b0c35980d501c2037606d80e481ab159c04380bd07321b242d486c31f9210940e881e301aa037205ec9931a42131c043c0bd010e0ecc64440878ace12141cc86c30d66021c01086c90b5203c424e80b3017a039419686d5058a347a078c0b30ace08a4867873d03da004400b925107321b24130817101e109f611480f084df0d6c5044115854a439a048c091159e2cec35683a5066a08ea048cb3b01221aec01b804d05be1b5c01d872d074a149480b40918122029c128827d012211ac0d1804d04de04545c2427d8d760b7c04886d703ca08ba137c09111d6029c36b824704ae0ce2048c26f0d760b7c04886d684df09bc36b804b07f619242b48545024e004c1fa80979e1e025c80e805684df09bc5b987070dad09be5c28b7d009a0e9a0fdc63708f5018e322806322422a0434b8fdd00c6448454086b513be3274286869713b2278c84290e705ca20bc4d7877f03f6275c4e18d95006d08f636186c90d321ad43a6854c80c72124193898f0c3a122c25191db05f2018a11dcd03006d081601d89e483d307a430f81e9040a2c2411ac6c30d32139a0f4cc3706be07a2102cbaf186a0e940088b6106621ac468142018b5e19640d641e980222d820e9c66905f203a20d6c63b051e0cd433141a597260e0c5e740dd88e2037465541718b5205c4253856d03a505c607e8a810d36069207ac137026603d426c41579f921b0a097c01120a10436157873502ad01c6325825100e206b400586d508e6043204ac60905bd01c6038812f012905a61cd826e812b002c38c825102d2017401d861f024200d4013840f0022483c04a82de82d3187c1cc412f8b6a0b8490d890a8243003c48590d505c101c6325800b04a233740384095833e0b2c182402d8e32002e013864b0d421a5c34f86a30076103c128870f0cce0f5c016802100160b4411a827d05520d3c11d402d800a44f2013c095004e0b040fd4027805a009c0908170804f009c04a864b04a2187c086d1bb0545009e01380950c9646ec12882a2804f05a401682050ada008c086823d040207ac04a864b025e07a401383f1033e4144907859b0faa1ec46d58304825f16fc097423d87ee16cc178402d812a15b411e801106de00b400d83f7102616a41f5872703a50dbe11e80950c9612648059031246508f611e816906dd08f62b680231b06186c34f870e822710e40894035806a004411e434b889a1b52148c76b0681085631b8573208900d65e4829118ee08542078034852319cc1488215156e0e1c1f7863718e90a463588011171908561f3803506ba1f74524414b874a43d201acbc9006a31ac1f68ab70446318a01acc75006a31446318007171a0cc41f68ab7164a26845e4819d06ce052c60f87810f660d745248337069630ec1488ce0806b318c1f1840d183e2f2459283ed156e020c0038b8d033a00d42b18c3b080e1ca43be9138806b0fb455b819d164a0e4c10a856f074a44e4349878518761b8401a440d98c6001c5c686b107da2adc592849f18ee2f2431f879887c7001c1f18b8c87df0e94037879487db2c940038b8d0d620cc463a8bc91a060d741cb8cfb14910aee04186410b420aec38083e985fe41940e043e7800e2e321f1c35d14910f7e32990fe87b318dc82240c981921e1a1ebc5c70d9e1aaa1eac33106810f164f4835b1419097e12f919516e90a061408ad085070a0c6d18a7884171aec105409180ba04641fd856904060244091824708ed082e1059166878318fc3434369881e0c6c1288368877f188404543bd80d60e9477443b1935e270c15d89da875f0e944ff439f88323fdc1f640f183aa07440788b0287330044890437386e6107c2158dfc84df1ac41c086370ca6044c137881d105e1df436f855709190556259851102a90e5635883910aed0e2e091820510490dfe4ea828f13fd0dce7b284271bf50dbe9018f7086db104c20b80b311a909fe13f84168317122c3374169863609440b4415b97c62f5c54b8bef15ea056c0c540e38caa12cc2048d710f6a1ebc34a87bb01c60d4c278425d8d4a0974030436982d2029a1b1c28b00e50d2e2888c3a84f309e47f18b3c86930fcc8a941e987f607a21a3c64b04a2) (q (ReplayFast.packedGroup 6 0x9600a849f00be190c012861d0052170c8c4869f0d4e1a6402388010ac615142d540298c86187413b84a504a2127c0208025130e004434691ab04da017c01188d1005200bc0c68819001e03243d4806d09de2a5a036c081069e0e8a017c6430c3a09dc0088025130e005402f80290b56158c011825111a2127c346864f1cca073482985ad0482003c0ad802f060a132412f835b006e04f459e402f95722a9c53c8aaf1bae2a62014c64304ee127424f805f0b4a441c1a540258c3a00bc0f69188802b4834321861d093e1614069868d094a167400a81390695005624f83a90046103c0698e750c3a190c3468011091e00540128029019201b430784031a5e04cc468800e81a7187424f83a90046103c2c2848f064e0c0c06980f08203008456c405f8c3a190c24f839f00bd03c600780c9803a231444f89a71286096c4c1405f8c86402c02f822524ae1a3204ec5b30b8d017e321849f093a169c1a54059943645844e0404382a200441cc8b3d074a010c30e8023131e0154064864f0a621e5c43386da8087004459e833500860544084859701e200d401f8f1f0139010e0a880110212165c0808641167a09c41d28043172601643028613085a00d202cc15100222cf41d280550a6210cc5bf40438c8205441cc861d064e008c321805f00aa486406480430216037c0f8805882170494346410982a2033a07bc385051e0cd42d7865103c217740d540f186ba0d940088b9301e23c6441986f101ee19ac01b40f786ba0d940088609172503c6008835d06ca0e9459e405580020154078835d06ca00445c340f1948a0d7c00889e280ab000402a835d01e20e944fb40f180020154503835d20aa28fc36186b5145a1a5c4318a410112290c071c3270a262b62044cf191c1a0aca02ac0010d861b2435a854d002200044f186c30d6a1a6434b86c90e9a000425386431aea053440282b103da019481782d480a7004401b40398e9a0fec08c812c8003017c02a808900022704361869900a6376c1f886b3137a448c4dc8261136e1b242868039093e26fa029c05f00aa000404489c10d861acc4de91231372102413089b70d9214344da83f303fe15e44dd400180be0004029912304c21b0c35980e3142e284c50886af096603c44e48393143233441a684fc81e308d402940e380a6159436186970389014e1cc800700be02240008a1b093e27ac198839100e227fc52789d5074a293491e8cd706f900060008053019f0d1c1cc4053846a000201cc60901c50006044805f0002275489186c904c21b0c35989cd0a1a272c4e8840907e607fc2bc89ce8003022402f8001019e293c1cc80550022020c0448453064a03c402f8643131e48b485b83cd094a00e44ff90cf05ee0c7c52680530ef1033e02a8011010602242298325000203c42b1805f021208e406783f103761ee407b8034819f033c4f5410980be004404489eb0662015404180f10212017c0448399002227ac085810310e619040418393026a043417f812b0eb61b8c22f83f1084610843dc410d80be02242b1801113d61ac443983990c82043410791db04ca259c1f8847704ae1ee2086c3cf0731042e041839306821db43b781af0dc20fa4095410980aa0044041808900be27ac1988399072600d4084810306821db43b3876f035e06a4370812b03820bfc0f59199078d042600880f10ac634bc07bca3301e209fc304834280030154229832500221904041839300be098436186b3036604dc00081a7021227741ad833f14020a8407b410980aa0044130813701060004364850d224619041c9805f021e0d244ef40f78d861b2428686b304c2448c008808308a6017c02a80f7143a288c513840905ee39d40a6836d1cb239ec1a9826d1cfd03de07b89df13ca0fcc204920b03fd03de19883f30929022635d8399000e0d7c02f808900e2275c19a89c30d5a02761d2823a8113017c02a80a713b61aec12881c91386190411c83990d5a0ec417f83c9072e0614327898f009a00dc16c89e880bf022402f912306ca339402f9123073219dc04e90cf002e043402f912301120d941cc86770e7a34bc02a822901e2032408080830526165a04ec36500be448c1cc80890cee01543e2809d0e320cbc0838137053102762cb80c9013a040404180f101ee34bc0b181730ef636fa080c35d16b503de0788d2f0a6e1dec6e2815f1cb903c6083875c8113017c8918087800e0e6202fc05f000e0d94044808706ba03c401d8ad081e30d94043835d16ea050c02a80f116d2041c09b8515029a153c75240f1811202ec043835d06ca01540648b3d066a2d6c5ba8b3d006e0d9c5bf40ed847207ba06ac64106a1033611c82ba81130d741b2808700222dd40a1803500aa032402f851f081203342b1827f01aa022407681012286053479240ed8022022c17b8597093e08a40a68b5b0106396206ac055002200d45ba8409019a158c13f8af91e4a3c848a184d5172614cc01782f6811300d40088b750812022476b82f722862e4a066c54f020e04dc07f8ed281930d741b2801114f1021e1ae805504c2017c003813720aa021c5b78a6d16ba04240648b730c1219543338ee28193001c02a8a6d04c204dc82a808b05ee127c56282290c5e2d4205ec7af03521ed434a86090caa1b6c1a785de81130db40a68ea0810f0154130805f000e) (ReplayFast.packedGroup 6 0x34c4f990a110621c7479a418d831a456c0d5418d835627e40c68a8113f9063603180d3034e06342868063057a034a0c6c1ab0d8a06344fe806301a606ac0d486b30d6a27e44f98517057906a603180d3034f15cc4fa418d83561b2431081aa80c70634031801106b1063603181ab031a14342a1853d13e2001c4f9803f04b20e3c4e289fb002a009c4fe89ef07e606a20c6c00700c6017c12c83db0ade27ec1ec801513f903d602780f480c727ec031805f002a13ec4fe40638d62063202fc1ab0c0a017c008803f0d62018c4fc860913fa00541e880d313e60cc44fd85af09da27d2031ce870355017e008803f13f6018c4fe863713e206bc25986af0c0a06ac02f80d303660fc40d4850d0d8e1a5c35981a713f2208c2d7841a835335c43d781a907be27d20d9c6050366069c36792448367018c4fe81af13e206ac304815513f243f44f7405f80c627f44f881af13f618dc259850f0d5e06ac0d983f1194e017c0928358836727ec31b81ab1e9a017c40e81a90f49018e4f881af096627ec35781ab002a034c2878011019a00fc4e2805f0c762074653830700c506be0d586051ae627ca0d5c1a113fd069e1c7822112c627120d0c35f031b004401f40f581ea13820c2c571014d002e005895a830308243b281d082e70b0c3258cb518ba171a0b8c119066d059e1f98c8482c71824335415f82320b3a0adc11905b902460488b92827b14341b2835d0d92010a05fc0bf079d04e631e8458826715241d5412d870a0802075c251004e029a066c25101d5022e30e808a80b704ac5c380cd025a2e141b4805a825b00dc066805b02562e1c01d82e104a22e04053828b09ee0d1c286864722cd04ae02d80cd024b0c6c170825112b9043664381f8819b03345c0803b00b50336066804d170e18142e5805b021a192c18e83710e0a01c490c410d8c122e12066c19f168e03345c2810d23fa034a086c8330de220bc08681e9019a2e145a3805b043a2d540138a710a0619fa086c0cd170a2d1c6c988330de2016c10e837716a9033602d807586e2122c14a405b80ea2e1c743805b170a00dc03a8b870c3e01548308b6d170218242f382f480b72b2401b805b00ea2e1c54086b317020804069407580b62b2401b863b00ea013435d86ad2182143410591670302067c5388c7d0182029c08180cd16a901d656486bb006e013431d807507f6459c16b4075809a00dc35d80750046082c0fd8b8480eb2d54564803707e21ab4538807508722dda085c6b1071e042631f858281e3004416f40d381a62f0c00880f081a7187c0088b3700aa0d7c1ad8bc3173a034c36440f186be2cda075c61b081e0c7438f40d3a0c2034c360908881a72ecc2a381e9000e2cdc82a86c3177e1a6406987af232e40fc1808ba881a72ecc0f484b304ce16bc5e040af8ca6110a040c35f007d018e28489f880bf00fc1c789c4808308a481581d0807f00fc085803f00be113c03189e90082278c4ef91350591010602f803f00c604244f4403f80be018c4f489eb0102010401f832f13ca277c32a81db006d02064f5806313d218344f1852f01d1017e02f80810c3e09544f5408180be00042ae405f8102034c30f810b00c627a40d9805f13b627741f980f11386334c4d7863d0caa10b4057839713b232248d340d38102018c4f486090215022631e81a0810327ac03189e90c1a03a202fc1b300c627a402f808113d6183429086bf1022034c4d7835500e2270a040c05f13ba277c25981b31d0e277c4f2806313d200dc04482b30b5e1f7c1a6880280bf017c04081cb0ab90206324805f006e020401389c313ae0a3c1c2806313d2194c31b89dd036609341f883a11b2e3c32040c037036626bc03189e90ca618dc55189d680bf277403189e913d6017c7c2880f102a1bc401b86370ca6020411980ea81d307ec01b406380c6043407480150c36469a074c10d13ba276c0d989eb014e008c1f989af19a603a2086c10d024a04ac89a4125824a27ac30d83d113be3a1c221831313c90496092801513c6013435f88170dfe16542b989e0825704947a589ea824b14bc086c01513c5042e74389e48213150c084810b21f22792085c8490216004c3478571097a090c90589c30c7e0a9a085c9db0c7a482c15341098a4e448c4ed86050c2218f44f289d7074a10b2078c10b0c7a03c44ec81090736275a085c6090409042631e842d040903c6743890b13ca0e5c14e404181e2010405340f181e2276c31e860d13be408435689af101e409c4eb40f1814e042440a86f101e1042630690211f0a277c12a820b008301040dd40f193b6183427a803681d309444e140d380be3e1440a86f10102032632980368103009c4e1863f0c1a19e2036c24b006d017e286851d04aa03044ef40418b7e0002017c007006d005630e80148053158c29b85aa804b059c52640158002190c01486990b86009400a826b01d20be42f980e4802b00542a2849f0c8600a434c85c1005e100c1ee8025050e302c01480150a7e152435c402999ee190c014849f002a1514651817b002a127c321854507c200a42e08011005e100c19d86aa80531a7c00a86431b49005601480150036017c2d58563004a127c020918921e6064a020c02900be00940278192805f48d42e14029802a017c2d58567093e158c32191a5004a1e440c980111cc9)))) (q (q (ReplayFast.packedGroup 6 0x47404980fb01ed040607383270c2a051207bce1d084e3ef2073c61b002a190c07380db24321b0c34b86990dfa414a073c6430c363a1c14381d30511038e29c91a6819f008c10b40cd8a9601742a84097812e2fa4008835b16dd025e04b837b0a1a00445b786b101c6152462480cd189e0494589838f0c7e32840f586e4819b0334302809701c61b0c34c837b00be30ac067801116de14346ba829b07e208e424a918d1549038e0318a2e819b038c55280cf00222dbc04b837b0a1a422430f8699019a3044324874d1bb6170c61583f104721252066c0970c3e038c552801116de039c589838f019a31241ae8a2f223a06e461540e380222dbc0738b13071e033462480970d620dec28689652112187c34b87e51822190407b80e3189d03de0e8868081cf049404b40cd812e0044066837a819f00445b783331769025e04b835f006903362a4801f145d024e0738262810f004400f8a0120a2021c5f0861f20c2261c5ec81e90a2e02bc5ef4087825e004404981e9019e2f642ba84eb010e03345ee40cf8c36024c83091a6819b2f7c0668ae70f7e0c52049c09317c6004400f83b91401024e0088fd0810f004430a9050810b190c2e1801504ee086a03fc52f03d101960328189001501e610683790a8a1224129407382be005430e815b0aa1017e2a3837a80b3150c1bd405587120212025c35d143d01061ae8a14805306840054025802a3e9a005c029148a0094527800b143629343f38a3c804b008c06789c113aa002c50d8a4d010e00fc35880250b5e00d40cc860e804b002c50d8a4d010e00fc4ea838f0d6218e42bb86cd025a283c012840b0c59002e0208a4d010e00fc358804b00be0e0c18580350b5e196400589d506fe0712025ca4f149a021c01f86b10096009c4ea805f06660ebc681404b949a18dc0208087007e1ac44e0804b072206dc2d081030fee1c0c1ea816304720eec01a4041949a033c4ea863b010e00fc02089c10722041c0148a290d62208c3d985ed19c228f2020c041004a15b402a8a4f010e00fc02c805f066629344ea804108621ac468183970201015602c8a4d00520dfc02f89d50c76021c01f804114521ac4084897b0dce1bdc02a856d147a155c03981eb0bda0f92039c087007e00a4526805913aa18ec02f837f148a25ec02086b1147a155c08486ff0bda166202ac0250083010402a8a4f081e010402cca290052291452680271b6e28f202aca4d0c6e01541458041025a283c043803f00b21fb436686e3072a2704149807f163a372202cca4d00e600ec01a4055825a283c1708041949a0dfc52689d50c76021c01f838f005228a435880410c661a442d780350f7217b48cd4041847229344ea863b010e00fc0968a0f0d62017c1998d03180605ba014c02900f2033c02c8025143627045268639010e00fc22d8683072900a600a8a4f00f2286c02a8a4d025a283c51e8025005228a402080930f7200d2049c4b50412159c41b855b0fd21fb42b787b30dee0f6c28681d6808328f40148a2900f2009400a8a4f025a283c10485671436293404383f1207a04e48d891850f4d00a603c8025002a293c0968a0f0412159c50d8a4d010e024c1f890f702721e9c3e1865d005220dc0ca8035039e01042d8811b056e05cc0c04093802a293c03c81bb021900a603c8025147a286c5268fdb0abe12dc2b78029146501e60968a0f00aa01e410487e50c921a7c08f85c680f306ac04989d51382293431d8087007e1ac400a80791545024e07b8565010e024c09b89c1147a067445d90b519a9024e32680f71382015414f90b5147a067466a823f0126036207bc0870206012c0834055949a005452786370b2209444ea805f00aa181430980f70069076600085bf084504b6043812c82df275402f837f070a0ae2086ca33149a286c51e816f0219068e5ad8a7901062b420a8c6370af5050e008813d80c604b61ad803e80c7004400f4043807e007e1ae83650086007c30a8063077e2a0435a8037027a2dbc562812d166504f60ec8063003e15d40a1813d106a40cc36e413d86ba0d94021801f0c4204f430a86ed20922de20a1c1d90aea050c1ae83650086007c01b8621027a42bc418871b081213ca031c35d06ca010c00f8621027a2a0435a861503b20d845a48b43028615d40ed401f86ba0d8400f83650086018c74b8b4280c7076428d835d06c2007c5a680af006d007e0ec859106ba0d94021815106f63a1c286861f068e422435a823d0346077400f81d90b220d74031401f96de2d4432a8609085a25d400f41dd83b20d741b280431d0e2e2c84486b516e615d40a1837b0a1a076e20485951a8613ca0ecc15100aa0d741b2861f0085074674c8cac8183158c29b80c1037643dc0bd88ba839b416c22781e50731072e13a8b3c812715a404940d98452036486741c98a0602420e2c63b074107067d38027164d06a637c83ce816302c48b741838352050409b922b0972060a0d4c1a9026d03e607c84c0836711b425341858c7e0a82093c5112105025e0088b6e802715a4009804b07f61924093809681eb06142b186bb035e0e6400085bf000e03d42ff41af8756003a084c385021106a625c82b4834f0e940c6c51703e901ee28b82c880c7016c28d867300f6110a02fc1ab031a1acc4fc89fb0cb216bc0d5818d00be018c35986b513f2) (q (ReplayFast.packedGroup 6 0x242040c00f05be0c8c31f91c880f7003c04c40778ca610e47ed86910c5901b635c8218809b01341bd400586361bbc00286cf06360b4404780d900d90016367806d04ee01dc1e4816502c20012036c31b0559019e7f485d50ea9018629d87f080bf0e945e6404d8a92187c000404b8096017c302804d20aa025a026c05f009a18245f6405f80be00445a183831731017e0268bed00222d0c35884fb17d50136004804b8022097a024c1410269004e1fa8012807f051c27f822a801f004435d803f002a003c286852f0092057c0cf80438c86005430e8110801f00fc0268011002a0d7c007805b0d7e205c37f906f0b3500fe02680110d7600fc025804306be07248604043807e0044286852f0a52057c0f4802d035e010a025c04b00be14340af804880bf1aec02f80eb090207ec04883910f25012e00786bb005a081c1af820900da024201fc04b014e091c12882570472003c0268011003e1aec315806100ce01ec19c81d9007e06ac07a810306661434108834080f70044025804d00f614bc1af805a80f7003c0538251037a019e00f820706be08bc01f404b814e0944580804d0022012c02490c100bf1ce41af80e88097003c0088789003e0202021c6bb0a521ab41af8091158629ac27c863f0f32000a020c0110991000e02080ab00be0104055804300122fdc001806717e2152440f90f90ade2fcc02582a70c7e2baa033c04320c20104055804300122fdc5f2806700f62fca033c04101562f940218067010e00245fb801100762d1457584670215019e0218009000643c4033830e80bf018c5024041816a023402f80410086000c844861f0d6a469c1018cfb0dde0e5c17f80af019630cc05e8c44819718f432a82fa815f000c021808d00be187c8d38cfb072e422435a8e8706f6143462b81f5012d0236003801f00860dec001808d0a72017c021837b0a1a02ba05ec05f0082059c5e28c5a80bf001c00f8043000608245e2874506f6150c099853d0082001c4e7803f1476287c515838f02a9010602180070006017c09980bd0081017e02f80bd80860d5c001405f816a010c0038b53174e305460b86b10706422409286b500be10d460740b58012010a020c04116a502be0218009146a28ac51d80af147102ae008835b008600245be80ab16d604f405a8b790c3e261c03d812a816b02d487c8042816b04f41ad80ab16d6010c2a48547025604545af40ab8086418409e404b804e258c8d5817a8087012c0218011003e000c1af803f231a080c5be8037009a092a025c0110156012c60c80b50c7a02f205acc67015602d405ec0b918d102d6055803b006a2dfc5de83830642054440e882f0cba01d48fe8bf88133018c005404b8006012c0118c688097319c3298003004e012c58d4055854200d2001c09900aa000c00883d306090266008800300c600fc1ad8a0480ab02640048003002201545f8835b00b5015604c8003002201545a2839d00c600fc0c6906116d5015602a80032339015604c80030022015400f80b50d620d6c5fb8a0502a220bc3d2906117c902d60088099003e000c02a8b4516fa00fc05a8151105e467a05ac6af16be187c0ad84a68133000c021c0110609000e0018043013202ae58d801116fe0c845de833110b2319a054c45300f206640dd409980e200ec12882e101960a4a02fc63f0c7a2bea021c0430c1a0044001832100aa0d7c27d80368087000c0218c690006022c58d898f0c9e319c025c3bd1779010e1af8011000601545be8b7f01160054563805b00862d7c02682ed02f9010e008804b16d6005402d808b158e01540218b530a5e0352021c7070085012e008801500b6190c28c85750ea2205c41a86bf230e1b62001c04b06f6000c2a48063001228ea025c04b06f6000c2a485430a7a470402f404b86f6000c2a485430a7a017c025800300aa0554259837b0a1a15242a1853d00be0104016806313760f044e7405f80220154537803f16be2dac0a981550c7e2d4c0168ac68007004400190610132017c5b5800916fa3a1c03d8b7880bf0264001906100be02a40048e87188a0b3463040a98006026402f86b120c2015474381250152025c0c28b108153119c03d810b162d017e830805f184e00247438c3300f630c204cc00300be4184008812b155207a4620810f024e3a1c62b8409001202f462d40039d2e000c00891c116d5000e04c85890aea0dec28680631d0e28dc15e800314750266008801f14690156008805507220e345a281c7024a04845bf4055838e29bc02a8099024a2aba04cc35f14dd024e5e78653179901fe1c0839b21e901d601d82e106c600d2024c52900fd011624580aa8013000c00a9095247d000e30d80150d92000c2a080e28007039c19383ad0c86185430d80ff01ee42dc073831704d20c9c03a801500060114361869920a60fc404c40038152190c30a861b01fe03dc85b80e7062e09a43648329064e01d400a854d245a433c0018093029a002405a804901f502d67118f2302b23d9a054c61b01ce0c9c19486430d9242dc18b861504d21b0c34c905307e203fc07b8075002a040402280998006024c0548099190a02d2049cfb11f5a024c07d41018c360054901854d0e9a12a207bc0f701ce0c9c1d640f78c86005430d90b701ce0c9c20286c30d320aac13b83170c2a09a403a81010006) (ReplayFast.packedGroup 6 0x3cc21686b10091021e227800100c600a429d8087094d01461458050810f08340ef824f032101f6227905b00f500c6227807a8003113c048808707f610041a2877b20b604d404d80010c96035c002803b05161ac409980508003113c048808707f60d143bd905b026a026c1fc81750972041400080b3211a48cc15f8035001601bc2d7807d0d62408c05087948003026c043840101220d143bd817702f203bc18c83f90062000411b81f705d20cb409d830e8003113c1fd8105010610043bd905b026a05e407783f9006213540ba8265006a002c03785af00fa1ac41878001017e3464061409b810e05e407784010632411a048c08702f210041fc80ef0ef605dc01882310d46020c36a85bd0509021e041844f00c201ea041c4b90da615ac26b84d30106021c0b5809d0d3216d42d8817907fe136c0c14087810603bc26b86d3009e021c2e081790631021e30e80868107134c0f38083010f15a42b184a68107135c829407d801600dc06a831300ed014601a80510015019602f810f011d0106053863d0131003e02081b1002218f4320814105be02e400740538d5e148c2b9875280a301bc1884049873a0362023c57307e64172022c04902b1007604f81650135006e21c800a8033013403d400d889205ea000c0012236014a000c0530c0a0034032807d0032006c1fe804700a20a3471480010ac6007430287230a8a16e434d8193008a17e203ec05307f2019400e8605010e038406d8083048e01f2043c00d07f6014c1fc8065003a18142558487091617f413280838e660002032c30f001b014c2d886050106014c06883fb0d6e007400a83f923161f643a784a90e6a0ecc06d82c7001a03e40324083802a0fec3ec83b3247e014c01d812b0006020c4c7848b0dd1020e339801100fe02840938d8880a7014c064803501220fc4304801101520fec02d802301d602e435880e919a602ba029c0c90122014c1fd830f0172008c32187d90022007430283f1026e021c06e8083019e02aa06ec6430c0a1f6407a80cf864e037490c40878fb2004435880d920ee263a041c6410046334c041898f064e193c0438ee70f29014e00883b501920fec26480c900220fec048830f00460ed402984290172033c090803500161bd400140cf8d6200bc0b181f31971032e28b84428193002404884a70ad206cc3028156812318141308605006a182400a83fb01da000400a8609002202443588401003a18141f8833923761d9405a838b19a6039a05dc5a10e1205147e74075824a01d2043c7d9061901ce004807280ff033c0b04077870a06b2024c0090045001606a80710006001405c80910176016c024815100ed01262b180fb0c9604743a286d5005e42d4005815f019204ec68a8049083101de03880fb01b20e6c089800a800b000c06a81731e3e0014045801501b201fc02d40058006192c04880bb00b601dc09a8151000a44c203bc0cb1e3e01c407d800301aa05cc64c85830d9a1bdc04881730016021c089807706ea3f820b9c00b02e607220a0c02f02fa02440a0863d004e03ea0bec023005d05ce31d80b9006d02ee00585730c6e1f9c05d80fb1e3e032c25a8027005e091406a40bb8fce03ec10a86050176450a009c013025505be1db811c82db0d6c08340cf82a2022c09c40c98872000a029c01501be033a005c00b01920d6c029400f801e4722049c00f0125059e007816c80eb003c03a4025801e00920b1c00f03450196007806482c3003c0d2415f801e072a0acc00f03810556007828082a7003c1134035801e00d20a8c00f04f1051600792228283003c1914139801e09c209bc00f050504d60078272807b003c01e4105801e0412062c00f018901be007806e8267003c7d3412f801e437a096c00f164d04ae0079114824f003c86b4121801e3d5208fc00f1285047600788ee8237003c4b64115801e24da088c00f18a904360078bb68217003c6264109801e2dd2083c00f174904060078bfc81ff003c60440fb801e2d6a07bc00f182503d60078bd681db003c61240eb801e306a074c00f1561039e0078aba81c7003c53140d9801e2d3a06ac00f1679032e0078b688193003c60340bd801e2c3a05ac00f165502be0078b1e8157003c57a40a9801e31c2053c00f1759028e0078ae28133003c5e7408f801e2ec2044c00f1225020e0078a9680bf003c5444055801e2c5201bc00f15a100be0078a78805b003c61f400b8016022c0078bcd000e00dc3588003001600bc55c805518de1e64016801280ab003c0178bcd0b220262017c00f000e00dc3588bcd005e002c3a281c118de3ce488c875318a6148c0e68c3c8027003c0458fa68017004c0198013001e017c00880370d622ca45e6838500c6002c8c68b271e724342009c00f002200dc0098297187a2ae45e6833316520e1402f8055018e263c11c864f0521004e007807b002200dc3588013002a31bc041870700e5020e0078ab916522f341c28c23222a020c17385a118a6334c38083f102ba06fc0014013801e01ec55c8011006e1ac45e68b290026308c054809880271c1c0098545011d015600783310d622ca463c8b271046042c19586e3068208e40448c230c92261402a402f801e028c1c1802e8133003c637800304462ae2047c00f18de069c629408d8d62208c3d9832b132a03b47bd40878192))) (q (ReplayFast.packedGroup 6 0x1200dc6b300090006000804a802b000419640078d860012000c0050dca037c1bd85a9000212b424284a703fa008400a864919b90006002800106f603f40c38006802b0014844861f002900360268004800f0014743862105ed0006002861f00020f3c8ba83cb00030014000837b0a8e0164872800506f6151c000805904263a1c0d480e4800300142b5800100b2001c3db86890149001e002800b00b200e42534001800a006c2b5837b000e151c02c80010d42000c26f858902ca1cf4006401b800a15ac1bd80070a8e0164000801b0daa000c2c481651b6a003617e801f0019006e002837b0a8e16f402c905502ca36d417b81b280333a1c002400d8af2003200ac6991bb5004e3088004801f0dec002400d8ae628b2004c0090009002e30f80058026003c3b0800d0032004c014801300320054006800501fe0004025800b003a03d2002c019004a004c00780050d6200340a88015000215ec417801b0132043401380028037003400781510032009400286b10af620bc00a864b073609444c280488033003400980010032046408a8011023a046c08f80890d62002c00186390061006600780b9094e003c00980010492097434782510199003e008800d0032003c07a801b01fe02ac31f801301b21ac40978023005305c41cc402787be002a011c00d0089006e0068019001e006c07a400f801a006406c86b10156004c000804b025e19040118015001d008e0058019001a03fc00980010096007688080028033000c0098019025600040398019001a020200dc02300250066006812f0026000400c810d01aa15e435880a121a1006600680130002097c1cd860100621ac401780190a2e10ca00cc00d00260e64258819e801f4464080400d8026006400d801300020074001802d001a0424085811102ce1ac41c1814b005218fc0138054801b00b400980010006049c00e801b00661ac41c1800d034e02a41d2847d0c0220bc074800f0af500ce02d85170335003600d8139005a000c00e86b1001a02a4057863f074a4042006c3310d6212dc0098001024e145c00680130002054c062402d8026000400e80d3021a024c06540298026000401e8041005218f40d381108053004c00081a701ed007600e80130616010a00ec02d00520c9c00e8643131e187491c402d8026008c014c07b003600a4009856900de199c00083fb0232056c02e864922e609ec128825708ee0c2409183ff00da015a014c4a7003b004c00cc001003200a400e8078805333dc00c4023800201ca00ec01302e2006200dc0131a7e01ea009c01b0022004c01b401b807e004c0038004802700fc00d802d0146008c19e801d026a1ac4009802880370e3c00d802d003a0194358801310460cac1ea401b805a007402f838f0d62004c2bb86830066029c00d800280671ac41c782390c92261401a402d803a00b401986b1009e002a019c6b10026008c0058653154500a62bb86cd0051007601f801d0e8a00cc069808f004e029c2918047000500ce00e802d80263a6c366803f004600a603a800a803b00fc01986b1005a002c00e885d01790076016800b0d62007442e80ae803b1ac419e8139006a184c2d8801300c600a42c186e7007e148c04681030076095c00e85c107e236ac001401d84061b4c324801d03a900ee10189850f721b4c32483cf03aa04fc63640358046004c1508034805b004c19e8139011e034c0298002804700fc016898f0c9e014401d808b004604dc03082391e3e004c0058067006a16bc198822d0682055403b806480cf00b401f898f0cca18ac24d80428047008c0164061807600fc016808b006f002c06a80371e3e2172028c03f018e00b2027c0e310ba017a016c02d002201fa01dc007007d00b6005802d0d5e00fc009804f05c200ec028404f805a1abc00985a10e1202d40358098809301bc36d403f814200fc024833d02a21ac4009804f01fe1e54329800a809f00fc02780490186000c0b4800a809f05b4024c04900220352024c011000a03640a88f1f002602ea01fc01300223c7c00a8049000a016c097803f01a901261ad80150026004478f8151008b041c080803f8296000a018c3810785004e02480310256004c05c80f08027004c018c0310172013a018c003007e00c4051403f809e011401f8015006202f4057821f05e6038a027c0710259012631b800a801f19cc013803d0e8a003a01fc01102e5006e00d81c2807b02a431e80ea806318ec005400d801618ec0334001800234bc64884a70c3a0004227800d02ba01ea006c44f001a14ec03d400d8802190c1e680011a5e113c03d800d0b7600c435b80d10b1600046978643079a2eac00686d1097214142808179007d00c60008c911a5e190c1e68401089e01ec00685bb010a063c0008d2f0c860f342008bab089e324403d800d028e00c43ec81310ce214b2018c643079a02dc39a400da3160a6c3ff85b504823e24812858a8003113c03d80830002013c383811700c20fe400682470e6a409405684aa801b020c03083f9089e045c094870700021cd4021816e8003000400680310a76079c823400d801a0174018400d889e0004043800d073214ec78384a10926129c03484aa801b021c2278399089e129c00080870a6e003403e80c1007a04a401a81330091003625c82db001a065a024c2df012a) (q (ReplayFast.packedGroup 3 0x2c42538649050e003400a40018002004c000801b000d0006007800100220084001814e8023053400040058002003c0bf8ff9002e0012006c2510032002c92d4003805602c413440018032007c008826d0002138c004800d03fa48fc00185790369007e00882510016002400680b1003d004600580110b861a640034011801a00243b14001801600440118000803f005407240118032003c0088097003e050a011c01d000d004600780110046007c09e402380120044011800b0012003432a8609016207f40c5839d1f7d00560708014804700041ad8b72800b053c0a49061000900862a48004803f1504002401d8d6a) (ReplayFast.packedGroup 0 0x24000801d0016001a000c00b0002003c0088021000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36775 : (runProg 6 (evenMask 217) (s36775,get4 s36775 0) p36775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 46] [57] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h63 h64 h79 h84 h93 h94 h100 h104 h109 h114 h117 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36775 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z795,Z4828,Z795,Z795⟩,⟨(R u114 Z1758 114),Z5644,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2664,Z6790,Z2664,Z2664⟩⟩,⟨⟨Z265,Z4072,Z265,Z265⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z4971 u93 93) u109 109),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u7 Z1996 7),Z5898,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u104 Z2910 104),Z6973,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z436,(R (R Z4392 u93 93) u109 109),Z436,Z436⟩,⟨Z1197,(R Z5264 u117 117),Z1197,Z1197⟩,⟨Z2236,Z6236,Z2236,Z2236⟩,⟨Z3373,Z7218,Z3373,Z3373⟩⟩,⟨⟨Z583,(R Z4642 u109 109),Z583,Z583⟩,⟨(R u62 Z1504 62),Z5398,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u63 Z2420 63),Z6576,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3593,Z7599,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z4861,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1822 36),(R Z5747 u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u84 Z2710 84),Z6863,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u7 Z302 7),Z4192,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5019,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 Z2071 104),Z5988,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2959 121),Z7046,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z478,Z4442,Z478,Z478⟩,⟨Z1223,(R Z5303 u117 117),Z1223,Z1223⟩,⟨Z2252,Z6304,Z2252,Z2252⟩,⟨Z3443,Z7274,Z3443,Z3443⟩⟩,⟨⟨Z620,Z4704,Z620,Z620⟩,⟨(R u27 Z1564 27),(R (R Z5517 u93 93) u117 117),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2487,Z6640,Z2487,Z2487⟩,⟨Z3665,Z7659,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3982,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z888 u20 20) u50 50),(R Z4885 u117 117),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1894,(R Z5789 u109 109),Z1894,Z1894⟩,⟨(R u62 Z2792 62),Z6893,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z334,Z4244,Z334,Z334⟩,⟨Z1108,Z5197,Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z6056,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3105,Z7076,Z3105,Z3105⟩⟩,⟨⟨(R u27 Z499 27),Z4544,(R u27 Z499 27),(R u27 Z499 27)⟩,⟨Z1313,Z5342,Z1313,Z1313⟩,⟨Z2278,Z6396,Z2278,Z2278⟩,⟨Z3493,Z7339,Z3493,Z3493⟩⟩,⟨⟨(R Z678 u46 46),Z4749,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1623 28),(R (R Z5568 u93 93) u117 117),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6718,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3722,Z7827,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4022,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,Z4934,Z917,Z917⟩,⟨(R u104 Z1951 104),(R Z5829 u109 109),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2848,Z6919,Z2848,Z2848⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4295,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1145 7),(R Z5232 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2188 u122 122),Z6136,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3318,Z7170,Z3318,Z3318⟩⟩,⟨⟨Z555,Z4602,Z555,Z555⟩,⟨(R u28 (R u27 Z1400 27) 28),Z5375,(R u28 (R u27 Z1400 27) 28),(R u28 (R u27 Z1400 27) 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6468,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3547,Z7428,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),(R Z4791 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5614,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2642,Z6751,Z2642,Z2642⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z800,Z4833,Z800,Z800⟩,⟨(R u36 Z1773 36),Z5650,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2672 36),Z6811,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z270,Z4086,Z270,Z270⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z4977 u93 93),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5918,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u104 Z2920 104),Z6990,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z453,(R (R Z4405 u93 93) u117 117),Z453,Z453⟩,⟨(R Z1205 u20 20),Z5270,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2240,Z6248,Z2240,Z2240⟩,⟨Z3382,Z7225,Z3382,Z3382⟩⟩,⟨⟨(R Z593 u92 92),(R Z4660 u117 117),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u62 Z1513 62),(R Z5408 u117 117),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6589,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3602,Z7604,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z4866,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1833 36),Z5754,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2735,Z6878,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z316 7),Z4204,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1078,(R Z5029 u109 109),Z1078,Z1078⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6008,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u121 Z2963 121),Z7051,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z482,Z4452,Z482,Z482⟩,⟨(R u84 Z1227 84),(R Z5308 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u36 Z2256 36),Z6328,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3451,Z7288,Z3451,Z3451⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4722,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u63 Z1569 63),(R Z5535 u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u104 Z2498 104),Z6660,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3672,Z7683,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3988,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u114 Z897 114),Z4896,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1919 u109 109),Z5797,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6898,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4262,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1123 u94 94),Z5201,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2160,Z6076,Z2160,Z2160⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7112,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4562,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5347,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2287,Z6416,Z2287,Z2287⟩,⟨Z3503,Z7364,Z3503,Z3503⟩⟩,⟨⟨Z689,Z4773,Z689,Z689⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5579 u93 93),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R u114 Z2612 114) u122 122),Z6732,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3738⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4036 u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z969 u91 91),Z4941,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1960,(R Z5835 u109 109),Z1960,Z1960⟩,⟨(R (R Z2873 u117 117) u127 127),Z6928,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4302,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),Z5238,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2204,Z6176,Z2204,Z2204⟩,⟨Z3322,Z7175,Z3322,Z3322⟩⟩,⟨⟨(R u28 Z560 28),Z4610,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1410 28),Z5380,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2391 126),Z6484,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3564,Z7472,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z725 7),Z4796,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z5620,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2647,Z6760,Z2647,Z2647⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z805 u79 79),Z4849,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1808,Z5720,Z1808,Z1808⟩,⟨(R u114 Z2694 114),Z6820,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z291,Z4096,Z291,Z291⟩,⟨Z1038,Z4984,Z1038,Z1038⟩,⟨(R u71 Z2019 71),Z5956,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z7032,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z461,(R Z4414 u93 93),Z461,Z461⟩,⟨Z1210,(R Z5277 u109 109),Z1210,Z1210⟩,⟨(R u36 Z2244 36),Z6264,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3388,Z7246,Z3388,Z3388⟩⟩,⟨⟨(R Z597 u92 92),Z4668,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u62 Z1519 62),(R Z5413 u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2454,Z6600,Z2454,Z2454⟩,⟨Z3642,Z7628,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R Z4872 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5763 u109 109),Z1871,Z1871⟩,⟨(R Z2743 u61 61),Z6884,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4218,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,Z5040,Z1082,Z1082⟩,⟨Z2083,Z6028,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7059,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z486,Z4458,Z486,Z486⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5330 u93 93),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u36 Z2260 36),Z6348,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3458,Z7298,Z3458,Z3458⟩⟩,⟨⟨Z652,(R Z4737 u93 93),Z652,Z652⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),(R Z5549 u93 93),(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6692,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3708,Z7781,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3999,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u114 (R u84 Z903 84) 114),Z4921,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5809,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2826,Z6902,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z362 71),Z4276,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1128 u94 94),Z5206,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2171,Z6100,Z2171,Z2171⟩,⟨(R u126 Z3198 126),Z7152,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z546,Z4578,Z546,Z546⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5364,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R Z2293 u100 100),Z6436,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3519,Z7373,Z3519,Z3519⟩⟩,⟨⟨(R Z702 u94 94),Z4779,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1659,Z5598,Z1659,Z1659⟩,⟨Z2620,Z6739,Z2620,Z2620⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4042,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1002 84),Z4945,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z1966 104),Z5850,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6939,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4369 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R Z5243 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2213 u59 59),Z6192,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨Z3335,Z7185,Z3335,Z3335⟩⟩,⟨⟨(R u28 Z565 28),(R Z4624 u109 109),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1455,(R Z5386 u117 117),Z1455,Z1455⟩,⟨Z2402,Z6504,Z2402,Z2402⟩,⟨Z3570,Z7513,Z3570,Z3570⟩⟩,⟨⟨Z771,(R Z4816 u93 93),Z771,Z771⟩,⟨Z1712,(R Z5625 u109 109),Z1712,Z1712⟩,⟨Z2655,Z6770,Z2655,Z2655⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z809 u79 79),(R Z4855 u117 117),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R Z1816 u100 100),(R Z5730 u109 109),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u84 Z2701 84),Z6849,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z295,(R Z4108 u117 117),Z295,Z295⟩,⟨Z1047,Z5010,Z1047,Z1047⟩,⟨(R u104 Z2058 104),Z5968,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2955 121),Z7041,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z472,Z4432,Z472,Z472⟩,⟨Z1217,(R (R Z5288 u109 109) u117 117),Z1217,Z1217⟩,⟨Z2248,Z6284,Z2248,Z2248⟩,⟨Z3422,Z7262,Z3422,Z3422⟩⟩,⟨⟨Z603,Z4699,Z603,Z603⟩,⟨(R u27 Z1554 27),(R Z5512 u93 93),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6620,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3651,Z7641,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,(R (R Z4879 u109 109) u117 117),Z864,Z864⟩,⟨Z1879,Z5780,Z1879,Z1879⟩,⟨(R u62 Z2780 62),Z6888,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4228,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1098,(R Z5052 u117 117),Z1098,Z1098⟩,⟨(R u121 Z2112 121),Z6041,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3069 u91 91) u127 127),Z7065,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z490,(R Z4524 u109 109),Z490,Z490⟩,⟨(R u121 Z1271 121),(R (R Z5336 u93 93) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2271,Z6368,Z2271,Z2271⟩,⟨Z3472,Z7328,Z3472,Z3472⟩⟩,⟨⟨Z663,Z4742,Z663,Z663⟩,⟨Z1608,(R (R Z5561 u93 93) u109 109),Z1608,Z1608⟩,⟨(R u121 Z2548 121),Z6708,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3715,Z7791,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4012,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,(R Z4929 u109 109),Z907,Z907⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5819 u109 109) u117 117),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u63 Z2836 63),Z6910,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4284 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R (R Z5227 u93 93) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2183 u122 122),Z6120,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7159,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z551,(R Z4590 u109 109),Z551,Z551⟩,⟨(R (R u27 Z1367 27) u59 59),Z5370,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2313,Z6452,Z2313,Z2313⟩,⟨Z3531,Z7392,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z710 7),Z4786,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1677 1),Z5608,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2632,Z6745,Z2632,Z2632⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4060,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1009 84),Z4950,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1990 7),(R Z5869 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2899 u40 40) u64 64),Z6950,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4382 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),Z5259,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2222,Z6212,Z2222,Z2222⟩,⟨Z3353,Z7195,Z3353,Z3353⟩⟩,⟨⟨Z576,(R (R Z4633 u109 109) u117 117),Z576,Z576⟩,⟨(R Z1469 u61 61),(R Z5392 u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 Z2413 63),Z6524,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3585,Z7563,Z3585,Z3585⟩⟩,⟨⟨Z780,(R Z4821 u93 93),Z780,Z780⟩,⟨(R u114 Z1746 114),(R Z5630 u109 109),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2660,Z6784,Z2660,Z2660⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z796,Z4829,Z796,Z796⟩,⟨(R Z1760 u100 100),Z5645,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2665,Z6791,Z2665,Z2665⟩⟩,⟨⟨Z267,Z4080,Z267,Z267⟩,⟨(R u84 Z1019 84),(R Z4974 u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1997 7),Z5902,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2911,Z6976,Z2911,Z2911⟩⟩,⟨⟨Z440,(R Z4396 u93 93),Z440,Z440⟩,⟨Z1198,Z5265,Z1198,Z1198⟩,⟨Z2237,Z6240,Z2237,Z2237⟩,⟨Z3375,Z7220,Z3375,Z3375⟩⟩,⟨⟨Z585,(R Z4644 u109 109),Z585,Z585⟩,⟨(R u62 Z1507 62),(R Z5399 u117 117),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2423,Z6580,Z2423,Z2423⟩,⟨Z3594,Z7601,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z828 1),Z4863,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1826 36),(R Z5748 u117 117),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2722,Z6866,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z304 7),(R Z4197 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5021 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u104 Z2072 104),Z5996,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2960 121),Z7047,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z479,Z4444,Z479,Z479⟩,⟨Z1224,Z5304,Z1224,Z1224⟩,⟨(R u36 Z2253 36),Z6308,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3445,Z7275,Z3445,Z3445⟩⟩,⟨⟨Z621,(R Z4709 u117 117),Z621,Z621⟩,⟨(R u27 Z1565 27),(R Z5518 u93 93),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u104 Z2489 104),Z6644,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3666,Z7674,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3984,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),Z4886,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1895,(R Z5791 u109 109),Z1895,Z1895⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6894,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4246,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,Z5198,Z1114,Z1114⟩,⟨Z2136,Z6060,Z2136,Z2136⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7078,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u27 Z503 27),Z4548,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1322,Z5343,Z1322,Z1322⟩,⟨Z2280,Z6400,Z2280,Z2280⟩,⟨Z3498,Z7340,Z3498,Z3498⟩⟩,⟨⟨Z679,Z4768,Z679,Z679⟩,⟨(R Z1630 u64 64),(R Z5570 u93 93),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6722,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3733,Z7830,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4024,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),Z4935,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1953 104),(R Z5830 u109 109),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2857,Z6920,Z2857,Z2857⟩⟩,⟨⟨Z387,Z4296,Z387,Z387⟩,⟨(R u7 Z1146 7),(R Z5233 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z6148,Z2189,Z2189⟩,⟨Z3319,Z7172,Z3319,Z3319⟩⟩,⟨⟨(R u28 Z556 28),Z4603,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 (R u27 Z1401 27) 28),Z5377,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R u126 Z2386 126),Z6472,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3548,Z7460,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z720 7),Z4792,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z5615,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2643,Z6755,Z2643,Z2643⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z802,(R Z4834 u117 117),Z802,Z802⟩,⟨Z1791,(R Z5713 u117 117),Z1791,Z1791⟩,⟨(R u36 Z2674 36),Z6812,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z271,Z4088,Z271,Z271⟩,⟨Z1023,Z4980,Z1023,Z1023⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5926,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u104 Z2923 104),Z7020,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z456,(R (R Z4406 u93 93) u117 117),Z456,Z456⟩,⟨Z1206,(R Z5273 u117 117),Z1206,Z1206⟩,⟨Z2241,Z6252,Z2241,Z2241⟩,⟨Z3384,Z7226,Z3384,Z3384⟩⟩,⟨⟨Z594,Z4662,Z594,Z594⟩,⟨(R u62 Z1515 62),Z5409,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6592,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3613,Z7615,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z4868 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1834 36),Z5756,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2738,Z6879,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z317 7),Z4212,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,(R Z5031 u109 109),Z1079,Z1079⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6016,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7053,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z483,(R Z4453 u117 117),Z483,Z483⟩,⟨Z1228,Z5310,Z1228,Z1228⟩,⟨(R u36 Z2257 36),Z6336,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3452,Z7289,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4724,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u93 93),(R (R Z5538 u93 93) u117 117),(R (R (R Z1600 u79 79) u91 91) u93 93),(R (R (R Z1600 u79 79) u91 91) u93 93)⟩,⟨(R Z2503 u128 128),Z6664,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3675,Z7727,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3994 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u114 Z899 114),(R Z4898 u117 117),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1920 u117 117),(R Z5798 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6899,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4264,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),Z5203,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2161 u46 46),Z6080,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 Z3192 62),Z7138,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z541 u79 79),Z4570,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5348 u117 117),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R Z2289 u100 100),Z6420,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3505,Z7366,Z3505,Z3505⟩⟩,⟨⟨Z691,Z4774,Z691,Z691⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5581 u93 93) u117 117),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2613,Z6733,Z2613,Z2613⟩,Z3739⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4038,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z997 84),Z4942,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z1961 104),Z5845,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z2874 u117 117),Z6933,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4304,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1161 71),(R Z5239 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,Z6180,Z2207,Z2207⟩,⟨Z3324,Z7177,Z3324,Z3324⟩⟩,⟨⟨(R u28 Z562 28),Z4614,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1413 28),(R Z5382 u109 109),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u126 Z2393 126),Z6488,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3566,Z7484,Z3566,Z3566⟩⟩,⟨⟨Z758,Z4797,Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z5621 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,Z6761,Z2649,Z2649⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z806 u79 79),Z4850,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R Z1813 u100 100),Z5723,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6822,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨Z292,Z4102,Z292,Z292⟩,⟨Z1041,(R Z4987 u117 117),Z1041,Z1041⟩,⟨(R u71 Z2021 71),Z5957,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),Z7037,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z462,(R Z4416 u93 93),Z462,Z462⟩,⟨Z1212,Z5280,Z1212,Z1212⟩,⟨Z2245,Z6268,Z2245,Z2245⟩,⟨Z3390,Z7258,Z3390,Z3390⟩⟩,⟨⟨(R Z598 u92 92),(R Z4693 u117 117),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u62 Z1520 62),Z5415,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2461,Z6604,Z2461,Z2461⟩,⟨Z3644,Z7630,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨(R u65 Z854 65),Z4874,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,(R Z5765 u109 109),Z1873,Z1873⟩,⟨(R Z2744 u61 61),Z6885,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4220,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1086,(R Z5047 u117 117),Z1086,Z1086⟩,⟨(R u57 Z2086 57),Z6032,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),Z7061,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z487,Z4460,Z487,Z487⟩,⟨(R u57 Z1242 57),(R Z5331 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2261,Z6352,Z2261,Z2261⟩,⟨Z3469,Z7301,Z3469,Z3469⟩⟩,⟨⟨Z653,Z4738,Z653,Z653⟩,⟨(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R Z5552 u93 93),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6696,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3710,Z7783,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4000,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z904 84),(R Z4923 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1924,(R Z5812 u117 117),Z1924,Z1924⟩,⟨(R u63 Z2827 63),Z6903,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4278,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,(R Z5222 u93 93),Z1129,Z1129⟩,⟨Z2175,Z6104,Z2175,Z2175⟩,⟨(R u126 Z3207 126),Z7154,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z547,Z4580,Z547,Z547⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5365 u109 109),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R Z2294 u100 100),Z6440,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3521,Z7379,Z3521,Z3521⟩⟩,⟨⟨(R Z703 u94 94),(R Z4780 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1663 1),(R Z5604 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6741,Z2623,Z2623⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4044,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1003 84),Z4947,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1968,(R Z5863 u117 117),Z1968,Z1968⟩,⟨Z2878,Z6940,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),(R Z4370 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),Z5244,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2214 u59 59),Z6200,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3337,Z7189,Z3337,Z3337⟩⟩,⟨⟨(R u28 Z566 28),(R Z4630 u109 109),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1459,Z5387,Z1459,Z1459⟩,⟨(R u63 Z2404 63),Z6508,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3575,Z7520,Z3575,Z3575⟩⟩,⟨⟨Z774,(R Z4817 u93 93),Z774,Z774⟩,⟨(R u36 Z1723 36),(R Z5627 u109 109),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2657,Z6772,Z2657,Z2657⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z4857,Z811,Z811⟩,⟨Z1817,Z5736,Z1817,Z1817⟩,⟨(R u114 Z2703 114),Z6850,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z296,Z4112,Z296,Z296⟩,⟨Z1049,(R Z5013 u109 109),Z1049,Z1049⟩,⟨(R u104 Z2059 104),Z5972,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z2956 121),Z7042,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z473,Z4434,Z473,Z473⟩,⟨(R u84 Z1219 84),(R Z5290 u109 109),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2249,Z6288,Z2249,Z2249⟩,⟨Z3425,Z7263,Z3425,Z3425⟩⟩,⟨⟨Z606,Z4700,Z606,Z606⟩,⟨(R u63 Z1557 63),(R (R Z5513 u93 93) u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6624,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3653,Z7653,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3966,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),(R Z4880 u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1885,Z5781,Z1885,Z1885⟩,⟨(R u62 Z2781 62),Z6889,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4235,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1102,Z5054,Z1102,Z1102⟩,⟨(R u121 Z2117 121),Z6044,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z7069,Z3071,Z3071⟩⟩,⟨⟨Z491,Z4528,Z491,Z491⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5337 u93 93),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2272,Z6376,Z2272,Z2272⟩,⟨Z3473,Z7329,Z3473,Z3473⟩⟩,⟨⟨(R Z675 u46 46),(R Z4743 u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1611 28),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u114 Z2596 114),Z6712,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3716,Z7793,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4014,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u114 Z908 114),Z4930,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5820 u109 109),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2837,Z6911,Z2837,Z2837⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4286,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1139 7),(R Z5228 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2185 u122 122),Z6124,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7161,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4592 u109 109),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 (R u27 Z1395 27) 28),Z5371,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6457,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3533,Z7393,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z713 7),Z4788,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1678 1),Z5610,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2634 u59 59),Z6746,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4068 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1012 84),(R Z4966 u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1992 7),Z5878,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2900 u64 64),Z6952,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4384 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R Z5260 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2224,Z6220,Z2224,Z2224⟩,⟨Z3355,Z7198,Z3355,Z3355⟩⟩,⟨⟨Z577,(R (R Z4634 u109 109) u117 117),Z577,Z577⟩,⟨(R Z1470 u61 61),(R (R Z5393 u109 109) u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 Z2415 63),Z6528,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3586,Z7569,Z3586,Z3586⟩⟩,⟨⟨Z782,(R (R Z4822 u93 93) u117 117),Z782,Z782⟩,⟨(R u114 Z1755 114),(R Z5634 u117 117),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2661,Z6785,Z2661,Z2661⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3837,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z797,(R Z4830 u109 109),Z797,Z797⟩,⟨Z1765,(R Z5647 u117 117),Z1765,Z1765⟩,⟨Z2666,Z6806,Z2666,Z2666⟩⟩,⟨⟨Z268,Z4082,Z268,Z268⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z4975 u93 93) u117 117),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5906,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u104 Z2914 104),Z6980,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z447,(R Z4403 u93 93),Z447,Z447⟩,⟨(R Z1203 u20 20),Z5266,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2238,Z6244,Z2238,Z2238⟩,⟨Z3376,Z7221,Z3376,Z3376⟩⟩,⟨⟨Z587,Z4654,Z587,Z587⟩,⟨(R u62 Z1509 62),Z5400,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2432,Z6585,Z2432,Z2432⟩,⟨Z3595,Z7602,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z830 1),(R Z4864 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1827 36),Z5750,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2729,Z6867,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z305 7),(R Z4200 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,Z5024,Z1076,Z1076⟩,⟨(R u104 Z2076 104),Z6000,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2961 121),Z7049,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z480,Z4450,Z480,Z480⟩,⟨(R u84 Z1225 84),Z5305,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2254,Z6316,Z2254,Z2254⟩,⟨Z3446,Z7276,Z3446,Z3446⟩⟩,⟨⟨Z623,(R Z4712 u117 117),Z623,Z623⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5519 u93 93),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u104 Z2491 104),Z6648,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3670,Z7675,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3986,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),Z4887,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1897,(R Z5793 u109 109),Z1897,Z1897⟩,⟨(R u126 Z2812 126),Z6895,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4248,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1118,Z5199,Z1118,Z1118⟩,⟨(R Z2157 u46 46),Z6065,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7104,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z515,Z4554,Z515,Z515⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5344 u109 109),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2281,Z6404,Z2281,Z2281⟩,⟨Z3500,Z7342,Z3500,Z3500⟩⟩,⟨⟨Z680,(R Z4770 u93 93),Z680,Z680⟩,⟨Z1640,(R (R Z5577 u93 93) u117 117),Z1640,Z1640⟩,⟨(R (R u114 Z2610 114) u122 122),Z6727,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3735,Z7831,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,Z4030,Z141,Z141⟩,⟨(R u84 Z947 84),(R Z4938 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z1954 104),(R (R Z5832 u109 109) u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2858,Z6923,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z389 1),(R Z4298 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),Z5236,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,Z6168,Z2194,Z2194⟩,⟨Z3320,Z7173,Z3320,Z3320⟩⟩,⟨⟨Z557,Z4604,Z557,Z557⟩,⟨(R u28 (R u27 Z1404 27) 28),(R Z5378 u117 117),(R u28 (R u27 Z1404 27) 28),(R u28 (R u27 Z1404 27) 28)⟩,⟨(R u126 Z2388 126),Z6480,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3550,Z7461,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z722 7),Z4794,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R Z5617 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z6757,Z2645,Z2645⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z803,Z4835,Z803,Z803⟩,⟨Z1803,Z5714,Z1803,Z1803⟩,⟨(R u36 Z2683 36),Z6815,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z288,(R Z4092 u109 109),Z288,Z288⟩,⟨Z1024,Z4981,Z1024,Z1024⟩,⟨(R u71 Z2016 71),Z5942,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2926 u128 128),Z7025,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z458,(R (R Z4408 u93 93) u117 117),Z458,Z458⟩,⟨(R Z1207 u20 20),Z5274,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2242,Z6257,Z2242,Z2242⟩,⟨Z3385,Z7229,Z3385,Z3385⟩⟩,⟨⟨(R Z595 u92 92),Z4664,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u62 Z1516 62),Z5410,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6596,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3619,Z7616,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z4869,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1838 36),(R Z5757 u117 117),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2740 u61 61),Z6880,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4214,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1080,(R (R Z5032 u109 109) u117 117),Z1080,Z1080⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6020,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7055,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z484,(R Z4454 u117 117),Z484,Z484⟩,⟨Z1232,(R Z5327 u93 93),Z1232,Z1232⟩,⟨Z2258,Z6340,Z2258,Z2258⟩,⟨Z3454,Z7294,Z3454,Z3454⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4734,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),(R Z5540 u93 93),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127)⟩,⟨Z2507,Z6668,Z2507,Z2507⟩,⟨Z3677,Z7779,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3996 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z901 84),(R Z4899 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5800,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),Z6900,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4272,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),(R Z5204 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2162 u46 46),Z6092,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z7141,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4571,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u28 (R u27 Z1342 27) 28),Z5349,(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨(R Z2290 u100 100),Z6424,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3506,Z7367,Z3506,Z3506⟩⟩,⟨⟨(R Z699 u94 94),Z4775,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5582 u93 93) u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2614,Z6735,Z2614,Z2614⟩,Z3741⟩⟩,⟨⟨⟨Z194,Z4039,Z194,Z194⟩,⟨(R u84 Z999 84),Z4943,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1962 104),(R Z5847 u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6934,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4306,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1163 71),Z5240,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2210 u59 59),Z6184,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3325,Z7179,Z3325,Z3325⟩⟩,⟨⟨(R u28 Z563 28),Z4616,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 (R Z1420 u20 20) 28),Z5383,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R u126 Z2394 126),Z6492,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3568,Z7503,Z3568,Z3568⟩⟩,⟨⟨Z762,(R Z4813 u93 93),Z762,Z762⟩,⟨(R u65 Z1704 65),Z5622,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z6762,Z2651,Z2651⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z807 u79 79),(R Z4851 u109 109),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R Z1814 u100 100),(R Z5725 u109 109),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2697,Z6830,Z2697,Z2697⟩⟩,⟨⟨Z293,Z4103,Z293,Z293⟩,⟨Z1044,Z4988,Z1044,Z1044⟩,⟨(R u71 Z2022 71),Z5960,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z7038,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z469,Z4428,Z469,Z469⟩,⟨(R u84 Z1213 84),Z5283,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2246,Z6272,Z2246,Z2246⟩,⟨Z3413,Z7259,Z3413,Z3413⟩⟩,⟨⟨Z599,(R Z4695 u117 117),Z599,Z599⟩,⟨Z1521,(R Z5510 u93 93),Z1521,Z1521⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6608,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3645,Z7634,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R Z4876 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1874,(R Z5770 u117 117),Z1874,Z1874⟩,⟨Z2772,Z6886,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z325 71),(R Z4224 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1088,Z5048,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6036,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),Z7062,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z488,Z4462,Z488,Z488⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5332 u93 93) u109 109),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u36 Z2262 36),Z6356,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3470,Z7303,Z3470,Z3470⟩⟩,⟨⟨Z654,Z4740,Z654,Z654⟩,⟨Z1606,(R Z5554 u93 93),Z1606,Z1606⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6700,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3712,Z7785,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4008,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u114 (R u84 Z905 84) 114),Z4924,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1931,Z5814,Z1931,Z1931⟩,⟨(R u63 Z2830 63),Z6904,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4280,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1132 7),(R Z5225 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,Z6108,Z2177,Z2177⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z7155,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨Z548,Z4582,Z548,Z548⟩,⟨(R u27 Z1352 27),Z5366,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2306,Z6444,Z2306,Z2306⟩,⟨Z3522,Z7384,Z3522,Z3522⟩⟩,⟨⟨(R Z704 u94 94),Z4782,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1666 1),Z5605,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2626,Z6742,Z2626,Z2626⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4056,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1006 84),(R Z4948 u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1975,(R Z5864 u117 117),Z1975,Z1975⟩,⟨Z2882,Z6942,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z422 65),(R Z4372 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),Z5245,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2220,Z6204,Z2220,Z2220⟩,⟨Z3351,Z7190,Z3351,Z3351⟩⟩,⟨⟨Z573,(R Z4631 u109 109),Z573,Z573⟩,⟨Z1461,Z5388,Z1461,Z1461⟩,⟨(R u63 Z2407 63),Z6512,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3582,Z7538,Z3582,Z3582⟩⟩,⟨⟨Z777,(R (R Z4818 u93 93) u109 109),Z777,Z777⟩,⟨Z1743,(R (R Z5628 u109 109) u117 117),Z1743,Z1743⟩,⟨Z2658,Z6775,Z2658,Z2658⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z4859,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1820 36),Z5744,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u114 (R u84 Z2705 84) 114),Z6853,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩⟩,⟨⟨Z297,Z4114,Z297,Z297⟩,⟨(R Z1072 u117 117),Z5016,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z2064 104),Z5980,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z2957 121),Z7044,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z476,Z4436,Z476,Z476⟩,⟨(R u84 Z1221 84),Z5293,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u36 Z2250 36),Z6292,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3427,Z7264,Z3427,Z3427⟩⟩,⟨⟨Z609,Z4702,Z609,Z609⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z5514 u93 93),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R u104 Z2482 104),Z6628,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3661,Z7654,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3974,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z886 u20 20) u50 50),(R Z4881 u109 109),(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨Z1888,(R Z5784 u117 117),Z1888,Z1888⟩,⟨(R u62 Z2786 62),Z6890,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4236,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,(R Z5194 u93 93),Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z6048,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u28 Z3091 28),Z7070,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z492,Z4535,Z492,Z492⟩,⟨Z1288,(R Z5338 u93 93),Z1288,Z1288⟩,⟨Z2274,Z6380,Z2274,Z2274⟩,⟨Z3488,Z7330,Z3488,Z3488⟩⟩,⟨⟨(R Z676 u46 46),Z4746,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1612 28),(R (R Z5564 u93 93) u109 109),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u114 Z2598 114),Z6713,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3718,Z7794,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4016,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u114 Z909 114),Z4932,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1949 u46 46),(R Z5821 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u63 Z2839 63),Z6913,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4288,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R Z5230 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2186 u122 122),Z6128,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7168,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z553,Z4594,Z553,Z553⟩,⟨(R u28 (R u27 Z1397 27) 28),Z5373,(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6460,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3545,Z7394,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z714 7),Z4789,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z5612,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u59 59),Z6748,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4069,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1015 84),(R Z4968 u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1993 7),Z5890,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2902 u40 40) u64 64),Z6957,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4388 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1177,Z5261,Z1177,Z1177⟩,⟨Z2233,Z6224,Z2233,Z2233⟩,⟨Z3357,Z7199,Z3357,Z3357⟩⟩,⟨⟨Z579,(R (R Z4636 u109 109) u117 117),Z579,Z579⟩,⟨(R Z1471 u61 61),(R Z5394 u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u63 Z2417 63),Z6532,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3589,Z7574,Z3589,Z3589⟩⟩,⟨⟨Z783,(R Z4823 u93 93),Z783,Z783⟩,⟨Z1756,Z5636,Z1756,Z1756⟩,⟨Z2662,Z6786,Z2662,Z2662⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3839,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z798,Z4831,Z798,Z798⟩,⟨(R u36 Z1770 36),(R Z5648 u117 117),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2671,Z6809,Z2671,Z2671⟩⟩,⟨⟨Z269,Z4084,Z269,Z269⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z4976 u93 93),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5910,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u104 Z2916 104),Z6983,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z452,(R Z4404 u93 93),Z452,Z452⟩,⟨(R Z1204 u20 20),Z5268,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2239,Z6245,Z2239,Z2239⟩,⟨Z3378,Z7224,Z3378,Z3378⟩⟩,⟨⟨Z590,Z4655,Z590,Z590⟩,⟨(R u62 Z1510 62),Z5401,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6588,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3596,Z7603,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z4865,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1828 36),(R Z5753 u109 109),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2731,Z6868,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z315 7),Z4201,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,Z5027,Z1077,Z1077⟩,⟨(R u104 (R Z2077 u100 100) 104),Z6004,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R u121 Z2962 121),Z7050,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z481,Z4451,Z481,Z481⟩,⟨(R u84 Z1226 84),(R Z5307 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2255,Z6324,Z2255,Z2255⟩,⟨Z3447,Z7287,Z3447,Z3447⟩⟩,⟨⟨Z625,(R Z4716 u117 117),Z625,Z625⟩,⟨(R u63 Z1568 63),(R (R Z5534 u93 93) u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u104 Z2495 104),Z6652,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3671,Z7682,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3987,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u114 (R u84 Z894 84) 114),Z4895,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1898,(R Z5794 u109 109),Z1898,Z1898⟩,⟨(R u126 Z2813 126),Z6897,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4260 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1121,(R Z5200 u109 109),Z1121,Z1121⟩,⟨(R Z2159 u46 46),Z6068,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7111,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z523,Z4556,Z523,Z523⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5345,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2284,Z6408,Z2284,Z2284⟩,⟨Z3501,Z7363,Z3501,Z3501⟩⟩,⟨⟨Z683,Z4771,Z683,Z683⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5578 u93 93),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6731,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3737,Z7832,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4031,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z950 84),Z4939,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1957,(R (R Z5833 u109 109) u117 117),Z1957,Z1957⟩,⟨(R (R Z2872 u117 117) u127 127),Z6926,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4300 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),Z5237,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,Z6172,Z2198,Z2198⟩,⟨Z3321,Z7174,Z3321,Z3321⟩⟩,⟨⟨(R u28 Z558 28),(R Z4608 u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1407 28),Z5379,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2390 126),Z6481,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3563,Z7471,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z723 7),(R Z4795 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z5618,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z6758,Z2646,Z2646⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z804,Z4836,Z804,Z804⟩,⟨Z1805,(R Z5717 u109 109),Z1805,Z1805⟩,⟨(R u114 Z2693 114),Z6817,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z290,Z4094,Z290,Z290⟩,⟨Z1032,(R Z4983 u109 109),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z5950,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2935 57),Z7031,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z459,(R Z4412 u93 93),Z459,Z459⟩,⟨(R u84 Z1209 84),Z5275,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2243,Z6260,Z2243,Z2243⟩,⟨Z3386,Z7234,Z3386,Z3386⟩⟩,⟨⟨(R Z596 u92 92),Z4666,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1518 62),(R Z5412 u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6597,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3620,Z7627,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z4871,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u36 Z1844 36) u40 40),Z5759,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R Z2741 u61 61),Z6881,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4216,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1081,(R Z5034 u109 109),Z1081,Z1081⟩,⟨(R u104 (R Z2082 u100 100) 104),Z6024,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7056,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z485,(R Z4456 u117 117),Z485,Z485⟩,⟨Z1235,(R Z5329 u93 93),Z1235,Z1235⟩,⟨(R u36 Z2259 36),Z6344,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3456,Z7295,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4735,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5544 u93 93),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2518 57),Z6672,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,Z7780,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3998,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z902 84),Z4901,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5808,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2825,Z6901,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),Z4274,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1127 u94 94),Z5205,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2166,Z6096,Z2166,Z2166⟩,⟨(R u126 Z3197 126),Z7143,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4576 u117 117),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5350,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R Z2292 u100 100),Z6428,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3517,Z7369,Z3517,Z3517⟩⟩,⟨⟨(R Z701 u94 94),(R Z4776 u109 109),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5584 u93 93),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2619,Z6737,Z2619,Z2619⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4040,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1000 84),(R Z4944 u109 109),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u104 Z1963 104),(R Z5848 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2876 u127 127),Z6937,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4308,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),Z5242,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2212 u59 59),Z6188,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3326,Z7184,Z3326,Z3326⟩⟩,⟨⟨Z564,(R Z4622 u109 109),Z564,Z564⟩,⟨Z1450,Z5385,Z1450,Z1450⟩,⟨Z2401,Z6500,Z2401,Z2401⟩,⟨Z3569,Z7510,Z3569,Z3569⟩⟩,⟨⟨Z770,(R Z4815 u93 93),Z770,Z770⟩,⟨Z1706,Z5623,Z1706,Z1706⟩,⟨Z2652,Z6764,Z2652,Z2652⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z808 u79 79),Z4854,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R Z1815 u100 100),(R Z5729 u109 109),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u84 Z2699 84),Z6832,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z294,Z4104,Z294,Z294⟩,⟨Z1046,Z4989,Z1046,Z1046⟩,⟨(R u71 Z2023 71),Z5964,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2954 121),Z7040,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z470,Z4430,Z470,Z470⟩,⟨(R u84 Z1215 84),(R Z5287 u109 109),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u36 Z2247 36),Z6280,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3415,Z7261,Z3415,Z3415⟩⟩,⟨⟨Z602,(R Z4696 u117 117),Z602,Z602⟩,⟨Z1553,(R Z5511 u93 93),Z1553,Z1553⟩,⟨(R (R Z2476 u40 40) u46 46),Z6616,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3649,Z7637,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3918 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,(R Z4878 u109 109),Z859,Z859⟩,⟨Z1876,Z5772,Z1876,Z1876⟩,⟨(R u62 Z2774 62),Z6887,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4226,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1089,Z5049,Z1089,Z1089⟩,⟨(R u57 Z2095 57),Z6040,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),Z7064,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z489,Z4464,Z489,Z489⟩,⟨(R u121 Z1270 121),(R Z5333 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2269,Z6360,Z2269,Z2269⟩,⟨Z3471,Z7320,Z3471,Z3471⟩⟩,⟨⟨Z657,Z4741,Z657,Z657⟩,⟨(R u28 Z1607 28),(R Z5557 u93 93),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u121 Z2547 121),Z6704,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,Z7786,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4010,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4927,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1934,(R Z5818 u109 109),Z1934,Z1934⟩,⟨(R u63 Z2833 63),Z6905,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4282 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R Z5226 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,Z6112,Z2180,Z2180⟩,⟨(R u63 Z3231 63),Z7156,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u28 Z549 28),Z4584,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u27 Z1358 27),(R Z5369 u117 117),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2310,Z6448,Z2310,Z2310⟩,⟨Z3524,Z7385,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),(R Z4785 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),Z5606,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,Z6744,Z2629,Z2629⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4058,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1008 84),Z4949,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,Z5866,Z1977,Z1977⟩,⟨Z2885,Z6946,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z424 65),(R Z4380 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),Z5258,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2221,Z6208,Z2221,Z2221⟩,⟨Z3352,Z7193,Z3352,Z3352⟩⟩,⟨⟨Z574,(R Z4632 u109 109),Z574,Z574⟩,⟨Z1464,(R Z5390 u109 109),Z1464,Z1464⟩,⟨(R u63 Z2411 63),Z6520,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3583,Z7562,Z3583,Z3583⟩⟩,⟨⟨Z779,(R Z4819 u93 93),Z779,Z779⟩,⟨(R u114 Z1744 114),(R Z5629 u109 109),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2659,Z6780,Z2659,Z2659⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R Z4860 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1821 36),Z5745,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u114 (R u84 Z2707 84) 114),Z6855,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨Z298,Z4116,Z298,Z298⟩,⟨(R (R Z1073 u93 93) u117 117),Z5018,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 Z2070 104),Z5984,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2958 121),Z7045,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z477,(R Z4440 u109 109),Z477,Z477⟩,⟨Z1222,Z5296,Z1222,Z1222⟩,⟨(R u36 Z2251 36),Z6300,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3428,Z7269,Z3428,Z3428⟩⟩,⟨⟨Z615,Z4703,Z615,Z615⟩,⟨(R u63 Z1563 63),(R Z5516 u93 93),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u104 Z2485 104),Z6632,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3663,Z7658,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3976,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z887 u20 20) u50 50),Z4884,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1893,Z5786,Z1893,Z1893⟩,⟨(R u62 Z2787 62),Z6892,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4240 u117 117),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1105,Z5195,Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z6052,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3092 u59 59) u64 64),Z7073,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨Z493,(R Z4540 u117 117),Z493,Z493⟩,⟨(R u28 Z1302 28),Z5341,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2275,Z6392,Z2275,Z2275⟩,⟨Z3489,Z7334,Z3489,Z3489⟩⟩,⟨⟨(R Z677 u46 46),Z4748,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1614,(R Z5567 u93 93),Z1614,Z1614⟩,⟨(R u114 Z2602 114),Z6714,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3719,Z7796,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4020 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u114 Z910 114),(R Z4933 u117 117),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5828 u109 109) u117 117),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u63 Z2842 63),Z6917,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4294,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1143 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2187 u122 122),Z6133,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7169,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z554 28),Z4596,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 (R u27 Z1398 27) 28),(R Z5374 u109 109),(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6464,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3546,Z7396,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z716 7),Z4790,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z5613 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2638 u59 59),Z6749,(R Z2638 u59 59),(R Z2638 u59 59)⟩,Z3786⟩⟩,⟨⟨⟨Z247,Z4070,Z247,Z247⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4969 u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1995 7),Z5894,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2904 u40 40) u64 64),Z6964,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4390 u93 93) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,Z5263,Z1182,Z1182⟩,⟨Z2235,Z6232,Z2235,Z2235⟩,⟨Z3372,Z7200,Z3372,Z3372⟩⟩,⟨⟨Z581,(R Z4640 u109 109),Z581,Z581⟩,⟨(R Z1472 u61 61),(R Z5395 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2418 63),Z6572,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3591,Z7598,Z3591,Z3591⟩⟩,⟨⟨Z784,(R Z4824 u93 93),Z784,Z784⟩,⟨(R u114 Z1757 114),(R Z5643 u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2663,Z6789,Z2663,Z2663⟩,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36775 ok36775)
