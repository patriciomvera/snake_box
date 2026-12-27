import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s25075 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105562176667712) (lf 57349) (lf 57349)) (node (lf 4362346525) (lf 105561572687936) (lf 4362346525) (lf 4362346525)) (node (lf 1495254454881517580) (lf 936849886958714892) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 3277079)) (node (node (lf 106507) (lf 837755296490635292) (lf 106507) (lf 106507)) (node (lf 59926672416805) (lf 1103503964429336596) (lf 59926672416805) (lf 59926672416805)) (node (lf 12765696389844703002650) (lf 7453250300183650320406) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3522881)) (node (node (lf 10134659219) (lf 12483084346) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 1103500667773452336) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1099005867797004452) (lf 7453250305681208459296) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3473789)) (node (node (lf 85232590957989897410068490) (lf 105561572507700) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 7453376393276635529224) (lf 15235326147) (lf 15235326147)) (node (lf 7986667575) (lf 7453376415266868084784) (lf 7986667575) (lf 7986667575)) (lf 16644137080))) (node (node (node (lf 1597573) (lf 1117009265149542484) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 1117009264277127252) (lf 6644097059) (lf 6644097059)) (node (lf 6107619411) (lf 6272586620770541846548) (lf 6107619411) (lf 6107619411)) (lf 3211553)) (node (node (lf 702640716170477700) (lf 8043645193033766928412) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 846773498580123788) (lf 134702523695130) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14832853149) (lf 7674755344256643710998) (lf 14832853149) (lf 14832853149)) (lf 3424597)) (node (node (lf 14295408787) (lf 835670) (lf 14295408787) (lf 14295408787)) (node (lf 12953559213) (lf 1103492972131467326) (lf 12953559213) (lf 12953559213)) (node (lf 893029) (lf 8560262115688654241824) (lf 893029) (lf 893029)) (lf 85765396856843)) (node (node (lf 18143888236565) (lf 136347898544180) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 7231790286609372577804) (lf 1630279) (lf 1630279)) (node (lf 1007725) (lf 972886383511928902) (lf 1007725) (lf 1007725)) (lf 102258474123275))) (node (node (node (lf 4630585349) (lf 1026940571136852058) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 134702523547656) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510330671253) (lf 7453232284685629177876) (lf 121510330671253) (lf 121510330671253)) (lf 3260715)) (node (node (lf 1302667) (lf 11543167020) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 1103500666699710496) (lf 11879686289) (lf 11879686289)) (node (lf 14967062686) (lf 6493992588950267789338) (lf 14967062686) (lf 14967062686)) (lf 3440993)) (node (node (lf 12416376981) (lf 94563771793452) (lf 12416376981) (lf 12416376981)) (node (lf 96114251522628260181950494) (lf 1103509466550960216) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 811059) (lf 855785095410728998) (lf 811059) (lf 811059)) (lf 1116978478555529244)) (node (node (lf 121506840682637) (lf 125351037157430) (lf 121506840682637) (lf 121506840682637)) (node (lf 14564253833) (lf 7010456379322219577356) (lf 14564253833) (lf 14564253833)) (node (lf 3260675) (lf 7969930293024530235454) (lf 3260675) (lf 3260675)) (lf 8456142859))) (node (node (node (lf 188423) (lf 116558702215196) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 855760903269236748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 103367511432038389123694614) (lf 7674755343157132083220) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3424567)) (node (node (lf 11879456909) (lf 16643981364) (lf 11879456909) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 909818392046288934) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15369789635) (lf 7305766421785276301338) (lf 15369789635) (lf 15369789635)) (lf 3473779)) (node (node (lf 14564139169) (lf 8412697176895033917484) (lf 14564139169) (lf 14564139169)) (node (lf 106115557171377) (lf 7453223270889304653832) (lf 106115557171377) (lf 106115557171377)) (node (lf 958565) (lf 909828291207708714) (lf 958565) (lf 958565)) (lf 12885426187)) (node (node (lf 6375596059) (lf 8412670162993851039802) (lf 6375596059) (lf 6375596059)) (node (lf 1044953874766020744) (lf 8560027917512914272268) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 3244301) (lf 136348770959414)))) (node (node (node (node (lf 548869) (lf 1026926277217255488) (lf 548869) (lf 548869)) (node (lf 106113677910173) (lf 105561572819008) (lf 106113677910173) (lf 106113677910173)) (node (lf 6376005711) (lf 7969849200743446724620) (lf 6376005711) (lf 6376005711)) (lf 3195163)) (node (node (lf 1155211) (lf 981870486713974812) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786292748) (lf 1103473178237517846) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 122610379350171) (lf 855785094336987158) (lf 122610379350171) (lf 122610379350171)) (lf 3227975)) (node (node (lf 10403111059) (lf 12885606464) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 134703329247300) (lf 105016045559963) (lf 105016045559963)) (node (lf 13208400238713586335814) (lf 7674701306558673305632) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3383707)) (node (node (lf 102814874558611) (lf 1117009263874179124) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 8191264170624869285896) (lf 1613893) (lf 1613893)) (node (lf 1693419988264583272) (lf 7969903263730184568880) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 94561490010123))) (node (node (node (lf 1597575) (lf 119856096297046) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 125351171489878) (lf 12013838499) (lf 12013838499)) (node (lf 14295916739) (lf 7453178241490100633620) (lf 14295916739) (lf 14295916739)) (lf 3195173)) (node (node (lf 139275) (lf 954848888681562140) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 909811795379175450) (lf 3288719399) (lf 3288719399)) (node (lf 6376087639) (lf 8560262110191096102934) (lf 6376087639) (lf 6376087639)) (lf 3408215)) (node (node (lf 117108525670533) (lf 136354072559706) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 1103496271069052996) (lf 1564735) (lf 1564735)) (node (lf 1908913) (lf 909828290805055524) (lf 1908913) (lf 1908913)) (lf 85771235541020)) (node (node (lf 1279039888305635348) (lf 102261426962486) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 56630687948871) (lf 7969660049559096819724) (lf 56630687948871) (lf 56630687948871)) (node (lf 2007229) (lf 999910180299456586) (lf 2007229) (lf 2007229)) (lf 116553870114827))) (node (node (node (lf 2483200005) (lf 119856096591962) (lf 2483200005) (lf 2483200005)) (node (lf 125355399856260) (lf 1103492968507588616) (lf 125355399856260) (lf 125355399856260)) (node (lf 9003002017000365523092) (lf 7453277320681902964756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178801)) (node (node (lf 1140957193) (lf 125355869110316) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 134702523777060) (lf 3691421747) (lf 3691421747)) (node (lf 5973352481) (lf 7010510430214329516058) (lf 5973352481) (lf 5973352481)) (lf 3391845)) (node (node (lf 14563942551) (lf 837764095536480300) (lf 14563942551) (lf 14563942551)) (node (lf 105565935583390) (lf 5903588682303826657288) (lf 105565935583390) (lf 105565935583390)) (node (lf 2007267) (lf 7969849215037097885734) (lf 2007267) (lf 2007267)) (lf 85770362912779)) (node (node (lf 8117288054694580748428) (lf 1026940568519524406) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14027366537) (lf 7969687071156861091852) (lf 14027366537) (lf 14027366537)) (node (lf 3449251) (lf 8560289153779092930622) (lf 3449251) (lf 3449251)) (lf 105557411676171))) (node (node (node (lf 1237127) (lf 10469818396) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 909804098797781004) (lf 11611234467) (lf 11611234467)) (node (lf 8120901719) (lf 6051225692985136201750) (lf 8120901719) (lf 8120901719)) (lf 3440955)) (node (node (lf 11879587985) (lf 14227767350) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 1103500667102363686) (lf 34638307581975) (lf 34638307581975)) (node (lf 1876069) (lf 7453367395972985421850) (lf 1876069) (lf 1876069)) (lf 3408249)) (node (node (lf 972878685320429716) (lf 1116987274044571692) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 869299194305118384) (lf 7010528434717234380808) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2007269) (lf 7453367404769078444074) (lf 2007269) (lf 2007269)) (lf 704523)) (node (node (lf 10805829787) (lf 1116994970223034426) (lf 10805829787) (lf 10805829787)) (node (lf 14698504387) (lf 7969741114352389636108) (lf 14698504387) (lf 14698504387)) (lf 3211535) (lf 864793387331960843)))) (node (node (node (node (lf 286739) (lf 1116998270033264704) (lf 286739) (lf 286739)) (node (lf 106113677893777) (lf 1117009263874195540) (lf 106113677893777) (lf 106113677893777)) (node (lf 1712209) (lf 7674755338759085572108) (lf 1712209) (lf 1712209)) (lf 3326235)) (node (node (lf 1155085) (lf 7822257242551085383708) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 1103489670912180246) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610245001371) (lf 7305766419586253045782) (lf 122610245001371) (lf 122610245001371)) (lf 3244363)) (node (node (lf 1220629) (lf 136352327729216) (lf 1220629) (lf 1220629)) (node (lf 855787295844221098) (lf 111063023444042) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 197920146923620) (lf 7453376406470775062560) (lf 197920146923620) (lf 197920146923620)) (lf 3539327)) (node (node (lf 120407194820755) (lf 6845808692) (lf 120407194820755) (lf 120407194820755)) (node (lf 6778560517) (lf 5682263784414951669772) (lf 6778560517) (lf 6778560517)) (node (lf 136905775456441) (lf 891817192172601406) (lf 136905775456441) (lf 136905775456441)) (lf 94567328825388))) (node (node (node (lf 1335443) (lf 9060532310) (lf 1335443) (lf 1335443)) (node (lf 55528357404707) (lf 1026940570264436826) (lf 55528357404707) (lf 55528357404707)) (node (lf 1744981) (lf 6272613642368306118676) (lf 1744981) (lf 1744981)) (lf 3211559)) (node (node (lf 385035) (lf 1026906483659030556) (lf 385035) (lf 385035)) (node (lf 4228243495) (lf 134702523744288) (lf 4228243495) (lf 4228243495)) (node (lf 8523604055) (lf 828750302701420570) (lf 8523604055) (lf 8523604055)) (lf 3359067)) (node (node (lf 10256632915856606773254) (lf 15301853284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356211743) (lf 1103500669249847366) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007735) (lf 7453376408669798318116) (lf 1007735) (lf 1007735)) (lf 954848888546885643)) (node (node (lf 88521223397517) (lf 1026926274868150326) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356253318) (lf 6272568601973985820684) (lf 13356253318) (lf 13356253318)) (node (lf 1720444884832141374) (lf 8191237178713918963774) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 119855827861556))) (node (node (node (lf 10000375941) (lf 125353654730852) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 1103463281961631756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 52232775721031) (lf 999900282278887444) (lf 52232775721031) (lf 52232775721031)) (lf 3375413)) (node (node (lf 2214731785) (lf 442420) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 909817292534661156) (lf 3959873587) (lf 3959873587)) (node (lf 193519952724000) (lf 7453250302382673575962) (lf 193519952724000) (lf 193519952724000)) (lf 3457383)) (node (node (lf 10805747849) (lf 8043645201829859950636) (lf 10805747849) (lf 10805747849)) (node (lf 35738356162593) (lf 5903624711100845686792) (lf 35738356162593) (lf 35738356162593)) (node (lf 2023635) (lf 8191246172719034187814) (lf 2023635) (lf 2023635)) (lf 1105972)) (node (node (lf 8117414157133615890572) (lf 136347898544182) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15638143185) (lf 828750301761896460) (lf 15638143185) (lf 15638143185)) (node (lf 3178761) (lf 8560262136579375169606) (lf 3178761) (lf 3178761)) (lf 9060401206))) (node (node (node (lf 1188959098322862084) (lf 774704904660156444) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1417261) (lf 1103509461450686476) (lf 1417261) (lf 1417261)) (node (lf 1777877) (lf 8191048005539336503318) (lf 1777877) (lf 1777877)) (lf 3244351)) (node (node (lf 1204243) (lf 835638) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 1103492970789290026) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 57731139018789) (lf 7674755346455666966554) (lf 57731139018789) (lf 57731139018789)) (lf 3506553)) (node (node (lf 1269787) (lf 136347495350324) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 855785093397463048) (lf 1597507) (lf 1597507)) (node (lf 8121147495) (lf 8191264189316566958122) (lf 8121147495) (lf 8121147495)) (lf 15301640203)) (node (node (lf 10671579287) (lf 102263037935674) (lf 10671579287) (lf 10671579287)) (node (lf 5436432397) (lf 7453250294686092181516) (lf 5436432397) (lf 5436432397)) (lf 3326223) (lf 102260353220619)))) (node (node (node (node (lf 1106053) (lf 116557561380948) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 981901275455766612) (lf 2617548835) (lf 2617548835)) (node (lf 1728595) (lf 8191327223218675843084) (lf 1728595) (lf 1728595)) (lf 3473693)) (node (node (lf 95117487743109) (lf 9150422815860589019164) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511117) (lf 1103503964563554326) (lf 103915728511117) (lf 103915728511117)) (node (lf 999920078253801626) (lf 8560145016600784257046) (lf 999920078253801626) (lf 999920078253801626)) (lf 3457357)) (node (node (lf 46732801187861) (lf 14227914836) (lf 46732801187861) (lf 46732801187861)) (node (lf 855786745484361882) (lf 134705745166440) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2040041) (lf 7969903254934091546656) (lf 2040041) (lf 2040041)) (lf 136348502523915)) (node (node (lf 8043492070650799079562) (lf 1117012562409111604) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15369674949) (lf 6272559594774731063308) (lf 15369674949) (lf 15369674949)) (node (lf 1121530463204868280) (lf 999903583229689918) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 1116987273641295883))) (node (node (node (lf 1089541) (lf 9060728918) (lf 1089541) (lf 1089541)) (node (lf 55528894275589) (lf 1103463281693196296) (lf 55528894275589) (lf 55528894275589)) (node (lf 12544308436063486623764) (lf 7453205263087864905748) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3326247)) (node (node (lf 81605370723245044590002182) (lf 1026906485403975708) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 909815093511405600) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1827034) (lf 7674566195271317061658) (lf 1827034) (lf 1827034)) (lf 3490139)) (node (node (lf 10671546515) (lf 954857684640104492) (lf 10671546515) (lf 10671546515)) (node (lf 34638576148527) (lf 1103500669518282826) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007715) (lf 8560262117887677497380) (lf 1007715) (lf 1007715)) (lf 85771235803164)) (node (node (lf 103914386186381) (lf 981901273039798326) (lf 103914386186381) (lf 103914386186381)) (node (lf 14564335815) (lf 6125012663782550487052) (lf 14564335815) (lf 14564335815)) (node (lf 3195139) (lf 8560181067388035842110) (lf 3195139) (lf 3195139)) (lf 136348502523956))) (node (node (node (lf 13221666949) (lf 10469408796) (lf 13221666949) (lf 13221666949)) (node (lf 11208507526) (lf 720652914447876108) (lf 11208507526) (lf 11208507526)) (node (lf 47834326425623) (lf 7453367392674450538516) (lf 47834326425623) (lf 47834326425623)) (lf 3506485)) (node (node (lf 5436088337) (lf 704564) (lf 5436088337) (lf 5436088337)) (node (lf 102266595197074) (lf 1103500666968145956) (lf 102266595197074) (lf 102266595197074)) (node (lf 6778806307) (lf 855785094605422618) (lf 6778806307) (lf 6778806307)) (lf 3482023)) (node (node (lf 14563844233) (lf 8043735273822407524396) (lf 14563844233) (lf 14563844233)) (node (lf 106115691421881) (lf 8191029983444245594120) (lf 106115691421881) (lf 106115691421881)) (node (lf 1728691) (lf 8191327237512327004198) (lf 1728691) (lf 1728691)) (lf 442379)) (node (node (lf 4228128799) (lf 8412580091001303466042) (lf 4228128799) (lf 4228128799)) (node (lf 1044953874766020804) (lf 7674566187574735667212) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 3293449) (lf 8191327257303536304202) (lf 3293449) (lf 3293449)) (lf 119856096297014))) (node (node (node (lf 145136608681990) (lf 981870486713958428) (lf 145136608681990) (lf 145136608681990)) (node (lf 24741897609229) (lf 1103489670777962516) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232909905995) (lf 7010510428015306260502) (lf 52232909905995) (lf 52232909905995)) (lf 3375425)) (node (node (lf 1812127763) (lf 116560715481146) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 1103489672657010736) (lf 1531963) (lf 1531963)) (node (lf 107598678076771388835266596) (lf 8191327230915257237530) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375485)) (node (node (lf 50031738740763) (lf 954868679756480564) (lf 50031738740763) (lf 50031738740763)) (node (lf 97322144410151951708749891) (lf 7969849198544423469064) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8523800663) (lf 7453340386469849055280) (lf 8523800663) (lf 8523800663)) (lf 1138790)) (node (node (lf 14966579351) (lf 8412670166292385923136) (lf 14966579351) (lf 14966579351)) (node (lf 5436383245) (lf 7453277316283856453644) (lf 5436383245) (lf 5436383245)) (lf 3277077) (lf 102263642112058))))) (node (node (node (node (node (lf 90117) (lf 105558888153099) (lf 90117) (lf 90117)) (node (lf 4362346513) (lf 8412697187890150195264) (lf 4362346513) (lf 4362346513)) (node (lf 1495254455284170764) (lf 1044936278015803404) (lf 1495254455284170764) (lf 1495254455284170764)) (lf 3293463)) (node (node (lf 221195) (lf 864776894657511452) (lf 221195) (lf 221195)) (node (lf 59926672416781) (lf 1103509461987557396) (lf 59926672416781) (lf 59926672416781)) (node (lf 12765696389844702937114) (lf 7305703369191469744150) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3547567)) (node (node (lf 10403094675) (lf 136351925076026) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 1103503966308384816) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1099004218327990436) (lf 7453277327278972731424) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3506557)) (node (node (lf 87421711769747) (lf 116554004594740) (lf 87421711769747) (lf 87421711769747)) (node (lf 13624729795) (lf 8191246156226359771144) (lf 13624729795) (lf 13624729795)) (node (lf 2031863) (lf 7969885249331675054128) (lf 2031863) (lf 2031863)) (lf 1106046))) (node (node (node (lf 1138823) (lf 116557293273172) (lf 1138823) (lf 1138823)) (node (lf 6644129827) (lf 1026940568519524438) (lf 6644129827) (lf 6644129827)) (node (lf 5839151171) (lf 828747003763834900) (lf 5839151171) (lf 5839151171)) (lf 3244321)) (node (node (lf 774698310208405636) (lf 8412580074508629049372) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846771849111306380) (lf 1103489671180615706) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832803997) (lf 7969903249436533407766) (lf 14832803997) (lf 14832803997)) (lf 3490133)) (node (node (lf 117108525670547) (lf 16643981398) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559197) (lf 909831586588475454) (lf 12953559197) (lf 12953559197)) (node (lf 7315693613) (lf 7453232293481722200100) (lf 7315693613) (lf 7315693613)) (lf 85771235524636)) (node (node (lf 18143888236557) (lf 954865381221548086) (lf 18143888236557) (lf 18143888236557)) (node (lf 47834057990211) (lf 7305577262904345001996) (lf 47834057990211) (lf 47834057990211)) (node (lf 958573) (lf 999907981276201030) (lf 958573) (lf 958573)) (lf 105562176487476))) (node (node (node (lf 1409392645) (lf 1117012562409111563) (lf 1409392645) (lf 1409392645)) (node (lf 94569074278532) (lf 1103489669972656136) (lf 94569074278532) (lf 94569074278532)) (node (lf 9003002018649834406084) (lf 7010528441314304147476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3309867)) (node (node (lf 1302663) (lf 105564659515436) (lf 1302663) (lf 1302663)) (node (lf 12953460881) (lf 1103503965234642976) (lf 12953460881) (lf 12953460881)) (node (lf 6376071249) (lf 7010501423015074758682) (lf 6376071249) (lf 6376071249)) (lf 3490145)) (node (node (lf 14563860629) (lf 1026915279751790636) (lf 14563860629) (lf 14563860629)) (node (lf 106115691405471) (lf 1103509466953613406) (lf 106115691405471) (lf 106115691405471)) (node (lf 679987) (lf 909828290939273254) (lf 679987) (lf 679987)) (lf 1116978477548142603)) (node (node (lf 103914386137229) (lf 6845808694) (lf 103914386137229) (lf 103914386137229)) (node (lf 15637995657) (lf 7305604284502109274124) (lf 15637995657) (lf 15637995657)) (node (lf 3285391) (lf 8191291221909447508030) (lf 3285391) (lf 3285391)) (lf 9329164340))) (node (node (node (lf 319495) (lf 10469687324) (lf 319495) (lf 319495)) (node (lf 10994466657705893576714) (lf 1103489670241091596) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1777753) (lf 7969903248337021779988) (lf 1777753) (lf 1777753)) (lf 3522871)) (node (node (lf 14026940557) (lf 1032244) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461588500) (lf 1103492970520854566) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15369789603) (lf 7453340374375221149722) (lf 15369789603) (lf 15369789603)) (lf 3539315)) (node (node (lf 14564139145) (lf 9150611975841031946284) (lf 14564139145) (lf 14564139145)) (node (lf 106115557171361) (lf 8560027915313891016712) (lf 106115557171361) (lf 106115557171361)) (node (lf 958549) (lf 972878685991010346) (lf 958549) (lf 958549)) (lf 14227767307)) (node (node (lf 4228112407) (lf 9150539925943575281722) (lf 4228112407) (lf 4228112407)) (node (lf 1044953874766004360) (lf 6272640659568023879692) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 3260685) (lf 9060728886)))) (node (node (node (node (lf 155659) (lf 1026926274868150283) (lf 155659) (lf 155659)) (node (lf 12953329823) (lf 1116998269160849472) (lf 12953329823) (lf 12953329823)) (node (lf 5302214727) (lf 8560145011103226118156) (lf 5302214727) (lf 5302214727)) (lf 3244315)) (node (node (lf 1269899) (lf 1026906483658768412) (lf 1269899) (lf 1269899)) (node (lf 11068532857727317475340) (lf 1103475377260806166) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510733439179) (lf 909828289865531414) (lf 121510733439179) (lf 121510733439179)) (lf 3260743)) (node (node (lf 12013723795) (lf 119859653066816) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 134703463465030) (lf 103916399583387) (lf 103916399583387)) (node (lf 1908841) (lf 7969849211738563002400) (lf 1908841) (lf 1908841)) (lf 3408255)) (node (node (lf 120407060603027) (lf 116556688949300) (lf 120407060603027) (lf 120407060603027)) (node (lf 5704818755) (lf 8191327221019652587528) (lf 5704818755) (lf 5704818755)) (node (lf 1693419988264583256) (lf 8191264192615101841456) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 94561624227851))) (node (node (node (lf 1204363) (lf 125353386082390) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 125352782102614) (lf 15235063971) (lf 15235063971)) (node (lf 14295916691) (lf 7674539170375017906196) (lf 14295916691) (lf 14295916691)) (lf 3227941)) (node (node (lf 253969) (lf 8043735265026314502172) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 1103503964831989786) (lf 4228259887) (lf 4228259887)) (node (lf 6376087631) (lf 8560289131788860375062) (lf 6376087631) (lf 6376087631)) (lf 3424599)) (node (node (lf 954848892909928580) (lf 14630764634) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244535) (lf 1103500669115629636) (lf 35738356244535) (lf 35738356244535)) (node (lf 1712305) (lf 7453340379872779288612) (lf 1712305) (lf 1712305)) (lf 837755296490422283)) (node (node (lf 1279039888305635340) (lf 1116994970222805046) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12027664488512300269574) (lf 8191020978444014092300) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1810621) (lf 999917876880851032) (lf 1810621) (lf 1810621)) (lf 116557561364532))) (node (node (node (lf 4630683653) (lf 1117018060974129252) (lf 4630683653) (lf 4630683653)) (node (lf 125355869642884) (lf 909801899774525448) (lf 125355869642884) (lf 125355869642884)) (node (lf 9003002018649834291348) (lf 855785094202769428) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211569)) (node (node (lf 2214731789) (lf 11543560236) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 1103486373316771876) (lf 3959857203) (lf 3959857203)) (node (lf 193520355442768) (lf 7453232287984164061210) (lf 193520355442768) (lf 193520355442768)) (lf 3424613)) (node (node (lf 12416376969) (lf 9150422824656682041388) (lf 12416376969) (lf 12416376969)) (node (lf 12886466718) (lf 7453115184498247565320) (lf 12886466718) (lf 12886466718)) (node (lf 2007251) (lf 8191210143922015158310) (lf 2007251) (lf 2007251)) (lf 85771236130844)) (node (node (lf 8117414157133615939732) (lf 1117012562409111606) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15638143173) (lf 8559982881516640485388) (lf 15638143173) (lf 15638143173)) (node (lf 3514795) (lf 8191246189211708604484) (lf 3514795) (lf 3514795)) (lf 116557292929078))) (node (node (node (lf 1368199) (lf 136349911810076) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 1103496267310956556) (lf 12550774955) (lf 12550774955)) (node (lf 8120901717) (lf 6272586621870053474326) (lf 8120901717) (lf 8120901717)) (lf 3506491)) (node (node (lf 14027071633) (lf 704566) (lf 14027071633) (lf 14027071633)) (node (lf 65425170161687) (lf 1103503965637296166) (lf 65425170161687) (lf 65425170161687)) (node (lf 59930162520101) (lf 7453376403172240179226) (lf 59930162520101) (lf 59930162520101)) (lf 3424633)) (node (node (lf 972878684649324680) (lf 102258474139700) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 869299194305118368) (lf 7453250292487068925960) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2007253) (lf 7453376411968333201450) (lf 2007253) (lf 2007253)) (lf 14630469643)) (node (node (lf 10805829783) (lf 102263037804602) (lf 10805829783) (lf 10805829783)) (node (lf 119860392116362) (lf 828755799320117260) (lf 119860392116362) (lf 119860392116362)) (lf 3244303) (lf 954865384644313146)))) (node (node (node (node (lf 548883) (lf 105562176995392) (lf 548883) (lf 548883)) (node (lf 12953329809) (lf 116556688965716) (lf 12953329809) (lf 12953329809)) (node (lf 663631) (lf 7969903243938975268876) (lf 663631) (lf 663631)) (lf 3375389)) (node (node (lf 1946296333) (lf 837755298369716252) (lf 1946296333) (lf 1946296333)) (node (lf 95119232770189) (lf 1103490770423824406) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410684874907) (lf 7453340372176197894166) (lf 120410684874907) (lf 120410684874907)) (lf 3342667)) (node (node (lf 29139004465171) (lf 12885934144) (lf 29139004465171) (lf 29139004465171)) (node (lf 855787295844221082) (lf 134704134553680) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16712016101) (lf 7969885240535582031904) (lf 16712016101) (lf 16712016101)) (lf 85770966892555)) (node (node (lf 120409073901723) (lf 136347495612468) (lf 120409073901723) (lf 120409073901723)) (node (lf 14295802051) (lf 5903624713299868942348) (lf 14295802051) (lf 14295802051)) (node (lf 136905775325369) (lf 909831590682116158) (lf 136905775325369) (lf 136905775325369)) (lf 981879282806915083))) (node (node (node (lf 1597587) (lf 9328967766) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 1117012562812010586) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734814781461) (lf 828750302298767380) (lf 46734814781461) (lf 46734814781461)) (lf 3227943)) (node (node (lf 385055) (lf 1116978477548617756) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 1103486373048336416) (lf 1450033) (lf 1450033)) (node (lf 8523604047) (lf 7010483408616565243930) (lf 8523604047) (lf 8523604047)) (lf 3391835)) (node (node (lf 10256777031044682629126) (lf 16643981414) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 69823350956087) (lf 1103503967784779846) (lf 69823350956087) (lf 69823350956087)) (node (lf 974947) (lf 8560181053094384680996) (lf 974947) (lf 974947)) (lf 954848892238331932)) (node (node (lf 103914654638235) (lf 105559961894966) (lf 103914654638235) (lf 103914654638235)) (node (lf 14027382981) (lf 7453160222693544607756) (lf 14027382981) (lf 14027382981)) (node (lf 14093884496544902398014) (lf 7453376422963449479230) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 119852807651339))) (node (node (node (lf 11074117765) (lf 136348502573176) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1103464381473275916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 52232775720983) (lf 7305766418486741418004) (lf 52232775720983) (lf 52232775720983)) (lf 3391797)) (node (node (lf 3288473609) (lf 12482723892) (lf 3288473609) (lf 3288473609)) (node (lf 3691405347) (lf 1103492970386636836) (lf 3691405347) (lf 3691405347)) (node (lf 1859683) (lf 7969759136447480545306) (lf 1859683) (lf 1859683)) (lf 3211625)) (node (node (lf 12416458901) (lf 8412580083304722071596) (lf 12416458901) (lf 12416458901)) (node (lf 175926223028272) (lf 7453151213295266594824) (lf 175926223028272) (lf 175926223028272)) (node (lf 2023603) (lf 7674755353052736733222) (lf 2023603) (lf 2023603)) (lf 425995)) (node (node (lf 1302559) (lf 7822284280641524072506) (lf 1302559) (lf 1302559)) (node (lf 14564335753) (lf 7010483400919983849484) (lf 14564335753) (lf 14564335753)) (node (lf 3211529) (lf 8560289158177139441734) (lf 3211529) (lf 3211529)) (lf 5771804683))) (node (node (node (lf 1188959098322862084) (lf 9150359765465805717532) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 1103472078591655956) (lf 26941055131685) (lf 26941055131685)) (node (lf 16711885013) (lf 7305631311597431685142) (lf 16711885013) (lf 16711885013)) (lf 3277119)) (node (node (lf 1543675923) (lf 16643981366) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 909820591472197674) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 59930162274341) (lf 7969903251635556663322) (lf 59930162274341) (lf 59930162274341)) (lf 3539321)) (node (node (lf 32437673631771) (lf 8456159284) (lf 32437673631771) (lf 32437673631771)) (node (lf 4765294659) (lf 909828288926007304) (lf 4765294659) (lf 4765294659)) (node (lf 8121147479) (lf 8560199070791429079082) (lf 8121147479) (lf 8121147479)) (lf 15301959780)) (node (node (lf 12819095707) (lf 1116994970625966138) (lf 12819095707) (lf 12819095707)) (node (lf 7315480645) (lf 7969759128750899150860) (lf 7315480645) (lf 7315480645)) (lf 3178773) (lf 981886979388424203)))) (node (node (node (node (lf 1138821) (lf 981901273039798283) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 1026937270118940756) (lf 2885984291) (lf 2885984291)) (node (lf 5839167571) (lf 7453160227091591118868) (lf 5839167571) (lf 5839167571)) (lf 3490077)) (node (node (lf 95118293082253) (lf 837755301054070812) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460010125) (lf 1103509462121775126) (lf 103915460010125) (lf 103915460010125)) (node (lf 990912328639266970) (lf 7969885235038023893014) (lf 990912328639266970) (lf 990912328639266970)) (lf 3490125)) (node (node (lf 10182836931262867980292) (lf 136353669906516) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953559227) (lf 1103489673596534846) (lf 12953559227) (lf 12953559227)) (node (lf 1859787) (lf 8191264183819008819232) (lf 1859787) (lf 1859787)) (lf 10469212171)) (node (node (lf 8043618171440365453450) (lf 119855223881780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14295801989) (lf 6493920523659648335884) (lf 14295801989) (lf 14295801989)) (node (lf 1040507) (lf 1044939579503476798) (lf 1040507) (lf 1040507)) (lf 94566456066059))) (node (node (node (lf 872488965) (lf 8456421387) (lf 872488965) (lf 872488965)) (node (lf 10773132750418740527108) (lf 1103464381204840456) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12544308434414017740820) (lf 7674566191972782178324) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3162411)) (node (node (lf 1187979) (lf 85770363519004) (lf 1187979) (lf 1187979)) (node (lf 1369129474381430800) (lf 1103492970118201376) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14967062686) (lf 7969714100451206758426) (lf 14967062686) (lf 14967062686)) (lf 3539291)) (node (node (lf 86871553228934) (lf 1026915279751774252) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576148511) (lf 1103500669920936016) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007699) (lf 8560289139485441769508) (lf 1007699) (lf 1007699)) (lf 981870486713761803)) (node (node (lf 121506572230797) (lf 1026937269984591926) (lf 121506572230797) (lf 121506572230797)) (node (lf 15638077639) (lf 6272586616372495335436) (lf 15638077639) (lf 15638077639)) (node (lf 3219847) (lf 7674755366246876266558) (lf 3219847) (lf 3219847)) (lf 136347495333899))) (node (node (node (lf 13221798021) (lf 10469425180) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 1103472078054785036) (lf 1400875) (lf 1400875)) (node (lf 52232641372183) (lf 7453376399873705295892) (lf 52232641372183) (lf 52232641372183)) (lf 3522869)) (node (node (lf 5436219409) (lf 14630469684) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 1103503965503078436) (lf 29140480991253) (lf 29140480991253)) (node (lf 6913024067) (lf 909828290133966874) (lf 6913024067) (lf 6913024067)) (lf 3359091)) (node (node (lf 14564139157) (lf 9150539918246993887276) (lf 14564139157) (lf 14564139157)) (node (lf 106115691389105) (lf 5903651732698609958920) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108019663920054450) (lf 8560262118987189125158) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1138742)) (node (node (lf 6375612447) (lf 864793389882146874) (lf 6375612447) (lf 6375612447)) (node (lf 972891882010476680) (lf 7969714092754625363980) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 3326217) (lf 8560289168072744091736) (lf 3326217) (lf 3326217)) (lf 125351036895243))) (node (node (node (lf 1122437) (lf 1026906483658752028) (lf 1122437) (lf 1122437)) (node (lf 59926403964965) (lf 1103490770289606676) (lf 59926403964965) (lf 59926403964965)) (node (lf 52232909905947) (lf 7453232285785140805654) (lf 52232909905947) (lf 52232909905947)) (lf 3408193)) (node (node (lf 5570224147) (lf 12482953274) (lf 5570224147) (lf 5570224147)) (node (lf 34638576050203) (lf 1103490772168654896) (lf 34638576050203) (lf 34638576050203)) (node (lf 107598678076773038304034852) (lf 6272631663363885400096) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3391869)) (node (node (lf 85231410240267290920763402) (lf 981890277923356724) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 8191210127429340741640) (lf 13356277955) (lf 13356277955)) (node (lf 8523800631) (lf 7969849220534656024624) (lf 8523800631) (lf 8523800631)) (lf 16643981319)) (node (node (lf 14966841503) (lf 9150539929242110165056) (lf 14966841503) (lf 14966841503)) (node (lf 7315529741) (lf 7969786150348663422988) (lf 7315529741) (lf 7315529741)) (lf 3162391) (lf 102263037575179))))) (node (node (node (node (node (lf 155653) (lf 981890280943468608) (lf 155653) (lf 155653)) (node (lf 10625612834976808796176) (lf 9150566950839874437184) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5436465227) (lf 7305766414088694906892) (lf 5436465227) (lf 5436465227)) (lf 3326231)) (node (node (lf 352267) (lf 954848888547098652) (lf 352267) (lf 352267)) (node (lf 59926403915789) (lf 1103469879702585366) (lf 59926403915789) (lf 59926403915789)) (node (lf 12765696388194831515674) (lf 7453277321781414592534) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3457347)) (node (node (lf 12013707411) (lf 12483280954) (lf 12013707411) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 1103509463866605616) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1099005867796758692) (lf 909828290536620064) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3539325)) (node (node (lf 102815008792731) (lf 981901273039798324) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161633475) (lf 7674755336560062316552) (lf 14161633475) (lf 14161633475)) (node (lf 2039929) (lf 8191246178216592326704) (lf 2039929) (lf 2039929)) (lf 1032203))) (node (node (node (lf 1204359) (lf 116556688949259) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 1117012562409111638) (lf 11208532131) (lf 11208532131)) (node (lf 6107586627) (lf 7010456383720266088468) (lf 6107586627) (lf 6107586627)) (lf 3277089)) (node (node (lf 774704907479523466) (lf 9150449837458353291292) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 846773498580074636) (lf 1103490770692259866) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510666338460) (lf 8191264178321450680342) (lf 121510666338460) (lf 121510666338460)) (lf 3539285)) (node (node (lf 14295474325) (lf 1032278) (lf 14295474325) (lf 14295474325)) (node (lf 12684992669) (lf 1103500668712976446) (lf 12684992669) (lf 12684992669)) (node (lf 892973) (lf 7453250307880231714852) (lf 892973) (lf 892973)) (lf 85770967105564)) (node (node (lf 15944730714125) (lf 102260353220662) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630151012419) (lf 7453151215494289850380) (lf 56630151012419) (lf 56630151012419)) (node (lf 208915397509228) (lf 936859785516154954) (lf 208915397509228) (lf 208915397509228)) (lf 105557411659787))) (node (node (node (lf 2483134469) (lf 119855828156506) (lf 2483134469) (lf 2483134469)) (node (lf 125355869642914) (lf 1103490769484300296) (lf 125355869642914) (lf 125355869642914)) (node (lf 9003002018649834406036) (lf 7453250299084138692628) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3391789)) (node (node (lf 86871083401350) (lf 116559775957036) (lf 86871083401350) (lf 86871083401350)) (node (lf 105564995944592) (lf 1103473179177041956) (lf 105564995944592) (lf 105564995944592)) (node (lf 6376071201) (lf 7453223280784909303834) (lf 6376071201) (lf 6376071201)) (lf 3514795)) (node (node (lf 10805764233) (lf 1116987273641377836) (lf 10805764233) (lf 10805764233)) (node (lf 105565935583390) (lf 5460866824533992112136) (lf 105565935583390) (lf 105565935583390)) (node (lf 111830139851395718072385586) (lf 972878685722574886) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1116978478823964700)) (node (node (lf 121506572181645) (lf 136347495612470) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564335813) (lf 7453178237092054122508) (lf 14564335813) (lf 14564335813)) (node (lf 3293443) (lf 8191327250706466537534) (lf 3293443) (lf 3293443)) (lf 102258474139659))) (node (node (node (lf 581639) (lf 119857237147676) (lf 581639) (lf 581639)) (node (lf 10994520702001000833034) (lf 909804098395127820) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5973401685) (lf 8191264177221939052564) (lf 5973401685) (lf 5973401685)) (lf 3359035)) (node (node (lf 11879456905) (lf 12482723894) (lf 11879456905) (lf 11879456905)) (node (lf 34638307680279) (lf 909818392448942118) (lf 34638307680279) (lf 34638307680279)) (node (lf 1859779) (lf 7969849208440028119066) (lf 1859779) (lf 1859779)) (lf 3252619)) (node (node (lf 828750302433935496) (lf 1026915281496997932) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115557105825) (lf 7010510420318724866056) (lf 106115557105825) (lf 106115557105825)) (node (lf 958517) (lf 7453340383171314171946) (lf 958517) (lf 958517)) (lf 14228217940)) (node (node (lf 6375596055) (lf 954865384040333370) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 7010510422517748121612) (lf 1663051) (lf 1663051)) (lf 3293453) (lf 8456159243)))) (node (node (node (node (lf 286731) (lf 1116998269764829248) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 1026937269984608340) (lf 10805813393) (lf 10805813393)) (node (lf 6375989323) (lf 7453367388276404027404) (lf 6375989323) (lf 6375989323)) (lf 3277083)) (node (node (lf 1400971) (lf 85770363125788) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786243596) (lf 1103478675795738646) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510733373595) (lf 972878684648833046) (lf 121510733373595) (lf 121510733373595)) (lf 3293511)) (node (node (lf 12013756563) (lf 125357211287616) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 111063023394890) (lf 105015911276699) (lf 105015911276699)) (node (lf 66527500755045) (lf 8191210140623480274976) (lf 66527500755045) (lf 66527500755045)) (lf 3441023)) (node (node (lf 120409073885339) (lf 119852807929908) (lf 120409073885339) (lf 120409073885339)) (node (lf 6778560579) (lf 8560262102494514708488) (lf 6778560579) (lf 6778560579)) (node (lf 1693419988130267224) (lf 8191327243009885143088) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 954857684640038919))) (node (node (node (lf 1335435) (lf 125351037157387) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 8456552534) (lf 11476983971) (lf 11476983971)) (node (lf 14698569923) (lf 7969687075554907602964) (lf 14698569923) (lf 14698569923)) (lf 3309861)) (node (node (lf 385041) (lf 9150539909450900865052) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 1103472079396962336) (lf 3154468903) (lf 3154468903)) (node (lf 8523604059) (lf 6125039693076896153626) (lf 8523604059) (lf 8523604059)) (lf 3490135)) (node (node (lf 1237015) (lf 15301656676) (lf 1237015) (lf 1237015)) (node (lf 69823350956091) (lf 1103503967650562116) (lf 69823350956091) (lf 69823350956091)) (node (lf 15638077617) (lf 8560145024297365651492) (lf 15638077617) (lf 15638077617)) (lf 864776899422322716)) (node (node (lf 1279038238836817932) (lf 954868679756480566) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12027736546106338197510) (lf 8559955859918876213260) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16376365244) (lf 7305793463174249873470) (lf 16376365244) (lf 16376365244)) (lf 9060401204))) (node (node (node (lf 9463472261) (lf 1117018059967332363) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 1103500665089097736) (lf 56628540203047) (lf 56628540203047)) (node (lf 48934106587207) (lf 909828289731313684) (lf 48934106587207) (lf 48934106587207)) (lf 3244337)) (node (node (lf 3288473613) (lf 136350985551916) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 1103489671851704356) (lf 3557187619) (lf 3557187619)) (node (lf 193520355442720) (lf 6494019610548032061466) (lf 193520355442720) (lf 193520355442720)) (lf 3457381)) (node (node (lf 14563860617) (lf 837764097147093036) (lf 14563860617) (lf 14563860617)) (node (lf 12819316894) (lf 7969624018563054534664) (lf 12819316894) (lf 12819316894)) (node (lf 2007219) (lf 7453376409769309945894) (lf 2007219) (lf 2007219)) (lf 11543085067)) (node (node (lf 8117414157133615939724) (lf 125352782102582) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14564237449) (lf 6125039685380314759180) (lf 14564237449) (lf 14564237449)) (node (lf 3547567) (lf 8191264204709729747014) (lf 3547567) (lf 3547567)) (lf 116553870131211))) (node (node (node (lf 1630343) (lf 10470015004) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 972854493581082636) (lf 12550758563) (lf 12550758563)) (node (lf 1549304248486510676) (lf 7010456384819777716246) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3522875)) (node (node (lf 14027202705) (lf 14630469686) (lf 14027202705) (lf 14027202705)) (node (lf 65424633159703) (lf 134702523826218) (lf 65424633159703) (lf 65424633159703)) (node (lf 59930430971973) (lf 7969885237237047148570) (lf 59930430971973) (lf 59930430971973)) (lf 3449251)) (node (node (lf 972878685320429704) (lf 119852807667764) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 869299194305052832) (lf 7010555456314998652936) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 2023543) (lf 7674755355251759988778) (lf 2023543) (lf 2023543)) (lf 14630871130)) (node (node (lf 12819112095) (lf 8412697184591615311930) (lf 12819112095) (lf 12819112095)) (node (lf 5436432453) (lf 7010528436916257636364) (lf 5436432453) (lf 5436432453)) (lf 3260687) (lf 954865381221548043)))) (node (node (node (node (lf 548899) (lf 105561572507659) (lf 548899) (lf 548899)) (node (lf 864779649745649808) (lf 8412697198885266473044) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 663569) (lf 8191264172823892541452) (lf 663569) (lf 663569)) (lf 3391773)) (node (node (lf 3020136461) (lf 8043618171436002656284) (lf 3020136461) (lf 3020136461)) (node (lf 103915728511141) (lf 1103496267982045206) (lf 103915728511141) (lf 103915728511141)) (node (lf 999920078253867210) (lf 7969849206241004863510) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391821)) (node (node (lf 46732801122323) (lf 14227783764) (lf 46732801122323) (lf 46732801122323)) (node (lf 855787295844155546) (lf 134704671424600) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1908965) (lf 8191246169420499304480) (lf 1908965) (lf 1908965)) (lf 1105931)) (node (node (lf 120409073868947) (lf 8456421428) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369543875) (lf 6051198665889813790732) (lf 15369543875) (lf 15369543875)) (node (lf 1121531563521933528) (lf 936853188446388286) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 1026915279751708683))) (node (node (node (lf 1597603) (lf 136348502523990) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 136347898544230) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933972254741) (lf 7010483405318030360596) (lf 48933972254741) (lf 48933972254741)) (lf 3260711)) (node (node (lf 647199) (lf 85770363387932) (lf 647199) (lf 647199)) (node (lf 35737416605713) (lf 1103489671583268896) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232909938767) (lf 7305631313796454940698) (lf 52232909938767) (lf 52232909938767)) (lf 3440987)) (node (node (lf 10256777044239291965446) (lf 1032294) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 69823350956079) (lf 1103509465343000646) (lf 69823350956079) (lf 69823350956079)) (node (lf 974931) (lf 8560199067492894195748) (lf 974931) (lf 974931)) (lf 85770967367708)) (node (node (lf 121506840682651) (lf 1116998268757737526) (lf 121506840682651) (lf 121506840682651)) (node (lf 14564253893) (lf 7969669056758351577100) (lf 14564253893) (lf 14564253893)) (node (lf 3162371) (lf 7969885257028256448574) (lf 3162371) (lf 3162371)) (lf 119856096297012))) (node (node (node (lf 13221601413) (lf 136347898544139) (lf 13221601413) (lf 13221601413)) (node (lf 11208507526) (lf 1103466580496564236) (lf 11208507526) (lf 11208507526)) (node (lf 48934106488855) (lf 7453340371076686266388) (lf 48934106488855) (lf 48934106488855)) (lf 3424565)) (node (node (lf 5435957257) (lf 12885426228) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 909817292937314340) (lf 12550824099) (lf 12550824099)) (node (lf 6913040483) (lf 8191120065332397817882) (lf 6913040483) (lf 6913040483)) (lf 3342697)) (node (node (lf 14563942549) (lf 9150449846254446313516) (lf 14563942549) (lf 14563942549)) (node (lf 175926223028256) (lf 7305586267904576503816) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859795) (lf 7969903258232626429990) (lf 1859795) (lf 1859795)) (lf 1138740)) (node (node (lf 2214846491) (lf 864793388808405050) (lf 2214846491) (lf 2214846491)) (node (lf 15638077577) (lf 7305631306099873546252) (lf 15638077577) (lf 15638077577)) (node (lf 3227913) (lf 7969930299621600002122) (lf 3227913) (lf 3227913)) (lf 9328836662))) (node (node (node (lf 1188959098322862084) (lf 774704906270769180) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131661) (lf 1103478675661520916) (lf 26941055131661) (lf 26941055131661)) (node (lf 2040025) (lf 7453205264187376533526) (lf 2040025) (lf 2040025)) (lf 3309887)) (node (node (lf 1812111379) (lf 1032246) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 1103496269324222506) (lf 16711688377) (lf 16711688377)) (node (lf 107598678076773038304280644) (lf 8191264180520473935898) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3187075)) (node (node (lf 50031738724379) (lf 1116994970222805044) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 7305766411889671651336) (lf 5033730115) (lf 5033730115)) (node (lf 8121147447) (lf 855785096081817648) (lf 8121147447) (lf 8121147447)) (lf 1106022)) (node (node (lf 14966579355) (lf 954868679890862144) (lf 14966579355) (lf 14966579355)) (node (lf 5033730061) (lf 8191120057635816423436) (lf 5033730061) (lf 5033730061)) (lf 3195157) (lf 1026922976333217803)))) (node (node (node (node (lf 1204357) (lf 1026937269984591883) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 1026937271729553492) (lf 2886000675) (lf 2886000675)) (node (lf 6107603027) (lf 8191029990041315360788) (lf 6107603027) (lf 6107603027)) (lf 3522845)) (node (node (lf 95118293049477) (lf 7822284264148849655836) (lf 95118293049477) (lf 95118293049477)) (node (lf 846773498580123812) (lf 1103472078994309146) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 999919527894007962) (lf 8191246163922941165590) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375445)) (node (node (lf 10182981046450943836164) (lf 14228111444) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685107373) (lf 1103490773108179006) (lf 12685107373) (lf 12685107373)) (node (lf 1663147) (lf 8560199065293870940192) (lf 1663147) (lf 1663147)) (lf 10470121500)) (node (node (lf 8043618172539877081226) (lf 1117018059967332404) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15369543813) (lf 828743704692031500) (lf 15369543813) (lf 15369543813)) (node (lf 1007707) (lf 909834889216999492) (lf 1007707) (lf 1007707)) (lf 9060139060))) (node (node (node (lf 1409359877) (lf 9329164374) (lf 1409359877) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 1103469878763061256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12544308436063486509076) (lf 7969714097152671875092) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3195179)) (node (node (lf 1187975) (lf 1116978477951549468) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 909815093914058784) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967062686) (lf 6125057707475405668378) (lf 14967062686) (lf 14967062686)) (lf 3318163)) (node (node (lf 10805764245) (lf 1116987273641361452) (lf 10805764245) (lf 10805764245)) (node (lf 69823216705591) (lf 1103503968455868496) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007667) (lf 7453250308979743342630) (lf 1007667) (lf 1007667)) (lf 1026906483658555403)) (node (node (lf 88521223348365) (lf 1117009263874179126) (lf 88521223348365) (lf 88521223348365)) (node (lf 14027382921) (lf 6493947545257412608012) (lf 14027382921) (lf 14027382921)) (node (lf 3227907) (lf 7969903271426765963326) (lf 3227907) (lf 3227907)) (lf 136348770959412))) (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (node (lf 32438747504683) (lf 134702523580428) (lf 32438747504683) (lf 32438747504683)) (node (lf 103367511432038939215151174) (lf 7969885233938512265236) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3359031)) (node (node (lf 9731940489) (lf 15301640244) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703204) (lf 1103509463061299236) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6913024035) (lf 972878684917268506) (lf 6913024035) (lf 6913024035)) (lf 3391859)) (node (node (lf 12416458889) (lf 954857687458938924) (lf 12416458889) (lf 12416458889)) (node (lf 106115691389089) (lf 7453178234893030866952) (lf 106115691389089) (lf 106115691389089)) (node (lf 2007157) (lf 7453277332776530870314) (lf 2007157) (lf 2007157)) (lf 12482723851)) (node (node (lf 2080595991) (lf 9150449853951027707962) (lf 2080595991) (lf 2080595991)) (node (lf 1044949476048404616) (lf 6272631652368769122316) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 3178765) (lf 125353654517814))) (node (node (node (lf 1187977) (lf 1116978477548339228) (lf 1187977) (lf 1187977)) (node (lf 59926403964941) (lf 1103496267847827476) (lf 59926403964941) (lf 59926403964941)) (node (lf 52232909840411) (lf 7969741119849947774998) (lf 52232909840411) (lf 52232909840411)) (lf 3440961)) (node (node (lf 3422773267) (lf 119859250413626) (lf 3422773267) (lf 3422773267)) (node (lf 32439015923739) (lf 909823889604427824) (lf 32439015923739) (lf 32439015923739)) (node (lf 128108474179749) (lf 7453223284083444187168) (lf 128108474179749) (lf 128108474179749)) (lf 3416479)) (node (node (lf 85232590831888008332066826) (lf 1026926274868150324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 8560145008904202862600) (lf 13624713411) (lf 13624713411)) (node (lf 7986798679) (lf 8560145030894435418160) (lf 7986798679) (lf 7986798679)) (lf 16644104312)) (node (node (lf 8191210140627843104918) (lf 954868682575216704) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1495254455284219972) (lf 855785093665898508) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 3211543) (lf 954868683179196480))))) (node (node (node (node (node (lf 286725) (lf 981890277923356683) (lf 286725) (lf 286725)) (node (lf 10805829789) (lf 1026926276613275712) (lf 10805829789) (lf 10805829789)) (node (lf 5436465223) (lf 7453340366678639755276) (lf 5436465223) (lf 5436465223)) (lf 3162395)) (node (node (lf 614411) (lf 85767678771228) (lf 614411) (lf 614411)) (node (lf 11068532859376786292772) (lf 1103472078725873686) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 122610379350219) (lf 8191147084731138834454) (lf 122610379350219) (lf 122610379350219)) (lf 3162439)) (node (node (lf 14161191059) (lf 116561118134336) (lf 14161191059) (lf 14161191059)) (node (lf 105016045559979) (lf 134702926594110) (lf 105016045559979) (lf 105016045559979)) (node (lf 57731273252903) (lf 7453340377673756033056) (lf 57731273252903) (lf 57731273252903)) (lf 3359103)) (node (node (lf 120407194837147) (lf 1026937269984591924) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 7969903241739952013320) (lf 15235375299) (lf 15235375299)) (node (lf 13872496543863466164312) (lf 7674755358550294872112) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1138814))) (node (node (node (lf 1335431) (lf 119855827861590) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 119855223881814) (lf 11476967587) (lf 11476967587)) (node (lf 14698586323) (lf 7305604288900155785236) (lf 14698586323) (lf 14698586323)) (lf 3293473)) (node (node (lf 774704907278172292) (lf 864776898818342940) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719403) (lf 909811794976522266) (lf 3288719403) (lf 3288719403)) (node (lf 1826911) (lf 8191327228716233981974) (lf 1826911) (lf 1826911)) (lf 3359063)) (node (node (lf 14295408773) (lf 125358956118106) (lf 14295408773) (lf 14295408773)) (node (lf 864795044787617948) (lf 1103503967247908926) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1908945) (lf 7010555471708161441828) (lf 1908945) (lf 1908945)) (lf 85765531074571)) (node (node (lf 18143888187405) (lf 1026922976333217846) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687883331) (lf 7674512144379207122956) (lf 56630687883331) (lf 56630687883331)) (node (lf 2007261) (lf 972888582535184458) (lf 2007261) (lf 2007261)) (lf 116557292929076))) (node (node (node (lf 4630618117) (lf 119855223881739) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 909801899371872264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9002984002601856041108) (lf 7969759133148945661972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3457325)) (node (node (lf 1187857) (lf 11543429164) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1103475378200330276) (lf 1466419) (lf 1466419)) (node (lf 6376005665) (lf 6272640667264605274138) (lf 6376005665) (lf 6376005665)) (lf 3375461)) (node (node (lf 12416458903) (lf 837764094462738476) (lf 12416458903) (lf 12416458903)) (node (lf 12886466746) (lf 5682227753418909384712) (lf 12886466746) (lf 12886466746)) (node (lf 2023669) (lf 7453340380972290916390) (lf 2023669) (lf 2023669)) (lf 85770967695388)) (node (node (lf 6936696433977169445004) (lf 8456421430) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15638077637) (lf 7674539165976971395084) (lf 15638077637) (lf 15638077637)) (node (lf 3318163) (lf 8560262132181328658494) (lf 3318163) (lf 3318163)) (lf 105562176487478))) (node (node (node (lf 1122439) (lf 125354795368476) (lf 1122439) (lf 1122439)) (node (lf 10994520702000933650442) (lf 1103492968776024076) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 66526426882133) (lf 8191327227616722354196) (lf 66526426882133) (lf 66526426882133)) (lf 3391803)) (node (node (lf 14026940553) (lf 12885426230) (lf 14026940553) (lf 14026940553)) (node (lf 30239992635415) (lf 1103496269055787046) (lf 30239992635415) (lf 30239992635415)) (node (lf 1859747) (lf 8191210137324945391642) (lf 1859747) (lf 1859747)) (lf 3375481)) (node (node (lf 972865490509791368) (lf 94566456541228) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115288670369) (lf 7453232278088559411208) (lf 106115288670369) (lf 106115288670369)) (node (lf 2040053) (lf 8560145027595900534826) (lf 2040053) (lf 2040053)) (lf 1106006)) (node (node (lf 6375858207) (lf 1026922976333447226) (lf 6375858207) (lf 6375858207)) (node (lf 12175256455500754599946) (lf 7453232280287582666764) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3162383) (lf 864793392096739386)))) (node (node (node (node (lf 548875) (lf 1116998268757737483) (lf 548875) (lf 548875)) (node (lf 12953329821) (lf 116555078352980) (lf 12953329821) (lf 12953329821)) (node (lf 6375989319) (lf 7453376395475658784780) (lf 6375989319) (lf 6375989319)) (lf 3293467)) (node (node (lf 1663115) (lf 7084387479601361141788) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 134702523662358) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610245066955) (lf 999900282413105174) (lf 122610245066955) (lf 122610245066955)) (lf 3342663)) (node (node (lf 7748434236364146507923) (lf 12885737536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 134703731900490) (lf 105015911211163) (lf 105015911211163)) (node (lf 1621361843598311524) (lf 8560145022098342395936) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3506559)) (node (node (lf 102815008776339) (lf 125351037157428) (lf 102815008776339) (lf 102815008776339)) (node (lf 6778691653) (lf 5534689831825006821388) (lf 6778691653) (lf 6778691653)) (node (lf 136905775456473) (lf 8560262124484747264048) (lf 136905775456473) (lf 136905775456473)) (lf 954857684640038923))) (node (node (node (lf 1597579) (lf 125353654517846) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 136347898544214) (lf 1351717) (lf 1351717)) (node (lf 14698569875) (lf 6125039689778361270292) (lf 14698569875) (lf 14698569875)) (lf 3162407)) (node (node (lf 647185) (lf 954848891365916700) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 1103478676466827296) (lf 4228243499) (lf 4228243499)) (node (lf 6376054863) (lf 6272613645666841002010) (lf 6376054863) (lf 6376054863)) (lf 3342681)) (node (node (lf 47832447049751) (lf 136354743648356) (lf 47832447049751) (lf 47832447049751)) (node (lf 35738356211759) (lf 1103509465208782916) (lf 35738356211759) (lf 35738356211759)) (node (lf 15570960560) (lf 7453367401470543560740) (lf 15570960560) (lf 15570960560)) (lf 864776894657298443)) (node (node (lf 1279039888305586188) (lf 105558888153142) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12027736550504384708614) (lf 5682272791614206427148) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1720444884832141406) (lf 7453367415764194721854) (lf 1720444884832141406) (lf 1720444884832141406)) (lf 5771788299))) (node (node (node (lf 11074084997) (lf 125352782102539) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 1103503963624030216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48934106587159) (lf 936849887495585812) (lf 48934106587159) (lf 48934106587159)) (lf 3309873)) (node (node (lf 5435957261) (lf 11543756844) (lf 5435957261) (lf 5435957261)) (node (lf 3557187603) (lf 1103490771363348516) (lf 3557187603) (lf 3557187603)) (node (lf 193520355377184) (lf 7010528444612839030810) (lf 193520355377184) (lf 193520355377184)) (lf 3506533)) (node (node (lf 14564139159) (lf 7822284272944942678060) (lf 14564139159) (lf 14564139159)) (node (lf 1581121) (lf 5682263782215928414216) (lf 1581121) (lf 1581121)) (node (lf 2023651) (lf 7969885243834116915238) (lf 2023651) (lf 2023651)) (lf 11543863340)) (node (node (lf 8117414155484147122316) (lf 8456552502) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15637979273) (lf 6272613637970259607564) (lf 15637979273) (lf 15637979273)) (node (lf 3383707) (lf 8191327255104513048646) (lf 3383707) (lf 3383707)) (lf 116557561364534))) (node (node (node (lf 1122313) (lf 8412490002516081475612) (lf 1122313) (lf 1122313)) (node (lf 837764100167843978) (lf 1103503963892465676) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16711885013) (lf 7453178242589612261398) (lf 16711885013) (lf 16711885013)) (lf 3162431)) (node (node (lf 7674638256168252833928) (lf 15301640246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578662) (lf 909820591069544490) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 59930430971941) (lf 8191246166121964421146) (lf 59930430971941) (lf 59930430971941)) (lf 3473785)) (node (node (lf 972878685320413320) (lf 125351036895284) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 869298094524989600) (lf 7453277314084833198088) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 8523817079) (lf 7969903260431649685546) (lf 8523817079) (lf 8523817079)) (lf 15301640199)) (node (node (lf 14966595743) (lf 1026922978078392378) (lf 14966595743) (lf 14966595743)) (node (lf 7315529803) (lf 7305676342096147333132) (lf 7315529803) (lf 7315529803)) (lf 3293455) (lf 102263641784378)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557292945492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 9150566961834990714964) (lf 1335331) (lf 1335331)) (node (lf 1712273) (lf 8560199054298754662412) (lf 1712273) (lf 1712273)) (lf 3440925)) (node (node (lf 80999653353768227677749252) (lf 8412553052910864777244) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 1103500666028621846) (lf 97318390243469) (lf 97318390243469)) (node (lf 999920078253867162) (lf 8191210135125922136086) (lf 999920078253867162) (lf 999920078253867162)) (lf 3440973)) (node (node (lf 29139004465157) (lf 125358553464916) (lf 29139004465157) (lf 29139004465157)) (node (lf 846779546229620890) (lf 134705074077790) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16712016101) (lf 7674755349754201849888) (lf 16712016101) (lf 16712016101)) (lf 102263641554955)) (node (node (lf 6862900449933387776138) (lf 1026940568519524404) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125908377182403) (lf 6124985642184786214924) (lf 125908377182403) (lf 125908377182403)) (node (lf 1121531563521802424) (lf 972881985465417790) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1026915282369413164))) (node (node (node (lf 7158066364012550996100) (lf 136347495612427) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528357404677) (lf 134700510175258) (lf 55528357404677) (lf 55528357404677)) (node (lf 12544308436063486623812) (lf 7305631310497920057364) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3309863)) (node (node (lf 647215) (lf 9150566931048665137180) (lf 647215) (lf 647215)) (node (lf 1369121227842879504) (lf 1103490771094913056) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 69825364451415) (lf 7453205266386399789082) (lf 69825364451415) (lf 69825364451415)) (lf 3473755)) (node (node (lf 84023517546408279781031942) (lf 16644030584) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956063) (lf 1103496271471706186) (lf 69823350956063) (lf 69823350956063)) (node (lf 974899) (lf 8191327236412815376420) (lf 974899) (lf 974899)) (lf 85767678558219)) (node (node (lf 86322065875085) (lf 116554004594742) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277897) (lf 6051225687487578062860) (lf 13356277897) (lf 13356277897)) (node (lf 3187075) (lf 8191246185913173721150) (lf 3187075) (lf 3187075)) (lf 125351036878859))) (node (node (node (lf 11074183301) (lf 94568469331996) (lf 11074183301) (lf 11074183301)) (node (lf 1368198) (lf 1103469879031496716) (lf 1368198) (lf 1368198)) (node (lf 52232641470487) (lf 7969849205141493235732) (lf 52232641470487) (lf 52232641470487)) (lf 3473717)) (node (node (lf 3288604689) (lf 14227767348) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 1103496268921569316) (lf 12550824083) (lf 12550824083)) (node (lf 6778806339) (lf 7453277323980437848090) (lf 6778806339) (lf 6778806339)) (lf 3285391)) (node (node (lf 12416360585) (lf 954857684774584364) (lf 12416360585) (lf 12416360585)) (node (lf 175926222913568) (lf 7453160220494521352200) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859763) (lf 8191264187117543702566) (lf 1859763) (lf 1859763)) (lf 1105974)) (node (node (lf 2214846487) (lf 8043645209526441345082) (lf 2214846487) (lf 2214846487)) (node (lf 15638143113) (lf 7453205258689818394636) (lf 15638143113) (lf 15638143113)) (node (lf 3260681) (lf 8191291228506517274698) (lf 3260681) (lf 3260681)) (lf 119852807667723))) (node (node (node (lf 145136138895364) (lf 954848888547082268) (lf 145136138895364) (lf 145136138895364)) (node (lf 59926672416811) (lf 134702523645972) (lf 59926672416811) (lf 59926672416811)) (node (lf 1794139) (lf 7453223278585886048278) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 5570207763) (lf 105565599039546) (lf 5570207763) (lf 5570207763)) (node (lf 16644571321) (lf 134702523875376) (lf 16644571321) (lf 16644571321)) (node (lf 107598678076773038304280612) (lf 8560199061995336056858) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3219847)) (node (node (lf 32437673615379) (lf 102263037575220) (lf 32437673615379) (lf 32437673615379)) (node (lf 5033746499) (lf 7453340364479616499720) (lf 5033746499) (lf 5033746499)) (node (lf 8523800679) (lf 909828291610361904) (lf 8523800679) (lf 8523800679)) (lf 835595)) (node (node (lf 12819095703) (lf 8043735284817523802176) (lf 12819095703) (lf 12819095703)) (node (lf 7315529797) (lf 7010555458514021908492) (lf 7315529797) (lf 7315529797)) (lf 3227925) (lf 1116994970222805003)))) (node (node (node (node (lf 1335429) (lf 1117009264881107028) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 116556689096788) (lf 3422871587) (lf 3422871587)) (node (lf 5704933443) (lf 6125012668180596998164) (lf 5704933443) (lf 5704933443)) (lf 3178785)) (node (node (lf 6346382602072256233604) (lf 864776896133988380) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 1103478676064174106) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14832853205) (lf 8560181045397803286550) (lf 14832853205) (lf 14832853205)) (lf 3391829)) (node (node (lf 10537312403) (lf 15301640278) (lf 10537312403) (lf 10537312403)) (node (lf 12685107357) (lf 909831586185822270) (lf 12685107357) (lf 12685107357)) (node (lf 15168258218) (lf 8191327234213792120864) (lf 15168258218) (lf 15168258218)) (lf 85770967089180)) (node (node (lf 1286173) (lf 125352782102580) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 7010429357724455305228) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1007675) (lf 909835988728627270) (lf 1007675) (lf 1007675)) (lf 3624304651))) (node (node (node (lf 2483101701) (lf 1026940568519524363) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 720650715424620552) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311307530437) (lf 7453223277486374420500) (lf 119311307530437) (lf 119311307530437)) (lf 3244331)) (node (node (lf 1302673) (lf 11543150636) (lf 1302673) (lf 1302673)) (node (lf 12953460909) (lf 1103496268653133856) (lf 12953460909) (lf 12953460909)) (node (lf 1826974) (lf 6272631660065350516762) (lf 1826974) (lf 1826974)) (lf 3408225)) (node (node (lf 10134659209) (lf 954857684640120876) (lf 10134659209) (lf 10134659209)) (node (lf 96111964126363120197550110) (lf 1103503968992739416) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 811091) (lf 7453277330577507614758) (lf 811091) (lf 811091)) (lf 1026906486276390940)) (node (node (lf 103914654638221) (lf 116556688949302) (lf 103914654638221) (lf 103914654638221)) (node (lf 15638143175) (lf 828747003226963980) (lf 15638143175) (lf 15638143175)) (node (lf 3252619) (lf 8560199081786545356862) (lf 3252619) (lf 3252619)) (lf 9060728884))) (node (node (node (lf 73735) (lf 105563585773596) (lf 73735) (lf 73735)) (node (lf 32438613270563) (lf 101164466003980) (lf 32438613270563) (lf 32438613270563)) (node (lf 103367511432038939215151126) (lf 8191246162823429537812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3408183)) (node (node (lf 10805715085) (lf 835636) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461703188) (lf 134702523793446) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1876195) (lf 999900282681540634) (lf 1876195) (lf 1876195)) (lf 3424627)) (node (node (lf 14563942537) (lf 1116987273641639980) (lf 14563942537) (lf 14563942537)) (node (lf 106115691323553) (lf 7453205256490795139080) (lf 106115691323553) (lf 106115691323553)) (node (lf 991349) (lf 855785095679164458) (lf 991349) (lf 991349)) (lf 12483387450)) (node (node (lf 4228112411) (lf 8043735281518988918842) (lf 4228112411) (lf 4228112411)) (node (lf 1044953874094915720) (lf 7010501415318493364236) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 3195149) (lf 136348502523958))) (node (node (node (lf 1138699) (lf 85770363109404) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 1103500665894404116) (lf 26941055082509) (lf 26941055082509)) (node (lf 12765696389844703002698) (lf 8191102048734865047574) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3506497)) (node (node (lf 5570256915) (lf 125356808634426) (lf 5570256915) (lf 5570256915)) (node (lf 11585104751532957909034) (lf 909823890007081008) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1099005867797004484) (lf 7453232291282698944544) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3441021)) (node (node (lf 85232590957989897477251082) (lf 1116998268757737524) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161584323) (lf 7453367386077380771848) (lf 14161584323) (lf 14161584323)) (node (lf 7986798647) (lf 7453367408067613327408) (lf 7986798647) (lf 7986798647)) (lf 16643981323)) (node (node (lf 1318945) (lf 1026926274868330560) (lf 1318945) (lf 1318945)) (node (lf 1495254455284219916) (lf 909828289194442764) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 3227927) (lf 954868679756480523))))))
set_option maxRecDepth 524288 in
private def p25075 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5c12980b91e870dc41d28f419b023cfe03683b09e770ac403180831e763cf617d821d04ce18fc37286331cb13cee15881df1e5b3cb464046719d0219c279cc4b501713cde6a38d7919c635945bb8c070552020c10e80d304ea3cd674182628c63332c66b8bc519a2018c158808104ea18c2799cec704cd3cc60f784be9e5f0c7418a4f2d96d6034c31b4ec79d8e1832795c08305620ba46428b5719022ecc06982fb043a09d474182669e53155c28f4f279a860ba464546938cee1a4a792c6f50c0d3c8e07981309e4300cc1cf4f1f83d6031278ec035073d3a9e75382668bdb17b405c4ee180c63b8278dc0ed0189223e4408333111d17e636b85f89e330d441024f17818a038407481d09e2b1a1c2e84f13833e0282788c2ad1cb13c3e04680c49e1b0b040624e7f817239fc0994f0583be020c7824efb80be3bea785c053014d3c2600380709e0f0ba431b4f0581f20ba474c4f0384ce00440bd4f019d3e18fa2dfc0d3081616fa77fc40500be0ddc1d64efd852e39ea77dc00900e517c62f880b89df3017c0994ef7865608122dfc05f0b7d3bd613b8dec8bcf179c05c424b8496094236ec6fd0dba1512779c32d11c93bc637285ff1da13bbe02f803f00e13bb615f836c9dd73a7c3264ee981a20aa431b4ee780be01040394ee581a6398e1a882ba8c6f017c74286bd0c6e093c00880071cc53a1602f85d90c063a12339c6d70ce53b8e13882c49dc303e40ee808505f60ba40bd8ed11dbf3a043054e69802e02e473485b89dbb1af4321467583be020c33a468f8cee1a3a33ac33f02f619d435e860e9db7014c1498ed9844e090a76bc5e9017139ae17d80b91cd605ea750cea104093b5615f82a09da7017c064809700e63a7c2f04ed181f204c2130c2fb04c13b3e21084a909013ad62af8eb49d9b0cb41a94ecb8e16199e37e86669d933a043114ec78dae1902762c6430d7a1792761c0e1052e0b12760c27105713afe04480e1052e3a3a75ec6eb0cf93aee2c48eb98b4a1ba437e86fa8b97172c3514eb79c16133275ac56f0b113ace38586b38dfa1aca71bce810c7d199671b86648dd71bb437545ef8bde02e2356c6ad0d8a1c3a34fc6fd0d3d3ac62b282cb05bd18c610e86311cb116ce2bc84b10b653abe16582dc9d5b14346f54eab85a20cf41804e5381be394a383c7090e0e3902754c0dd0b6d3a5e2b282cb1d2d3a9e05c8e690c793a9637a863a9d471b943194ea18c463a7e37285d49d3b018c7484e9b869e0aea74cc061017239fc09b4e9785ba388c1804e958e121992749c08901453a0e31e8e83056d3a4601e80708bbf1bdc2ef4e579cae0ada6f6c5450b4a37b436d4e5d8b9e16ca363c5451cba1b1a747c053013d3a360428063043a3a1c318c2630c6239f637b863c8d13018c74345c7819a09fc15b45b78112013404f40758c5e18dc2db85c70ba21a3403a45eb8bd602e22dfc0b90bce17ac2db85bf0ba21a2403ace7d00e93a2e37286889d13193c15b4e87843a0942742c071000a04c2741c6f70c95170e2e180b89d031b942ff4e7f8bfe1b942f545c38b8617b2327c5c70c9d39f600483ac9cf7014c1214e53811206f47294e798dea17ea2ddc0610b7539de030803f01a239d60388e55817239542e8425580d60952300c6d70c19170e2e18601026139ce04480a09cbf397c3174e7183ba04c2737c6f50c5d39b637b86088d0f1bd43434e6b8c1239a637b85e89ccf02fc16245bb81f202e42f485eb0b7616fc30485ff02fa12a40994e658c021b5c31a4e63826201c4730c5fb1cbf1bd42e845f58dee17d272ec7090db5396e2e38636849718dc05c85c70bdd0916122801f04950676045819c9cb30874127419d8212067272bc0b90c92395637a85e69ca7014404f4e51817e0d32727c06b044a0952726cde50b0d392e0108035048539262d885cf8e0e173c37cc6f90b49379e045819c8cc715bc6f345cd8b9a198a711ce230cc9391e2398e458ace0bd42cb45cb8b961bc2721c11102cd39062b786549c3b38743324e3f8dd2194e37e86529c7b0acc1a94e2b8b4a133c71586fa9c5b38b42664e3b98ce00da71cc57b0b6538de2e7867906a938d61aa82f11c6719e432ec7090cb938c623a8e189c5f132c716c69f1c571bf435f4e2984020d52713c1ff024a072a32ac59b0b65172632a83550b9219f2712c7071c471c243284e2185be37f62d28dfd0ca9162e2af858a8dbf1b7c2a246a18dda1a82358c6b10e12184a34ec69d1c3f1c243584e1d8e121b9a70dc0e9058938662b385190b29385e2e4866105e11a9e38486a69c2b185c709c6ed0ca9384616180c49c1f0c8c2d64e0d8996382e37586ed0d8113fe2b484fe9c1308a411383169c0f0e0c1f54e05863a0c5a337c6f50cdd380e19085ac800300240028001080e11541d581330d16380636b86009bff16943658dfd8dda1bfa633c2290456156a60ecc67183a115462f4dfb83de12ea6fcc4ad099d02f605e80c3042916662b3859887d7023c1f54df7811e0df41f54df58b4a0d4c37d86fd0cf537ce19285ac9be311fc6f7c5a50d6237b638486f89bd7157c2c484f70dd21b2637e86c89bd3169432386d90e01379e2c485b11bcb1b9c6f1c7090e0d37862af85750b15377e214842b006d09662cf82d106560bfa116c22d04b137762ce84a9084211fa2c3c55f0b0d) (q (ReplayFast.packedGroup 6 0x1512342c6e10a89171636d854486f31a141bc40178b8a005a2e0c5c1002d16f62de80168b7316e400b45b58b6a005a038c0d100be01c2738c2fb03be0abc19f4e5980c63c426bcc0f900c239c215cc1d5057118ee2b28eae8c5f167476745b38b3616ca053c089014d14062b4850084af01ac12b426f811a09ba2cac5670b2911162b58444827701a409d409f8112027a052c089014914162b485048a0715a4281444b8ad6112a223c56b088d110e2b58442889315ac22445978ace165a0ccc08b0331065e04581968337022c0cd422d80d608b20e4c067018902e605c81c91a8e35e47488d0719c635945918b1f1dca2ddc3038c550282364a303c0d703aa087404182a900c603d40d0803d1d3a174437a85b50c0e18bc31d8017057205f47438e5904c6136c21282fd0afe3bd2772c14b1b253a866dd83bd1b653a460a38d9280e33a84038464384e2090a2eac63f0dca175478c435196a606945a541c98172072466b8d3f1aba020c0ef82fb0562087413386430d7a183c6bb81471a060ae40a08c488573020c07a81a102f507260e480b90572334469e8b6b03be191c68083511d2231140a08d6089cb139401b4e9181a606847508e9c8c8f051c6b0463d8cae182636c86468573072405c8609057218f45ae8cb71e6a30a40a08cda8c7b087404282ab05f63a44133863d0dee192c79981411a0a3b945b94f3385563cca15cc2ab16ce332c67f80d303be0bec1a882b9188205046a14f3581a60aac74e85d50dca19347314e918556021410e82fb04ce18fc37285d500c603d431081a116be034c7484f3396a63b9461c42b983420ae41024609810a0aac0e480b90c1208740a3813d1e661b9431f826705f6336a799c5d516e63cb66268f1981a63a72778c3210539182605c81471a85072605c81c9029635da0e4c0b90c123bc478c41c7839216ac0e34f1982963582778c1451de13c4e78981a303422e92789cbd7034a30e2785c08505f6099c32186bd0bca188400280969de33bc4784c14b19b53bc610e82ab1de2188407a8f03829604fc6264ef1829604fc760cd0503423132310c08503be0bec799817a8c13052c6a142b9810a189431086d70dee19043048f02817302e415c8d471af2338c6b282a9010608743118d0701ae3b0460382750346098c32186bd0bca025c0218c551da3055c6c94ec199c6188c68380831d92035c7604ec9809a03740514ec1843a0aa479a462382ba364a15cc2b919ae34fc6ae8c8505cb020c17d82b1043a3b0215cc2e50c460ae46688c8117e203343198d0106a2068c0ef860d1d92081215cc2ab010a087415c8c6f1766077c17d80cd04ea099c32186bd0bca183c645815d18ea068c04b800502f50ae610e808505563bc47688bc5196e033413a835104c618f437b864b05713bc633a8ed1843a021415582fb1d83099c6a6c63f0bff1b942ff860c8c470aac69e8ccb18f62f9c04281df05f603e413a82650c861af4307817b0346069467f8151188117ee20785b79aa60ef46a642e585ca188c6688c8103be0374155860d0bf61bd430f86490c66340406b8351040a067c76085b68c6705746b046238c6631bc33a862301ae32da311c2e903c608741558675196e0d4431186e51da2336a311c08501ba188c31f820504c6067c13885b69da3018c2ff8f231d1f055c614467582ba336a319c21d010a018c15582fb04ce18fc31e86e50dee17fc31986210cea035c74782e91cb13a3e645815d18e919d60ef860d1916057463a8351040a06840ab8c1a8c1b077c03182e91da10b9669e8ccb18f6021417d81df05ca035c67f815f1aaa183406b8cff18f603e417d808501ba0aac1328e7b056a067c33a815d1e4d183607c80610c7e190c37286bd0bfe183c099818108a611dc6fd8d5685cb34f402680dd01123c4c63d80f900c2077c17d808502f6182c30486e50dee17fc3108ed11e4e057478c8cfe817302e41728d471af2338c6b28b7719263a3c30640a18112037c0504e8f81a60874154806316462c7c03c863181f2077404185d10dea17ec31d8ef904c609dc6f78ddc8147022413880a28c1b034c10e8083055218340cf8f35011209c41398f0b1a55183607c81dd0106018c0be860b0dca175403c42eb82a63152172c0b90c6234fc69e8b67199631ec155808505f6017c06981df01f23bc417582e50c1a060423b8e8f0972355a747c0f9010a2b84572847b0bd2099c13282231de939ee042808904ce099410d82711d1e348a2f4c63f0c7a1b9437b85ff0bd23ce4099460d85f60214155860d0dae19041338265042e086c1388e7b1a453bc60ef80d300be0bec1558ed10bf61bd42e8805f010a3a1435e86431e12099a318c2b10c623c9c1748c6f190a2d5c640808301a60bec10e82670c7e18f437286f70baa192c7788e6318e93bc606981531de13cae07a8c1a9de33a7460d4631856218c45ae8cd718de034c0f186368c630ac403180831e7a077c1588f2d1ab902e679b80b91e4e18c469f8d3d16ce332c5f382ab010a0bec069803b04ea099432186bd0bca025c0d181a519fe054c620463185d23cac63740b99e6e18c479b808303be02e469f8d3d16ce31ec5f382ab05f6017c13a82651de218fa05cc1df0106018c1588f3b16de35746428bf905f6087407c80c90076099c31f863d0dca1bdc2de86330bd2) (ReplayFast.packedGroup 6 0x67c5bfc11b16fe0472698c35d1a6137ee05182629a6307b410e82a715aa1744697cea504ce347617c834495ab034c03c45d59d5e34a475780df043a018c042815315a2175461f819f04e203d478c803d013e17442da802100aa34bc1b98f3f1a612b4610e8063054e02142ea8273187e2b4456a80f51e3200f42e885d31cde3a942da85f5049e1a2413384db023604742bf82fd16ff18ec20f86358b8a19422eac0d3043a0a9c78582630baa30fa0dfcb7f019a06fc5eb8b4b019a05745ff41bf96fe036c05580c704460a9c05c8089037e2d7c68b80671a3a1a2431a8e01018a07ec0fb8d1b18ea03e4099845307a6346268ec3d51a3a141c79d41bf818e088c0df8f4500a6028c05c8223037e02ac063821d054e098c31f8e8116e607b41ae8e7716a603d40a3816116ae2e1c099845308aa2e245c08dfb042a3cfc2508e969e8b08740318b6104e61b7c7a28e7716a53d161538b6104e6098c31f8e810156021407a804916e616f41b8814716ae04cc1d38f3f170106fe063804d037e07060de8e72837f013406380a3018e088c7a2815d037e3d1c0e08f4d961e16b27a3c04d1ce53d1610e82a704c618fc74080ab00c602140a2815f02ba31346458d291b4e03d4024813308aa16f46cf8f3586e23cfa5bfc223043a0a9c79a8b7f17ae2d7c13a82631dba17947a28bd71e263d1c61c4b7f843a018c15380851e9a2d2c13a86df04c618fc76e8e810bca3d3c09e8b5703ba03e409985ef07522e0479f837106f6005c0238b7e9e9f2d2c1a88f4716a53d360ae821d17fe3d2e13a8f229e93010c0d280969e8f010c04b4f4582ae341279ac223043a3cd45af80dd009a028c7914f3d8456147a79dc3bd1a213a0e10e82a704e63a0a79bc32303953cd61118f351e6d06fe02980df053606fc04f4f3781be3ccc138827316c2014c04f81bf038229242d64f359e6e3cd279ccdff09f13cde138804d01be3a4a79ac2231e670874791c2a71d053b4e0e181c50b593a162e880728e13038c73945e381f207542ee85e31e4a18940bd820505f217861a783448b6f387c255847e84473b4c67f80d7017216dc5b3822317ce09d40d1803b012e17842fdce9f00e5088e1118d4284bf07540d0803d00e1088e06b82a7065217ec6208051028231ec0ad8d55044601e41388ae515c21c2412f422383aa2b945708e8504463c462e88078844703e473c8ea50dca09941318581089e0bf411182ef0b9a1512318c0e31d25097e07c81d5054e1744792817d02f6097c3184f0b843600fc782c2631e0201ca2fdc05f01ae07545728ae1054e02140d080f5007a01cc2e885d30bb23c942f385f50c9e05f408e841d095611fc70f86f904ee0ada2dbced319fe02e42fd8be70346350c0ab81c70e3a01f42db4045808a086c762c0971d8a098a2fdccff011203746a185b781ae075415380850296058c63d8d5500c203e42fd85eb1d0204cc26484550b6d17ee0e481fb1aae10242fd4ed39da62f9c13a8e9d16ce00ec6a181531882069437b4ef98b4a0e06340835486ff0e041bf855a9d0b3a146bc8edd1c02098c2eb800700e539860398e611af13bd60df81c10b593b4e6a18e9d16ce034c05c8eaf1da639dc6204ed39a46014c06f8329028e31ec7698ee9833e39ca769c03d01ea077403985d10ba639e42fa81310266046c164858105ba0bbc767c65d0ca13abe0698eab854e09cc10d8e839d06098a74ec15d1a853a5e216849a8c5718ac31f4e91834a3972746c6fb0d86132a34dc14b19010ff61fe869b0df53a1e0a983509cef0144050c1bd0141398e72d85d900f1397607a86209c73054c6a14709833e029a2f4c1e50bd116ee0f085ba8e0b0abc785424b80c6092a381c59b1cb916fe04385be80eb019403a470183ae39da310c2af0c41098604282608dff0aac73146fd85623c1237bc0811da5198e2cd86628deb075c79146ed80da3c6a372c1d71df11b8e0eb8ee88dbf0ab474646d98b3e3a5a36bc59f1d551b5602b82428da3166c71c407780be01da039c05f00e501e602f807889071674241447f8b3a11fa27cc56109f105ee041817a849f018c1274263810a098a0bec08302f906060418180875f01941d743ad80ca0eb204bc081012d0eae03283aa82ff020c0bf425380c6094a128c06304a104de030813682670184099413580c204d2098c06102610b862b282e085bf159416f42e38aca0b8a21ec563087910ee2b1843a8873158c21c42dd8aca0b72133c08504cd0f9e04383e68b13157c2c445af8b3616ba17fc59f05fd12162ce84848903167424043058b3e0c12181c59f06050c062cf83008b1b157c2c644378ac610da2d8c59b0b610996042826489f7158427d44f58ac213d227bc56109ed1b2e37686de8d571bb435546618dda1982362c6ed0d951a5637e86e28d071bf434a46458dfa191230ac6fd0c2916f637285bc8c571b9431545f78dca17da2f3c6f50bcd16d637a85b48d031a0c340466d8d0619b232dc6830cb51876341861c8d871b1436146b98d8a1ae2351c6c50d451a6e362869a8c371b1430d43798db20de2366c6d90da11a6636c86988d7b1b6436645c58e12171233bc6770da91abe33b86ae8c5b1af431646258dae18922dcc6f70b7118a637b86288b4b1c142d246fb8e061692371c6fb0b491b8638085a48db71bfc2d245458dc6))) (q (ReplayFast.packedGroup 6 0x30360ab8ceb00863032607c37b043a0aa46798b4b181b052c5d9437b843a035c154806306f630446078157043a3d2c5d2804b07923032608c0f90106035c5a582750346318c1314c0f82ae08740ea8ceb0086012c6088c0d02c6304c00083b7181d33ae06b8f4b17490dee07c821d010607fc154806319e62d2c0ab8f1319d62e941e483d3077a30346098c0f086a0dea679c0d703462aa2675c21d01ae07fc1548f13155230440b184c918252aa613a8ec48dab088c05186d519a22f1410e8275019a3c8a36ac0b901421b54680461f83da0d2a111cccb044634f2051c0b919d6028c69f8cd71aba2dbc5548d0319e635fc6c345f38be6187c08d820505ba194c33d83529aff038c06881d5011236046bf8c851b1301a40fb80c49aff020c07c8d7e9b03038c156821d00723a4c1388f509aff0ab410e806300e6174473785e70b6a3d0c3444cf381a207546798c85029e3a0a679c0f9010633cc0208d7f1e220ab403185e7080e06fc6c04cf3855a087403180730ba2179c2da840706e23d02554cd5d1cee312401e8aa8957339941294aa986ba07b415686d980ee072669785d0814733ac05c80a31a7a2bc46688b6b0552020c06986d9188a01440a08c8103ba03e473b8d01155235b407181c5157234940e4809f15a3070c2d64ab980c60864777803f0ba2174c2dc8e791cde0dc40998251074e3cfc6b54aa98992056c6b74aa78bce3c4236cc0d319a2020c1548063065203d401e86d51a0207540d08f190ba2174c79285e70bea0ae40be811b023a0b2c17f841d095619ac35c847e8dab07b41ae834a853702fc1a441c9853616b20e2c0e3038a39ca051c6d501c63c1467580b9065236240518b5d0db2175461440a38daa038c6c48f0503922a9c02880e301452a9e568805301c62ae236accf3018e3c1410e8ceb01723b245538aa916ba3d6c6148eaf1e4633141388f3d0da93d6e10e82a706523c642e88e6f1d4a093c131826704ee0b441808e950df13b266798f050172072406380bf054e01e42fcc5d10bf21762679cf0519d602e41948d891d922d7467886d91852056c2648cf29d93362478281c9014601440298ad09b133c1410e82a719d602e419480a116ba32dc7578153028e33146148c6f1ea6014c01e8f1901e609c42e885d3013e3a942fa819f1b111b6610e82a7007a3c6475785d10ba633147378ea50bea014c127868904c6099c2bf82710db20b4404f8301033e19a408d866101e60bc2568ceaf15a2068461f4dd78ace16b26c4c2670db2046a675cdd719d634fc66b8d5d00c60874041815d1a06055c0b18c491b12068407a83c91afe0ef4025843506f63602675cdd719d633440ae8d0103aa055c0b1814b188a35bc64081a101ea35a61e483bd1ad235ac025843508aa04740998e790be533ae6eb82a71e0a08747ad815d196e055c0b1814b18523b246798c6f01e6098c0eb863f1d0204cc22a83bd19d53d6e03781c89e5b10d4025837a9e0b088c6654dd79bae361c0ae81631a063a0e2648d889baf375c6b6815d02c634042648d6e9baf375c6658cf1043a3b2406d8f229baf0a9c042804d01ba019c04480b904460284031821d01ae055c0b18dfb03aa190473e860118ca3b5a5c3c0a1170e088a051c0a301ae3cca5c3c21d009a028c06b8f228393028411180b90392375c06e80e3170a056c2648b869bb338241214dd78172088c05081c90bab035c02885d4970310242038b89170207ec5b0c06d0189189e06281fb1bad07260ea821d054e072406e8b53034203d479686268393035c10e8063054e02140e48b53034203d47418b6100a637ec631c1d50c8239f43008ed702fa11dc2558b8918b707ec25d41c981120874153804d0296058c6fd806701ae075403182a7010a18fc3208e7d1d02180476b8c6518b6068407a817d095607240fd8ca51bb204cc1de84551b99316e6318c1b01f204cc22a83bd18b531960ea8c65034203d40be84ab018a07ec6eb84c91bb13196630840918ca3a6e0fd80c48c4f02fc06b81d5068a0d3c10280bf054e189c30f85f98c9e3a6c697437b86e604742fc85c0837f0dec79f40a1844608740df80d301423c147a58bd69eb3054c5ff4f3b80e600ec5ff4d2f843a34ba782c0a1037e034c111821d054e3cec0a98bff04ea00ec7824f3b814206fc1118f3b043a018c042814702c23d4c13a8ba51766304c07a803d1e3207742e88e790b6a04cc1b884551eaf3cfc6074f53843a0a9c131863f1d3e2b5279dc21d054e2ffc62682751e323c041314ab981a617560518f32814302840df822301722ae46828eaf19fa014c069821d00c60a9c042814118ea3d4c1388e93017e3cec03c85d11d4a17541334f559e7e344279dc0f903ba01e42e88e791e4a179c0998f3b02f93d4e10e8f5184c63d3e31f8f459d3e01e279dc4b508ee130468d4f2d85f23a5e0bd8ec704cd34c617c817a957b014c7394ab9814206fc7578cfd00a62af455c8223043a018c1538085017230e407a8f19007a17442e98e6f1d4a16d42fa824f0d12098c13384db0afe09c417e8b7f0bab0be40cf8e51013d02860df82230172175402980a11a623a5c72d85d91e593a5e69885d500a63abc06f821d054e093c344857f043a018c1538085161a2c4462680f51e3200f42e885d30b6a3a942fa84db04c6099c13882fd013e) (q (ReplayFast.packedGroup 6 0x2bf604882ad043a06943378b7706a20bec133863f1d02183409e8b568cdf188c156821d05f6099c31f8e810c1a12ae0a281511835097605182ad043a0214031825d0cde099457e8b7716960bec770808904ce2d5c3208e7d00d2180476b817f09562e240fc80c495fb028c10e8afd01462f9c7728be719260ab410e8bf91b2531061eb816897f303e4683804d04ca058c6de8dfb0c7e3a04099845509923a825f3c21d0c423b8407a8b679e06306c0ab8c8a8cdf0974051821d0cde2ddc3108ee101ea2bfe5ab813d16a519be12e80a3043a19bc57ecc070c423b8407a8bb3027e2e92337c25d0146057433781bd15cb364c10e862101ea313212ec0a101460ab410e808500c62b94132825d16ee2d2c17d808904ce18fc73e8e811dae18345ab8069018a07e45c484090a562e1212ec2ad043a09740cf8f4695cb067c05182ad043a19bc5bb8b4b05f60224133863f1d0218345ab8ae180d23c7a337c0a3055a08743378c0705f6099c31f8e810c1a05145d9466f855a0874754827104c618fc740814502ba364c3068c8a8c1f077c0ee8c9284bb0974603426583be0754683425d9e260bec09f82671a9a2eca059c19f1d52027c5af805103422d4a051c0a1199634f40518b670c1e2f9c57e80b319fe09940ea80c900762b9457080730ba2174c79285df012e09f412e817b02fe1be429580ff1c3e354c263847e84cb028466580a316ce183c5f380b319fe0754064803b00be020c13280ed1aa601cc2e884130bcd09960508ccb01462d9c3078be70cde2bf4064826500762bfc2eec0c914c909961ad8d42816702846658d3d01462d9c3078be70cde2bf4064803b0bba099405980730ba2174c79285df012e09740bd80f9027a31ea132c0a11a7a028c3078be704ca19ba2eecccb16ce2bf4064803b188203d413280b317f201ca132cccb16ce2bf406481ed06be03a401d82c504e2025c2ee8ea51a3a09925fcc5d10ba63c942ef817b04ba025a57fc5d30bbe3b8c04b4afd8346069467f8e39188119be0518b670c1e2f9c064803b1a7a332c6a38afd199634f40518b670c1e2f9c064803b014201cc0d18cff01d206946208d4705f60abc2e88ea50cde099413882c5069e0d9c738813d1e4d2bf657f8e8495c70064739460f8142038404480a316ce332c69e8ae30c1e33fc0688afd1622351c5fc803f007a348c6208ed31d7d2fe606881d500e201cc1a785d11cf23c946c48c7b01f21b940bd817d09520be46ab8b8783f60d125b7c05f0bce3c2c255827b1be12c4657f85d100e60014003862095ff0bec1578f251d4a190c008826695fb03840cf81a118821b560288e728c1f183c6a1461f81c217e602985f88c1f187c0518b670142183c0de8c41007a1b54534c5d100ed1b5666580f506ce34f479286431a8e07b40a38c7b068a0774698464385f6077c0bd461f833e183e0508ccb1a7a028c3078d4706be187a307cb671d7e348c01f80e1055e0bec73d85e38c7e3a7c03b40a3999602840518e9d19fe350c5f380cb0346039469e860f1a8e0d6c162827102ae058c0a58c411aaa31ec02184c5012e355c0fd85e28c1f183c0ab8c408c1f069407a82af05f6077c748817b042e086c3078d231dba013c32182648bab0c9415140a38142332c69e8e9d19fe350c05185d51a8d0d0e1a180c48457147c11584df049118ae0fd8f1a8c0f013407285f9852e3a4a2f0c21b04c618ac11e42058bc208122f7c3730755175604481631aaa039403384c51d36355a051c2fb055e07540268157188203d40d08e97042e086c69182970485028605180a11aed12d6080813a80730ab436f868904e2396c04f85d9007201da050c0a301423582111c03b034601c205cc4df0a3d02860518cdb0446087415480b904ea098c76e80cd010a018c05180a103aa068c67985ef0daa011c2098d9d16e60f246d240b98146336c0518bff0142088c05180b9096a2dcc06b85d5017e01e406b82a90bf117562ea8b0d1622181c62644b581ba2e1a13bc13f1915028e05c8329014609dc69f8cd71aba2bf457f8bf9055a08745348d0303aa068c06584b516de00ec624c6d504fa01cc554c0cb0bae18946fa8204896b055c5fc8d3f055a335c68181a30196011462480431a7e0ab40ea821d01ea3a5c17e808300c60ca42f98e791e4a179c0be84b50266052c64244b588ee12d462d8d8a808b09e40224a699aba335c5fc815d16de29a40a98c4894d32bfc57e837a8dab00ec0648ec486f7069407a803b0192087404182ad00c601cc2e885d31cde3a942da85f51cb21a2413182670afe136c13c82fd16fd09de05180b904460aa436a80d704ee33445e2821d04ea098c31f8e9f06f62d74532c03b00e50dee1548cd1178a087474780d7034e010c554427786f609dc5f8803b03462bbc57981d501ae0ca403880730ba2174c79285df0bea025c14185a50cda29946228141190203e4371825902f5299607a82b902361a6e16582fe84ef0aa410e8277007633ca13bca6514d2181c5d281410552035c04181d5176603e434d804114d229947a9827718231b8434c84008d37087403180730ba239e473785e70b6a1b94344837107523d5a1bdc37b16d61a6c1bd8bf103462dac0ab8163188a303e6b780f903aa35a42648d6c981b05045d2437b843a0dec6078c0d16962d5c021814116a5) (ReplayFast.packedGroup 6 0x5dc15680790ba20874752826304e2099c2cf81c91a0a011c6268b0d0761011e0708046839301e42e882ad043a3a94131827101c20d6c1624177855a0d7c0f681c91dde05dc1bcc61f1a5105de777835f00e600f47618153187d03fe07f8ce302ee07640f18cb7067731bc0a38cda82ef011407f80a1014605dc6718bc500760ab410e8f4f1e0e01cc1338c6f0ba239bc72c832b19b6051c65b8071034e0dea0bbcce302ee076465b833b0ba23bbc0398cc5007a3afc0de8c2886770ab410e8e6f1d4a396419d826682ef338c0bb8cb719b60ab47838c6f043a0de41c585d10bae39bc75286251cb23bdc133438b80e600f41bdc14118510de607082ad033e3afc6628f0b04e2029217ec3610b5905de66d8ce3055a3c1c0a38c6e81ff011405180a101fe038407480ed02ee301c6838dbb1b262c8c58f837b099231540ad8dbc82ef0ab410e82fb04ce18fc3208e9f1d02180430682fd06f205dc0a085e517fd0de65328bb285fb3c4c0bb42eb85d6051c1d18bfe85d72ecc7488c1a84cb050468241778c86001403940ff808a028c156821d010a018c05082eb025a0e940ef8265163e2c8c07f8c07007601cc2e885d31cde3a942fa8e590d12099c131857f05fa05cc0bb8279027a16d46958c5506e2136c08e8431083e0e2c3428daf06f2016c1cf850709fa36fa07fc1df16462c7c13282ad043a021403180ff1ca6315407a803d00e617442e98e6f1d4a16d42fa8e590d12099c26d857f05fa05cc08e841f0a8a173417843a58142028c02282ad043a021403183a51e9e099c17d8c07007601cc2e885e7082614ac6dd43a58142028c02282eb09560ab407f83a51a0e2c8c58f83b1008e31521d8c2ad043a021403180f5007a06840398e970ba2174c17e8f251cde16d42fa817d1cb21a2426d84250afe2dbc5bf43a580d20ab410e808500c6394c62a80f5007a01cc2e88e6f0bce16d43448371074a0ec46d944ab855a087417d8f4f04cd0e8e7488c4c85d70ab410e82eb19260bec5888267033e18fc74f8eef00e631dc01d84aa85d7183c156821d056618dc1748b1f16460bac68383a3180e00ec0d18c4887470ab4307863705d203e41d185f91a550bae156860f0c6e0ba46c980f9074634ac5918b1f0bf2301c1bd82ea87470ab431b82e9043a0214031803f1dde174473c85e70b6a04cc1b883a31e7e36ca255cebf176503fe13882971e1634aa023c0511d25011605180a101fe01145ae84ab0be60394156821d010a018c02382c504e2098c73e8ed715c633d40fd8a4a95c710242958cf094970d147948e048be7075c2f4c675196d011e1ad8cda808b0ab410e8045017e039407080e916962d7c0d181d5008e2d5c5b981410b6e2d4c17c80f51d2d011e0ea82ad043a03e474b82f9068a0d6c5b94045855a08740228047009b2d5c5b981410b6e2d4c17c82670c82180415c814716bd011e5b980f9055a0874042806306b6011c5a5822b16be068c026422b9d0e291a023c35b01f20ab410e808500c6011c5af822b009b318c026422b808e2d7c04481dd14920ab410e808500c602cc0d0827105322d4c13180511cfa3b5c5c08205970a07142d64047948e067c023404d8be60b12023c1ed01122b8c0624045809a17a4023814b040a0ab40228d29009e08aa102c14b0bc9011e2f482ad043a018c52580470bca08140fd8c8b1a0a2bfc6d384c51b512bfe1568085078236a46cf840f0b7508162f48063043a0ab452580470bca011403380c51916006c01682ad043a03e474b82f91a523414121827104c6190431282048e0b137c27f45e583463412023c091010a0d6c0ab82c51e2609c41318e7d1dba3b5c2f280970086011c2098c59079231822f4c15d06be0ab410e8151058a09c41318edd0bca3d2462643a9834a0544626404d855a0874382804d07522f5c0ea813f1e262e9407a8e9705f22ffc2dbc1f706b60d121d4c1f70b6d0136156821d00c6292c0268bb317fe03e4042835b058a09c413181571e263a5c2f482f9170e3052026ca4b07522bfc645804d0112019c156821d010a018c06281fb1b5217a46fd4aff8752292c156821d016616dc13881fb04c618fc7408c8b01f204cc6828da908a606846d3815918990ea60448a4b055a0874042806306b6055c162816304e2098c7a3819f07521b7a2f4c6410c0203e42f4817c949707540ee8c748753019c06281fb075231d465184c519490ea673e8ed70c82180431f8e8100ce03e4099817d075217a46e68d1b077a3192523c1ed06be0ab410e81dd01f2347474b470583da05742db8bfe8be709c413145b780ce022406240ff81460ab410e808500c6028407f80e501d203b45ae8b7704ca2e1417d82671cfa104c76b40ff814603fc6718b5d04bb12ac33a8cb705d2097403186f50c06396c72c44ab9e1231ba12ecc2902ff055c66d40ff81460ab410e808500c6028412e84ab04ca188c2f98a4714962ddc17d86210e0a099c07f827d0c8239f43008ed70df216dc0bf45f385662bfc77282ad008a099410e8c9301f23a5c17e8ed1192603e4683826518aa364c02181630be636f473c813308aa36cc1de83b71b760fe46d74aff843a3a447708b668c470244156821d03463c4c5af8d0705f6099c31f8e810c1a04fc63a44ab843a2bf42558b771d223b8457f44ab8c4608747488ee10955)))) (q (q (ReplayFast.packedGroup 6 0x18341754039808a011c06a80d1015202ac05680c70146028402680cb1cee345c6828051038a2aec1ad81411d8631d467e80f9007e2b4401c40cb809a011402380d10146087405680cb1a0e0bec133863f1d0218341328c7481970874729827104c618fc7518e59027a054c7938d92809b011402380a30142013406880a9015602b406380cb1872341401e80f5043a00e40cf8e9705f216dc63a8a69043a018c73c8e6f0b6a04cc08d868880730d6c03b80390ba231d40fb8d2e8073087403180770072174473c85b50266046e1b883a71ea9032e05680ca81ff34bc2e880fe81970d7c0f68d2f0ba23b0c06580ff807a01da065cc3f007e01da026c045008e0344051821d015a01346838c3905f600f4065404d808a011c05680a301420134626803d01fe364a04bc3650b5901360a380ad01aa013404b803d01fe2c8408d8d2b027f3bd475f411b86ce02b4063811b00aa36bc09f84f11dc6178208dcb211dea046a09fc52d1b7d046e0638e7281ff087417d80cb8bc6099a04bcc5505ca306a026c21d1b760bec133863f1d02183465081471b49011e02280a30142011c5ae804d02fe19d465b80d919e209746718607198a30a40248cdb0c0e331405680c706b60f541e482c519ee33a413884f10bc101365e280cb0bd1011e02280a30142011c026809701fe2d2c0658b5f16e605041158b5681ff055c0a881c8812f013404b8b7300a205045ab80f906b6087405580ad018e3ba407f4097827e031c056809702ae02ac68280d91b4a055c02881c500ce0224315821d191636a407c811b0c7e098c1388ea903863d3208dce810266114c1e98da6812f06f47a3404d843a02b404b811b06a22d2c0658b5f148e013208dc11b02ee07265ff80cb1a0905de08d814517fe0ea45238c8a8237087405580ad06b6057478982ed01ea03fe74b82f9068d025e063809716a6046c07f8b73015a02ac07a821d1d2e0be41ad834682372dcc0f6835f028e2d5c0bb8a4681671b2c35a847e812f022406380970166341406c811b1b1205a208dc3d31b4902ce044835b02963b0c0b1821d015a031c162827104c618fc74080a90156018c05980d90a56019c6508dd501f204cc229862681673a0461c8c7501ea04cc61c8cfd1a32012422a85bd1e6a344204bc15d1e8e067c52381451915011e04b80470146011405680b316e605040e440b382ae364c7708276812f011c08880a3008a02b404b862301662d2c0ab8bfe816702840518045015a011c088809701662dcc0568111012e188c0cf813f023502ce06380b3053201440ab8a4916be036410240978cde09f45b940478146087402280ad008e025c14d82e715c90bb661c80cb17490b9e10e80a900c6052c0b182e718aa341c6de80f501b236ec1e483bd1b5e3cb46d942e7843a3b8479586208537028c02280ad008e2b94051821d008a02b4023815d012f2ddc72e8b52808f087414d804705f6099c31f8e810c1a025c07f814b1d810a6e0cf8afd04fa046c0a28b728237087408d81c884fb051c0ae81c9843a2ddc5ab82fb0c1a38dc133411b97fe3aa413882630c7e364c2ff8c8a81ff2d4c0d08b5e812f31d40d08c1a808f31540d08d06808b028c050804501fe011c04b8d60813f17ec305409786b60ca46688aef15e60acc08d8c45028232040ee80f9013e2fc401d80730ba2174c79285df04fa025c0bd852505f22aa41a281ed1a01027e6228141190203e40ee835b01062bbc579806301c23b0c0288d25043200fc7778e610ba2174c17682e71cf23c942da86290266108c04f817b02fa0be41a281fb0391027e0cf809f04e208ec11e82df09ae18d208dccd1007a01cc2e88f2502362fc40d2837b190239841738378823700f403985d30bea17447928cd101ea0d6c7618d250536046c16d837919020dee0a385b71a020be415c4379807a01cc2e88f251cf203d419481dd026605ec0be82ff0cd61ae46ee429b81c20d6c0cf81a11a0207b410a4047808a358402280a301fe011c050427d8346054c680425f80761bda111ce010bae01ca023ccd11aca077c1588f07190209f45f8803b00e6174c2ef829b012e149411180730ba617d42e88f250562077c7838c81056603d412f811b02f60cac143804685370694111427d9aca0ac466881df1e0e320413e8222850f08647778e5f049d09f615881df1e0e320413e80f5007a01cc2e88f251cde05ec12f832b049e085c10c8efd1a49097e0a3825f1a0109f60a38d010342088e0a08c4481ff01146688b6b01fe35820e4c4a91ae103fe0ab8c4502ba34040d0814b1902058c60740478c7618f414340458146028402280ff008e07245e2803b00e6174466d821d055a3a94131827106b6399c69741c9808e336c156835b1d86331477781c90ba2074c69741c9855a02140318eef0ba2179c6978ae303f633d20bbc19f0429011e02381d503a60ab410e817703922f5c01d80730ba23a9413382f9069907260e4817782ee011c1bc81d503a60ab477785d11a5e0d7c6824177808e07740ea81d3055a0d6c69785d11dde01cc01d803d02ee30345d9417786b63b0c63b814719f9011e023829b043a0ab47a7826302ee099c194859f05662ffc682822304fa2c346fa429b808e07260bb82ad06be07b469785d11e7505de10e82ad1e9e098c138826705f20d6c14d82c4808f) (q (ReplayFast.packedGroup 6 0x15cc3ea4779811e023405c476d9866308c0d18b9c82ff05fc5c2874e8e3b023c046871c8ecb0b7c3adc65b0de6162a38ec52101721e5a313c6bd0cad0d8616482de82ff05fc3af42798112022c2518125039d05fe17a878117f20224046808b162205fc13c871d06c22f1c5b78c1b0eda05d404a8bba86c31c741ae8c3102ea1db424f8b6f0eca0584610846b16fd0bee3ee833d10a109e65fc82f50f0200b4138808f0112006c046836106b602e412385290c4e0bec13c87558ee614343bc4279981609e4696462784e200b400d824704aa0224045875b0c4e09e45ff8cc28c4f2ebc5dc82e917810d9e31385a486c305fc2d580c106c20d8e1a6836c86c309c4044801b005a0d741b082fb17ba090c5ef436184e2006c0168afc82ff2fe417a8781003600b41b0836706ba1d546188bbd176e05fc1b14c31805a0954046808b18d6331c66782e90eb51d565888754984302240468c4317da069438e4bdd84f209cc5fb436386c616b23aac35d06ce00b412a8271011e022400d808d04861c743ad8bdd05f602e43aa8bde97c737f431d4bdd8112023404a8be317620ba45f6436185ea1e045888360979f1ba4329863a86c30d846234afd977a090c5db436181120234045836117ba2bf46108bbd8112022c13c827317792bf61ac871d02ea2f3c57e8bc697bb0d641b0871d04e2006c0168243176e05d45ee8bcf15fb0bec57e4bdf97be09d46934bcf96de306c3b647558eaa08d43b94bc7811a2f1c5e781a3034a30c25e7cbc7011202345cc81a1179d2f76044808d17ba068c67d4c47811e02342d685490a3d2c4619180890116083c0e381cd0222049425087ab1d62196c2cf855f18891eae2cf855f0f561ed42928b10988b14942d24c3f883a10e261cc439083a1f6260dc08f0116127c60d4c358cb21a8c3234c2988720b7c612c65b0d4930865dd827f19992ede044808d01162edc65f82751981306e213849a981f083c0e64be7803600b41214b85970a2f9a606c089011a0a8a5ffccbd05d231a25fcc0c1005604ea5f3c3210112006c046802d1c062f5e0bf82a297a71b8435e84f4978f0224046808b177632bc0d38c209713212419e87d8970f0a8c00d802d04912e162d58089011a3b525c0c59f0d292bf6044808b15e72bcc57e4b7f8112023417d8bf3034a311a5bbcc57034a3022579caf3186a06945e94b739c2e1c3257ecafd19652bfe32d8afe96df00ac00d812a96bb023c046852316b92dae1658e2096cf12b42404b5f99ca342c0d18c0896bb02e43ee4b578aea0b4416f8ecf05e12d4e107836a969711ac3e74b238aea0b441958e349643069c0d08bc6963f1b2c3864b1188d6107420fc41f0db52c36303843695ff1bcc2c44afd984a069c5e04af38342068c5cf4af1834a2f6a577ccd917fa06946254ae58aca194c34a828505c518c631883251ce52b8e07c86d895a30ac40f385ea955315dc2d84a6981d229960f680c4949703a40f780c494930a3c113826e8e0f1c1c3734a4787e20fb45d0411b82360eaa357c6af0bb51bde07580df174d1bb607980f917211b660308e7e8d6b07740bd8edf02651a3602d80368d0b07c4084813a8ceb07cc18783448cdf384c33e46478836119421c463d883618f2320c6c30e1d18f623285b3087218de350870c8c6b137c28984828c6713fc1c484368be7020429085f28c57109c22146278c3a06b2312c5671be5188e2ca854f0a01183e28983508c1b0b2432d82dc8c0f1a8c37d45ff89be144c27f45fb895a13322fcc49f084e11122fac69f0d9213d429f84368be70e3c20045e9884e11222f2c32d0605178e2b485ac8bc3137c2efc51509fd1736164833305e116de3348e131d6116d61358e048a8b119c212843889cb0c7c2d644d78a9a16b2255c4a1031a125a241c39909fd11be2568482884b1a8c378858a883f1a8421c43058a860c121d8c56f0b150ea6374858a874f138c2708036874b0c742d643a39d7a0d521c5c12508890dee08c81ac86f33a5430943658c2e1874375835f8b4a14c42c5435189be140219dc6f905963a5418242ed84d60c42175c2cb06090b9e2378e1885cb3ae42c5429b84ba185a14cc083010209f610081aa84ef18bc132c6b504bb1bac2c5422b883a1212102c0630d1a3a2c72d85eb001a09420e4c08901be03120e2c01d0485070e02a8e728383070c0ee81c08387070c63681e519cd070e0f181df03ce31c20e0c1e103be325a0bfc569049105de02080d300e504fe1d6811b9e2a01ca07fc1f10212065a065c1e305d204c2056c2ad043a3b12054c0551d25028e27384e48143128c2d64047810a0abc7354045810a0abc17d8ea6807302840518045018e02b401c804716d6034406a80c91a0235b45f880a919a22bc4065813f1a49032e622803d0112086406581ed0dda35ac07f852d1ae503fe28380771cbe0942065c2191aca01343238c80809b0ba43068e65049d011e01c80450156011c68080d91ada01340ab8d60809b34046688c4501ea06846b0814b1902058c6b48d6e808f18cc01cc045015602b406380a30142011c06880c9007232dc5e2804d185202a602881c0809b00f4026835f03da1b62026cce306760ba40798e591cca04c201cc045008e032406880ad0146028401c8bd71eb22e940268c0703da0d7c07f404d843a0bec133863f1d02) (ReplayFast.packedGroup 6 0x15844ce43a386560e8a682c3330745340e2af85650f7131fe2b98c7e869307cc1a44d0182220b7a67fc54305b933f62bd83330b6133ee10380c499ef05c40e74cf59c461a6a5b5c59f0aca2daa679c6a30d9d33c66f7822a873b0e1c1be84fe84cb15bc23582650739331e663870c99d738942d84ca18b161ba4329869f194133a611783890a05339e2e48360997f166c65f45c58d2a1b6c3748e130b8a1622672c201035d337e303843a97872f0c374439d883a0e7266dc3571d7a16222a2c41b0a89335e010824882df05bc0b64cd185d6388c31d47078e0e162a667c5b30c821332666c1190c8d151608c85730a89332e352865b06c10e8e1d18de0998f1bac75a4cc59c260b7a661c55f0ac62622660c1e9018932fe34a86e91d6932f62838c4c8a7f166c34a86e90a7d314623584651069313e37485869867313c61984c718a132ee0b483cd02c932de21e8c2505c532d610081a8996707a410a4ca59d9616c2642cc85098613245614ca386520db2650c4390a860b7a19dc59f06750d9e2b1811906cd32762cd856f05c9324e75c858c991711ac2328992990b2b042638b3e99030bdc58a4c7f88d20b921b2c55f06c9011e0ef8046808b077c02247ab8a1a1eaa419c0d510652b460318ad0809b0ac402647dd83c21f7235ac0f90d69098615782608dff035c37f46638abe198a623c1f5188d31ee19986d098ef07ec1a5463181c618c237ac0610de91c76292871c98eb125c2ac831698e3020c04282ea98df166c3704c6d8b3616744234c6b846a0a2a634c6eb0b110a266f4828898cb15442ca44b58062007412443af86e60eba0b7c4b502dd04fe07180a480eb04fc03a4bc980ae04aa5bbc52512b12bc65bb8ce4946b2f245788cba8afb15f42b985791469093e10c82b1049d318e06e8f4698b316ac62bc269054531562138496989b15bc72685ae98930d341a5831b062d311e24884bc988b215c433823510b1310e135829c9873148427a47ab8ae213543d58588986311ac234881698530b246f64c23855239d2610c41d086d306e2d78de50b15303e12185029793069c0d08bc88c5b18b411e45f783ca0c2622d8132823b04742fb860a8367030c01281b30612065a5ffc2e90dc52fae32d82e297c715cc2c54bdf8b1238fc16f4689855a1a225eec7071d692f5e13f8e568eb71d6c75845c58a6e0b7a10fc221043e17125eac68b1d1638042f5800b02652f1e1588f069787194c1714bc183ae2e3a5decbbd196a06945ea4bbd834e06845e14b5b8ade16ba5a8c32d1c812b8e0ee8ae2969f1ba45a4c65305b92d1e5a38b51168a068c5a74b47968e2d240d28b5a968f069c0d08b4689f708d429184fa827f0054003813e976f0b142974afd863e2bf25d7c321057e0dba5c5c41b086d1d5e5ae87569707189c16e4b6f9dd60ada3abcb6f05ea11d45c1806b1ab201a465380c30eae0ba41a58dc497072e0c034806d193a01ac63f85191956141c3ba4b8396de0bd4035806d0ece11546a880c30eae0ba41a58db696b301b4034806717162d6422a8b8297130ccc6a54b6f88ea2d745b74b7f9ab2115463f4b6f80d201b46d58da3191e11543b34b5d818612fa09bc2531cca04da5a9c3330da22d2e1a98b118d021c4257ec4a1031a072a428c4a10b59212624683ea907b16a45eb48338bae1a2c77d83aa80eb01d4128482f83ba077c71a482988d222c240cc4a308851f7623e81808f9f01ac12a802d01891eae37486c909e91ac635881aa8f2f0c6c2d647919e7e0f7a3afc5350a6e30a229fc56f0b0d10ce29f843309f11d3e29280950e971b8434c8402873b12b423f4395872a0e7401b4745803a3c8239cc33306a91cce2b28be288f31b6c70982dc807300e43af427b8d4e117a0bfc7bd02321d1201cc27b0f021f743a5873900721d2c0bf874f0182022c41484bb0f9d00e60bf87970e961eac399808f011a022c05c80390f221494168859f105220cc41784790afe1f8626a85611bd91d2e3a587dd864605fc060834d16a51d2e399817f0182022c3a784bb069a1f7466f8d99067a2e240ba874a8fbb12a425888488f9f05d466f47ab805a09523cbc73f0b2d1d3e39f817f0b2d1cfe060808f0116154425f849c8e6709ec0bf87e10e52165e23a85968e53023c046854f0a3d1c8e351843685f70c8c142c56b014109ee3a7808901160bec13d828506461e5a142c74f05f6157c2cf82850b4a196c3bc873f0e4608d431d4285811e023429180b90e7d09ee39487ab02fe1ca42ba855f0b3e0224046873308d61c8c2c586e90ca61a5431d828504f62faa3d5c2d10abe167c044808b0646083c0e681c7094204443d582df0cb63112394c55f0b3e02240458b5d0e520c8c3ee8b4b0f9e1bec351820f039a071c250811118711f76191808901161e5e2518c0e85f71d3c2af859f05f61e5c5ae87cf0df2306c70f87d902ea18bc3ea479785f61d3c2af859f0f2e148c34a86e90fba378423488188fbb1d3c2af859f0f2e148c34a86e90b4a19b41688c1b0fba0c040ba8de108d220a23eecc1b0fba05d45c447dd98362e2419e874f0abe167c3cb85230df2387c317883c8f2f15d42af859f011e023429286950dd2162c23480b9105d0bee3a7855f0b3e11ac3bc87970aea162c37486e70d2a378c291885105f616c23cbc46b0abe2d7434a86e90b16))) (q (q (ReplayFast.packedGroup 6 0x46a141c5a105062b9471e47238ac21c8a320c4cb0c821952303c5630c0d3d4e08c8eb09ea33854758466f8cde3b927a7c20109993d3625686d09e97022c047849a89c315442a9810e80470c7c060834b00450e5e270839709fd3d2619687029e8f138c11f85009e273c4c5054189806e06246844f43865a33ac31d4f2d85963cb27a0c5250db53cf612d869a9e77022c04683169e4f023c7934f3583f60c4a796c32d060131d605d82c492e70cac4b9418b831631d2795c4bf09313c4626f85011e223ca602d84fe9d0f155c1148e86838b00c40e24f2786fa00da791c0f302653c8615f82a49e3f0c8c2f14385870a0faa78dc31f0946178a512c4ad096228922e4c5c905b9363e0dd85ac9a43137c281447b8cce1b7423d8300998715946614b8d9a422e346c78ca90dc6356a2e6c57b0b992b8e22d8ae29e2727cc19589d09dcb0cb41aa4e259c4a18ea6cfc4df0a3e089c7894a1798fe367c50b4ecf9ad23b3c2e64187830e125a4dacee513693c2e47a89050656244a779cf0b1de6239a78cc9fb065a278a789c26f0a3d3c4626f851f1db21402785c333067a23da6f2c56f1bc9306e2b78c1a936b277419e89b486070cb432a8ecb06053c260c382070395211642284a910711fae3f584650fdd3c16411846510713c0e0c1811f040e071a77ec4a31bbe00dc09184449bcf07440e782071bcd3bee10381fc994b0cb465283028677159419d4ef7865a0ccc4d24ee9865a0bfa2c7c5910b1e04ec0b549ad93a60cf44d64ee586660cb44d54ee38cc21c32082c105020e156a762c4750b2933ee2b78ec4841b083467d44fd864a137c2b4851f09fa13fc1be885107d53b8619684b10fdd3b7e5e78eb49d233a4467e44fd864a13f4294829c89fb13f42f04ebd843a011263ac42f092d0d0e192826b06863af40c684a118ea31dc18a4ebd89be09ac28f83eb06fa177a701c3331d79331e6638b5a868715a4701826b09be147c04783eb005209ac1928edd06860c540c280c49c0712847014edd864a026c15e82a09dab107473f4ed38aa2110a768c0bf06953b263868cfc99ff196c67f4e7f9cfe1be2762c5790af627126d2cb110b6131fe20e8da49707128c22246ad8abe31fa27bcb8309ed117e356845e9d3b148c74e4eb98ac23ae2383c56f0e0d09762d9825d0e193b06234846b12ad09ee13d86e69d3b158411a86db0d8b1b1470982e305ba04442a08e9d089109de23482769d7f0e2472646cb859215ec3654ebd895a2d9c75986d09d7308d417245379c3e14da1d4c57507513abe612843a9d5b08d44674da7846a369a754c2c90b021b2a753c5191cb13a8629a84809d3b0e2427c4e9798f63a467128d689d1f049423984448cdf19bc16f4e8789fe3a1602d82429bcb162c6f285b084ef15cc13b4c9d8abe3272741c70b1ae539fe70f84809c5f38bc6104d738af235ca72cc4751cb139f602a81ce9cf70e5427f4e718d2a1c2c2d74e6f85923882735c3f709953836706858a8a6f107424042e586be196c16e853d0a6e0b925b3c41d16cd37c6164857505dd008e04580231a11370e2b78df09b8337044cd84a91329370625884ad1319324e2af8c929a130c4c18a808d1cc9130e2618dc309923432261c4c509863422685cd0b1b82131c6e24e6585aa0b5c01b4e61811602240e74e5f8b1615d42b989ae9c431594710435f8de60d7a72ec56f0ec9396617a85989c4f05c47134e53896211a46888b5a9c9b128c09284710895340620c85431a0110fe2a8843f0b292d2e5a585b09c8333f41998b4a9c7f04443b24c4d896211a46264d019a02112268cc4211a31362e2ce8d8a9c7b19ec1ab4e398402388c0d74d2d88ca34b2662ccc50a6214f43b24b499bd61ba42a08b48970714dc5c14bc38222118c5e1858c9c6f044471ac4730bf1388e2b286170c3a384c2d2853d05bd36a62918da89c2f108423f4d07895a341a6ffc3330b6536a611a8da89bfb08d44664cc58abe33126fdc55f05c937c62b885731459336e1008cda9bab155c1884dcd9d6e162a6ddc09504f9331669786db0a6e33126d9c471088936be10087389b5315943064da79c2635a26d2c42114211c8e29186948d9f1c8c3674d9f883628926cec2351185364e290838f1619362e20e8b0c87530b2436e83a89b0f0e3c2fa4d818402339a6bfc5190b3135de290869488f3159423c4d73896216ba6b8c523046a13542b88eac9adf0ca471e498388d2260a665cccb0c8d333e2588cce961b158c5864d259a4a37825a7cb4f0b1535b62bf85610a1a3aea69ec5711a79029e02980a69ad708d46b4c2c905b92fae5f585a49acb08d41714387806a00841c34d61812a10026aec31f031a125c2a585ac8c1b18342d24d57856610442974c119bd20a2a607c09518210e1e1c3837d181d355628a85009aa711ac6a8c1190ebd352e23488a89a8f080477c4d4386663be2650c46b0ebf1d7c6504ce78666339a69fc42f032a125a69ec50d0b1134c632c865b0d46169429d843a8f5714843d54d2f8aca0b92696c4b11c5a191a303c607087926e64dc8333143134ae702831103e60662694c2f702c9349e6ff84f69a4b0b245a74d239d620b7c16489a69a3b2f0c2c54d1b811e377c221844506fa048c01b4d19896e11fa68bc579096e1c0a688c6410995341e2588a2284bb15bc12e499d8abe) (ReplayFast.packedGroup 6 0x196c3788839018612fc75887f9063e2f8c42987571c8a163c1a584ab031a156418940278222030c25f806b00d2009400c8027019604ac0cf816f09622d643ab8c431ab2329c6d581531a3e03441278f7105622ffc1438d8d1a6e090c138829704be3062127c4b10e0e18f440f416f8196044402187ad102e05bc650867282df1d5c628875f1069032e3b380cb0b1e030c25f816f049e15e43ab81110fbe0d843288de30b5d09ee0368069191e36ac22a8da2849f05bc2bc8111018601b40358069004a11a46e78d59194e116413d829b033e066467c8d790c06396c383824f1a390a6e2bc846900d635640348ca700da373c22c827b02de04440618025024a066467c81dd01f235e42fe8e6d0eb605ea0b7c5790eae01ac3dc87b108d2108414d8d588197030c25f806d00d601a40b7875707f615e406587b908d2373c6ac8ca708b20a6e13d879c819718ac06587570b3604441cc884b0a42388416487de819715e4213849f092e05c408880c300da01ac034802508d2373c6ac8ca708b209ec1c5819f0536065c17c87650e0e0b3c15881e3019619c419f438b884e0e2c39243fb8eae109c08887ad106a0fec39a805d0bda0b2c72e43fb884e1eb424f84970222030c012819f032e0fec40082010c810fee2b5879682df044402184b10f5a05bc22e88350ade0fec3b2429b853632d222ec4b11c8e11743e846739c323d6a22ec4b1084e2004673820107161cd20b7c4b1084e030c25f849f092e05c408884c502de20043e8845d1c8e3d6a22ec5ed0e6a0d8470a81a887f712c416487d082df13142588427093e125c0b8862b02de0b2c1cc805d105632d42908e2282df19bc16f805d0cb2186c65a40438aa211743398c2908ba1d5c2c7855116ba19cc250849702e212ac7ab8043098a05bc2c283fb1e0a1fac36b86670cf63b92339c16f0086118c0348067017a059c0b7845d0eae3d5c02184c50b0a0fec088875119ce1e0a22ec0431eda1172320cce70fa117b6231838b186111760b7804308c601a4033845d017a0bdc0b6445d8086154422e88348b232c44772445d88c60e2c62140438bda010c2c887571a0615b4429859b0c8219cc40f841b08ba1aa4355869f0d2a1b047358b8a8c8316443ab804302de0fec06184bf0c82214c061806b0fbe0d2c5c446418bda030c25f85910eae010c429816f07f61ee438c856d00d2019c3ef834b06662d4c74b8b7b192e333c32082a9080e1c02339c16f008616442f68471018612fc3ab885307f6154403580691eb23564653881f108a1c3c3618f4f07161d022f6c0430b221d5c41a459182de010c1fd80c300da01ac7af883506963d5c4188839066611d46cb8db51a9216442838dc689e701b40348da108b632321fdc80d0eae204c2588800808705bc02187a30e3e129c2b6854f0aa20fec40087c71a4a08bc2c586e90d3e0b246928765022213cc7b187fc89e704645c5872d071212ac3f3859f0d5a13cc281880887f72014254880080871c7c021858e86832e2c7aa84d0808705bc021849f094202f42c28025003204ac1a040438e3e1e9c2b6816f00863d5c1648765022207fc2c2834180d2019c69440438e3e1e9c0b7804280bb1cd425587ee808715b42c586f30d020d5c37886c309a2036c02e83550556079c2048551094e1ba430a86670e26179c2e8849702e2019c1a080bd0e8e09f465a804307f601cc51f8d2e8683154425384ab0ada162c379868106aa0d5c15581e70812036c02e86e90c2a199c38985ed0ce6194c1a08d0506561fe21a0c551094e12ac15581e71dc20d0431d8eab05d51d1e3a384b10e691c4e14c87128f4f1c7c3d387be8f97154c2a884970b560c4a3d3c4b10f591c7e2b6858b0de21b0c6e68f4f1efe1ba434f816f0aa21f2c38f8e3f0e2e1e9a71fc58500d2019c7be86468f9715b47bf8dcd0aa205bc2c586f10d863d3c71f87cb0222161403480671ef51f2e2c586e90d3e191c3b282c90f9538fe034806708e20e2c05e872502ce0b2471f4dcd9efe05bc2b6855100d2019c3d187c7059237343fe8471071602f472187649b9b16142c586e90d3e01a403386471b9a04447bc4f7f82de15b42c586f10d86161403480670f5a1f4416487651efb04447bdc4cd1ef307fc6944f7790020ccc3e84f75831a3dce18f83128717128c1c54f7180d601a46ac82e9194d05be0b785850b053dbe0ba862e9edb11a43b34f6b8a520f727b4c11906c11c5e25181251b651c4e3898c7109561c5a7b3c2cb06013d9608c8111102e3d8e23885f89ec3106c22e427b8e0e0ba413d8be28a8f0c8c428416f8a8e05bc3be4f59883601b4035806900ce356465388450e161c3c34f86c3086e132c7aac38908220f6a422c56d0caa0ba43ef482782e21b5a0b7c47502dd163e42284b1095a209a0b7c0c300ce009400c8e5905ea05bc7aa858e8a8f1df43ab8b5d1ebe151c2a88839095a209c24f8f59092d3d7e25887829ebb0e642ef4f5b90a612c441a4f59818600943cb85ad0646065a7abc7d109621f8a6e6c46b1b993d56107812a9d1f0b4419582ee9c7b1a7c5c542ed863a0bb2621cc3108ca207a614c4a31d1d2f5618e8c42831712840c5462b893e18aa4cec56513392b962b28c288b8701842e1482f83aa20ba2ddc0830b7520ce0308bd48dcb075c791411b906638043728013000a)) (q (ReplayFast.packedGroup 6 0x50e0ea856b00e6090c2e88a731e4a0144095819f099205f456c80f902862a1a52ac2bf0a562afc41185a70b5215ac57f8a6b14b60a3c41084c714de0fb453383eb08ee124452a81cd03aa090c5e48a5095ff208c1388afe96230fd459b4aff95fe0fe456b4aff8ad6097c0cf81a717920fe453e4abf955a2afc76183f914ad28fe2b4856b003e3c7251ac5690b520b047868f0f01122e1a411c567057e0bdc51a8a3f0202040c5508569096a2b240188ab903f62c5c4118025005600c451f81010ad212d4564810315422ae45348ab101a22a3c07880331dde174473c85f71e7e2c2a56fc1dd1c02180409984a902f92ae65478b0704aa2b7c10c804c947f208c037854d0ace152c15f8a350272043c0f48d28946b00940158f0c9453159c64049c7938e1d42411c529104527f62b382f6938f159c2b5846508d2246a4dfc917125e119c48f482b80620952411c2bf1056208a425c4530ea120ae415803104aa0afc422884a90a72a4c59887410ea1212e2b382f71616141c56f484580663cfa415c0331e7e21142b484b51056212c0b18ac890570b04422884b0ad20f340b1814d02b220ac5848b17151e2c2c278845b1451212e29585690ad61d141ec4845857e20e62b382f7148120d60ad8a40906304e4087482b804a00ac2a6854b018a07e40fa810e9047159c17b8b18904300d4010883c903f1b64419801380260eaa40bce0503e60c423fece87048912f625e87fd0189204e4df89e5065627f2406c9eb138e0cac500480991aa367448648058a4a0a2a400c4871bed1ca63bc87288ff3378470e82588ce328d433847558ff2155c3f345d5811202342ea47298eaa1ca2339c67318f51ff6060808f01163caa3fcc31b1e7519de01d85110d4a19dc2ed47ef99c2141c664466f859619ba3c0c1a5179919065de86408e531e043948e308c7319dc31c47eb867a1c0a3f3c08f011a147a3f1c0c1097d1f7e046808b1e5d0656019826b05ae02e4702819507d51f46135831d17aa1f1e15187bf81c239ca3dcc32d1b4a3b92089c2cf02260b7a3d8c54d0b5202340448f3b054200e23d6c24904d20a823d3ceeb05751e8e2ba8aff1ad115062a082dc8f3b3c5410f47258a461c92363c6c709e91e0e78a80768efb118c6428abf098a132459e476787660eec597476589aa2f4a3afc0d51dcd05fe08885a70b52159c2b58e6102fe20823a8c5670ea211ac491475b882e14ba3abc5a70b523c5a3a8c56b12291d1e2d3854b1e9612ea3a0c45508a62cca39ac57b0b360cf4724472d81360a92050c56b064a0282392c23508b917d62fa8c4e8e3f07d479a471980be01840328b548e2715ac24f85ac8deb12b45ad445f883615e42d984b108ca117a1d4c4a3075117b602c844285ff0cf416882fe8b971bd42e585ec8c9b193415b444989461122380c5a90b4e072a37ac1a70bd91b060d381a117711aa650489db067a26ca352c0c900e516be2568de31c3e3a842d7467396221ce2320c641174518ce3198b968ce32ea461681a31879190661b81a3184d18ce60f81a3185d17b65e881a1177d172e0d28cb08b1f24bc6fe88e08a7f03e409944f788ee0662279c50700e9133e16883008987193c37f4383810a020c5dd424b8986342a102c3831e7d005610283ad001e005412542f380c2018c17944239d0216f42118f2288bb117429984f688bb2d242c444199716172c5f1425d88d209721fdcb1f0ca90f6e352869f0d021afc1ab8d5709a10ea66ef844287170fa424a434186423bb219fc2d104fa0cac3098e9506010a6e02d8f26850f15ec767427b8af62dcc368424f80be39d2121c03d01ea0684068809f813e05f2111c0e700ce3a6a10fc40b06ee0eaa0b7c1dd0265049624f8c54818712846eb405d986a3ac2021c5730eb5009e06886f5007a088a00cc019004e010c23187830962306a021c0270032118c3d68043022220e41d886e90ca60d843e840438032009c021883908c63ddc6f240438032009c3d6883908c6306c41c80c3097e163c2b7859b08c611c440b805d024a0ec43af86e91eca199c39a80430942083c79b412588321554418855f0fa2162c1d486e909aa1a7c319882a80bb142c2af853f0a421454415404382e21f4436b875f1eca0172013c01908ea1df200cc019018612fc036806b00d2009c2cd80430abe15bc09283b10dce378c0b784b10b66373c6ac8ca7183a3dc41588459197a03cc0f18131043e2ae20b7c043004e049400c80c3097e1eb460d858f0bf2205c1d886f30d021bc436186e90d3e01b4034806702ce07fc268875f08223d941ed87350712083c21b880108323b9402e4125804e010c2b7855f0b360064036806900ce11a461885f90b1e059c0ff8125073220ac2908e2b197e104428583e0824b0f7c1ed850b0822162470584ce8087009c02184b10eae1df2065c5211c55010e0218e191069009e00c804300d2019c0b381ff024a20e4036806708d22f8c37486f10d3e1b0c266858f0bf20d0441140198086009c3df80cb0031049670c8852819720e406581111c32214c2b9876505921f8a065c06d00d211a4429875702a6114c22880bd898a31ca00cc019004e20e4021806900ce032c23488531c8e049405e816c8197009c41c80c3097e13cc13d4019804e20e43df81110086009400c8f05104604ac32386a50d46) (ReplayFast.packedGroup 6 0x7845a24077800e0a5a026c68f00ee2eb40038b4504ae2e5c1e983bd07922ea45d18ba10a0e0ebc2288455009a2eaa057c3bd174501de00383d5168901360fc8b8e800f0a4412b8b97015e03445c981eb03d207b45c78b91173e0ba41f8804d1c02001c2eb8076815f02bc12b8b9703a620e45d18507002a0ac45cf89fd061105be12b8b9714aa2eac03c85d11d3e39e45688b9f03ee07cc5c78b9108a61bb40b7483984ae2e5c05783b31742010410d82a91071086e12b8b9700c6074c73a8083172207c40f9821a815f02bc52a8bab081e28d45d14a5584ae2e5c0e981f903f62e3c5e38b9e8437086c5cf4a4b85d22e7a523c51d174928d60578257172e074c5238b9f146a2eac0fc8bc7171d291e0fd8bab146b10343464a2981ae034c503cb93073e2d12184c1d303ee07cc0fd8b8f0dda0c245d543f183d607a41f8452d83ee07cc1f8c3f1171d00fe01f852c93fb38042eb807893f72ea44e6c4c9174d26d604185c2936308b40428b98907314ac5cd482381aa093a14bc297168904de40b8baa801b07dc09d400b83c60184174800b0bd63a64751801104a5002e005800d026d20861ad8c76902f07ec25f476d8a522eb23a3c06701ca0312380c1d90556179a157c085055e17aa354c407080b10145d1868d840a2e921bfc37f0d190536264814c8d4b0f3c5234643854e0aa45cc822d172d05360a68ba88447103c1118baa84a3141c12845cb84e60ada296ce4f17290fc66bc8b90875b2e6433a8b90873f05745ce433997520a5e0b18b9c8523149c5d642238816101c5d28ba7011e088a11dc0791689086e7838b8e840f2e3c5ce8147172607543428b9083c3052c5ce41bd88d627e20dbc5cb0ed906c635489f10656273a0c3c9cd140e0cac4f7417b82f626c419e89d882f70ccc19689a682b31aa4199832d1351050e4da8f12826b0c7440b412b93f6229408c897e81fb12840c3409f813e31841fa8ba6813f0fe41f68ba48053035c7554005800a00a407e8a3d025605840a38a4d14761d4422a8453148a293c036809e8257001452080fd8052159c15f82f7156203f40af8a2881fb0afc2b382f700522ac40a28a8f00ce1d442298b17013f07bc51a4029800a159c15f82f7107200a40ac8a290a56132458940298a560afc2b382f7013e297400288391626159c17b84c914520f34014409f857e159c17b8a77000a20e403382c105220a5c5768ac9010a086c4e38049145205341e983c1079a2a3c04f8b1316162c2403081d701e62c1c06c840706e60abc734409f82c6027c58984c7162d027e74d81fb0e8d01c612a80351e7d01be0a78a40808f075c22a813480530fe4584401f81e6170a002c567057e0bdc2b58823005201bc0238291000a153415f827115da086c53b801f033e06c41038e05154203d41a28b0704c23b1c321401f80de0b0415f801f03d6085200fc02900de001416082bf042a32cc0f68aa11572007c7394047837a011a037cab101a20014014829115da086c044803f05820acc13880730ba2174c7528f250c5208f411d809f033e01bc08881b7154209840ea807106a619ec3298eb105be03f40bd406f80de0594034870103e2031204fc1c3161213c42948b1880530afc01489fd14b900a601480050b5208bc15183f1013e0afc4fe409f8a3a2c3a014c5a9000a08bc15188230ad60afc1388029013e04ac02c81e10a5614740a141e18ad2159c2b58a6b14c614b453884f1122e24bc46e8d5310cd027e2b3819f04be0bdc52e4029805214ac53e40298ace0b0415f827105ee297412f819f034e06945588cb31541001604f8029000a0a3c41085690ad628fc208806f0a523cfc1ee414396222ca204fc029013e14ac535409f800a00ec14782711c9e14ac5738af5043a0ab41318f010d4900160a1802914b60afc138825f033e00142b4856b05820fc41fc8ad3159a0df41cf805914e606946598a9c805300a452a83ad052e0a445638085000a0b0404f819f036206f454e8a73007a03d4036808900be292c03981c915c229a456d85d103a62a1c56584091cf23c942f3817b067204c204fc02900da29541d6829705222b1c0428089000a017c411856b008e29cc01e809f003e292c12a81c915b62b1403981d308120ab472a409f858239ca014ca5508220eb4002806f058214a401483dc808f01440954029852e02242b4856b00aa011c569839f038600a40cf81b1037a292c54e8a7315b603d401e847d03c2027a023c0550ad215ac0234a55852e050a1d6c29701aa050e2958ad6800b0afc00280d101922ab47618a56800b050c29585690ad60afc0028ad716523b0c147805b10420e7a002c143104615ac1388005075a295455a8a6304be067c0d38bc914f1295614788210ad215ac51fc05b073d0eb62b58aad159a296c12f819f034e29cc1b8c059025500160a185690ad60a5c5668055000a011e1be839e800b050c14b8acd00aa0a445638aad00be208c2d3856b0a962b4c202837100e6001401e8a73025606dc0cf8a9d0936011c56584c718b62b6a1b8c5d10d0e132456c83b5147e2b3c1e58eff15ba141c12a8ac4828714ac15f8041157e295414b8ad700e6176c0a183ed15a5050e14b8ad710461a3c2638adb02860dc42948adc828711dc248814315390dc61f58e07006a0dc45678255080e0eb4533c5071589))))) (q (q (q (ReplayFast.packedGroup 6 0xac45cf82a917360d6c001834a800f009400a80070d521bda003c015000e00fc01280ef001200445c7403f802a009407686a9174d005601280c7009e2e6c01f834f0f4e005201fc03f00122e3c023804d03ca31dc5d54015804a031c00a404d809a0092027c03f173a0d6c0238009171e00940748b9303ae01360638007009e2d12023c08501060eb201fc025018e001c5a28009171e2e7c0f1803f178e2e5a01fc007168a00fc0048b8f173e078c0038b4500be00940638e7500122e3c5cf89b1172e0ba43ac4033844a0dfa015c46908d627d2012c025174600ac0238b97000601b47878b99055228a401985d90c9e0adc2e58271172a392c79f4033800e2d14058802a80130024001813a804b009405a8032804b011c5cb8025174e01340038b4500560aa45148074809b141c1484033804a2e9c0158047172e0aa40038b4514520a4428385bf174a14740198b98804b00ac0238b970552001c5a28a290006101c0128b99011a03140348b8f009a1c54027404d83c6019c5cf4025808e2e5c0038b4500560aa4203821d009a2e7c0318067171e3624045808f17222e941bb80250c7e1a44133817907cd019e004800314a207740f281d717222eac5c9808b018a06cc2d681b509120662031c047172e02142038007168a00ac1548a29009f017c553404d808e2e5c0428407000e2d1401582a91452017c55381e3040d00ae0158b9a808f000c3e7402b8eda002c01587290006141c5b08ba280571dd401540339cc61a22015c7290065005611d8007815e2e8c0038bad073e2e4c12b8b970a0e011c06380e501ce2e6c5d382a9080e00ac5e08014808f001c5d6872900ce00ce00180c4801f013c76c4007800e0f0c5d1400780662e6c32181e1171e0f545d3839f1726027c19c840703ae1154003800f103d00ce1e783d5174e0f0c3528047174900ae1cf814d1725001e0eb8455000d00965148f44802301dc5d5840f17460ee40968166801300cc4228ba300222e44004840f081600945d54009805600245c9402b809a0e7c5a2802b0d1e176c03c402b908a2e8c0158bab01aa00445c88033043e009605b8ba48013009402680d500c62e3c00480f103ae1b6206ac04d00c62e3c0158bab01aa075c7988b9281ab00940318b8f108a2e8c22a8ba900c200242f58e9f00f20a5a05bc49107d500ae0318b8f03ca21145d1845b001203c402686d9004b02140438a4717310046008882b172e018c5c781dd010621145d1800901e200940158003009a03140768ba7080e2e7457185c317560ba44108b9e8023018c5c7882b172e02dc1748b9f02e200cc00e80250056000c06a8063171e2e6c05b882b172e0ba45cf8817175628a40ee8009010601840848ed71cda03c4001834d0a3a0be4008410980c62e3c4158b97016e0ba45cf8171108a2e8c019801d004a00ac001840b174a147406ac34d1cca312205bcb9b10562e5c4228ba300c62e3c012802b000603545cf80b7080e088c06286f7168a1b8c5c940b7973628a405b40d5945220ac5cb80b7108a2e8c0318b8f004a00ac0018407018a2e9c07386f7168a2ffc5c940b780c62e3c04181dd01e200242e140b1945201e2057c39f077a0f044fd8b9280c7000c084810b00c62e7c0578ba50056009406280c717220024078834d06960be41a78e1117360aec3258e6d0fba04da057c51d1891018e0268109172220ac5cb80330162018c05b8ba480c700cc0578f3f174601340848b91010600240ef882b172e018c05885f10d260ddc00183e708ee1302057c04d02122e44041800903be20ac5cb8063006602c42f88693175603545d2847d07ce0ddc05740d5972202de031851d1d7a2e62058c0771756103c057cf3f174501de00184be809b00940158003018e0312004c03104aa0022008c7dd174900265cb82b1173e04dc5cb82ad173214745d282b1173e01341878b9105f20aa45cd800300561d1c5a2802514d22e4c05b80f108fa1f7430586111d3e1a4c1f38009002101365cb82a91736000c01582b1173e009406282ad173200c413782bd0689011e047841100061d1c7b5401181a201ca005c257172d001e41983aa8007001c5d38003008e1012001c007174e01dc5c98003173e07ec0264003800e2e9c04f800301aa2d1403b8b93001602bc5c7400b84ae2e5c0318007174e027c00581d3056217ac75182e904a600442e1400b800e2e9c04f80471746095c5cb808301622e440f881f303ea2e3c5cf8bab0016114c1e08ba881ab01dc5c98007174e027c52a804c80ef001c5d3809f04ae2e5c0e981eb03d207b403b8b8e813f035406c8a068007011c5d18003168a0edc5d0804717460814003809e8007000c12b8b97056209345cf89fd0a59000e08d8ba902de000c10d411b808e2e8c0e983b51742010412780870d19011e0038ba7008e2e3c0f58b93015f07e4026c4c71755011e0038ba7080e095c5cb81d3009a2e4c06c804708b62eac0fd81f500ef2e7c5c886ed05620ba44da4047800e2e9c0268b93080e036408d8b45008e0ce2026c007174e101c12b8b97073e07a40f781ed168a2e445d58b9f01aa116c37e4047800e2e9c2038257172e11540238b93073e07a40f68b4517222e7c06a86fc808f2734003c007168a0e7c5c980771752013430283af171e02bc12b8b97008e0c2452543af800e) (q (ReplayFast.packedGroup 6 0x142c1a84aff8a161c124f2c59f13c92bd62348a1290e314944384aed957a0a823d6c3291bc9138e28583970e5213fc2aa84e30f592b9e057824300d52b8e271812695a30cb468b4a4b8726292a566c78309392b2e2358916958f14342358918848f00d40108246958b08b4727829c957f24c42868934957312c448f4aa9817e12fa553c41701892a7671e870a813708340628a0701352a1e234891494fb12fc0fa849a8eeb0a743ba82a094f3001473345ed8bda111253bc56f095a3832539c59f0e450a36292828c94e311a448f4a6f8b36392221cc6ad123d0b8620d811905c210e2535c4b108d2306a534c11108910c0619e8f4d095a05d4180870a94cb10747578eb094c714842d24a5b895a1c0a52bc4a702e2049240fc4ad0ce503be23480ee8d631ac424240e1895238aa052c0e10149006600c881e8f4f00643d3478380321e0a3d6c0190f59015e00c8056824f0064093439580320e52352c0190d49090e00c8242878300641e040a38032028a0f6c01903d90a6e00c829a94ab006453243a780320e9a25ec01909791d5e00c8756875300641d4418980320622106c0190419294600c8f269497006477e4a478032399251ac0191a11107e00c841e945300647874a0780323c320e4c019039127f600c8e9a93f7006470840c58032031201bc019006d27d600c8dde81df12a407749cd88ca2c324dacb0d0a6a37ea4d8c38f075e14cc29a86cf187113d627a8c4e89af0c7426b49af84d6375400a438b80321e0c1c58036813f027c679804684cf106c13349738a42220a4b5c22f04450d661ac85ac92c7105473445e9893e17a2447c47707d52236192829c9107167436d47cf8f9e325a440c46901dd21ee29c84f8815702ac03948458836166c58643af8a420eba41cc46708311d96290876490671f3c64a482f84da0c5a02cc0591cf9135e26b85b48907120c16f853d0a86337a415c51308e6188a034c47100d1208616586530c761b7411784d30a01068e41081a5034630ea410c00303422f6219dc1750675207e0458cc086df16a41b7448f8102021c5e24385891e0e123f5c31d06211f7622a84531b091f3e3e7845b08a636d23e7cdb708aa37123d6c127088d1e9e2ad8783885e10b401b4107820e2f223bac05304911db62cd859f13e504ce4fe81328eb70c7413582a083bb114c0ee468d81a62dbc0bb464b8d1a192c44d47159d5a238a36fc2750dbd1bb620786ec854f021415385ea8e13120c16f46fd91e61bde23588e88ddb17bc02087828a0b02140408bee872b14542828f4707291b8e228845319211b66290852512c51b2e192886a8d53137c7ae466582223d8a29bc577095a1952131c26306a906a60ba81a91ea6131429b86508603199c35983010a861202301c32b0cca19ba2e2c5211115133e2af85c482d30bdc0b442d18aea0cac1688b5705be1944329865d1d2a19ec6f884cf06aa0d4c154882f01f2035c0998e890c05141628284fe835305d408c81a88a0b0e9c12085048d4b3d1c73d469392d6220408c89a28d2325dc44d811913c91a36447864b8c96229c19e88828d1325cc4bb466f8656133a325c32d06562232321c2011dc918fe6f18aa88c2308043dc460b90f608044be45f590ce354c48b41a99ea206a20c3c119030d172e2bb8f428b87068477242e1984a0b820c3c2010cdd05ee0bd81868b7f0cf42d9453f867a1b42296ca251465049e0908127006d13d62908d86848703ac53241d583aa090a23fc59b08fd130623882d88957101c2f7402f857e3bc2011c02f00450e0e0408382833b07c40ce40e381c6070a23dc59f08f512262cd8d4283130c7c0c442e58aca0b921afc55f06bd120e2b18d3088ff1594365447d8aca3aa221bc52318d5107e2518d1a8047006c011440586423c821fbc4a11e110fce2508d5c87e3037c0e143e78abe15944cc405780ae38ea0eec1dd0a7d09461548250819b03345eb43c183e63c3a1d7c38f08d617d20e7c6fb1b161ae40e7847e83c7078c15243ad88e63194614439f8cc20bba1bfc4b106110b0e161835b8a2a1d6a1a2c4b10fd503be75b8be2813701f404d80ee86730f8c0df83e0861f109c38b4309840219ca16cc1270736111a15ec39308850aee0ba8e7e856f157c65f42a39d1e1b7c12c406b864201aa0d4c11903510a3604a8de905190a5e18f80c28217042c16c42918a4a1a52147c1c5179109be21083ef07ee11fc34e8b8a84cf158c20f42639c660bba130c57504a7157c75d423b8b3e0b4436e4223979e0ec210fc46917c5086e2328046840f0cb42d941ed9c22001a0f1c7ad0489028e051851e8337065c0cd81f50929078628a8350801f0a3c00741cf87da0fcc74641b5839a01440e541b380ae014c0e7417d80be308a0bcc21d1a9a09820b7c6db0a7213d20a6c31d04d606541a18d2a826f0c84389411b80a21c22084cef7135d0356292852112c102de6fb851e816b09ac18e82a2816315946fa40af857e14ba04fc38f187101de29c8dea80d70afc1b4403380d600ca03ac525181d01b62928095182101a61cc84470aaa177a033c54f090500fe18f803e80c7356c1748ca8809f0bfc36b82631d8e05f2026c467008f106c1c78436807f12ac012c71f097d0056135851e80230c7c142400b8b3a158c76a40099c1e0b12003c32306d9000e0058b9d000e) (ReplayFast.packedGroup 6 0x225c10f83a30ff20cac37386f3040619743408e8f1e660d4a168c17b1c51098e37486f30ca6199c34085c2847b0e6c22541bd80a2078413e804315ea2b2c19d858b0dce378c0de8d51068a28346ff8a1c837b222c4588dff1171010e02881e104fa149445189ff12a606f400e89d912fa11a410f80430dd204443598f6f1ec6280a0dec05103c209f445189f9037a35444be42198b3614b20b9c55f111622e41298c9c81ab28644a182011b020c246828111095a118c2fc80d4822f0b4408b8201059215d419586031646098c2e481731e46086411e85fc868b354c4dd433b92de182c3c08d05133d0cc62af867b0cfa2d5434a42f385da35bc5ea427d80a2148413e850d10d2078456382db157e157c100848885b723d42cd86ad11d509f61988521067611741198239056e05bc1428389071e0e3408882db068a23d42ba82610b1216742cf86e70cba0bcc13e434590c2216c2f482610b3a219219dc0510662239c028885f0a421c94130833b1186167c483801d11ed0cc6290816f07120e3c46888d704c2167459488da84fb15d42c486f30d021ba432986150226336c14c8e29002e1704198832f0c9e18040c085c704f905be2af816f0a6614c45e9433b8a421c22180c59b0db50bee292886e850b133c298853d17bd094e2cd838081671674059420f8ac21b1a0e8c579068903ee03080fa838739840e841b1857e06c209fc13f071504de356898e80ab0b2416588e480a3014402a81e10bf62afc0f087350a1a157c364405583c217ec0288abf00aa0afc17d800704221eb202ac1e10bf61cd402a88ff10ce23bc1808137124d01560f085f504a5014602885fb064201540e182850c4d070e028805504a617ec15f802f17aa096c09a81370a420cec482413590da354c48e405580a2094c2fd81e1057e00bc2028bd504b602444f7805511720bec50e846b0b1a001c37483290cce1a6a02acd53143a04dc518817505d619a433586eb0c361ae42c68589035614d4262848080a3070c2fd80a1120201440e185fb04a600bc12d8eb50dd2199c2b7820f06820ca434d83ae80a301442fd802f04b6094c0e18eb50dd2199c0f0820f06820ca434d88fe80a3070c2fd81e116de083c1a083291a0e2f7200ec26b0fa20154028801d004217a417f8557026a16d217fc3eb0029070e15b852112023ad437886c30dd21acc3338653056e078412985fb080a00bc12d86d51a46070c2e285e9134e0bfc44b89ed13ce11a41f745c5935e354c44b82ff0b8926be4f082ff13751b5673b86d51ca20d02129c25311c524062fd8735857e2f52364c90111e2148439a425384a61b2446fc50d11bd1b26364825383c2237203bc077144a094a391ceb50dd2166c3914627935e247227dc62709f517ee0f085fb157e2d345a4859b16e6143446f8da911e12dce2cd8438969b232428688ca8bf707845a688cf12621c9447143ef94ee17ec1f781a108dd001e107800696df06341f98547094e15345ee83291ee504fe045808f09310296052813f0a5d02de26f80b696c3015469043a78aaa0e9c224472d894600740948de6867724ac19d886c87e30c943964363823e059a0e1c321057e015420281c307e202fc1b14b5d8b3e24125adc26b016d01563e8805501692d6629288be96af14944624b558a6231a243ac52510e92d362b7859b04a62d26290852511912d1613480b6833332cc0b34135826a066259ec9e308ca27a21d7c3af11f128ce12d83e501711d961c787648c07080430149a78b8a28cc4d34b0d950e248c232891a95cf22b423288b295bf158479c49d78b3a167c4eb40518fa2014405a4a6197b62fec5a68be9176a2ffc6044a198a422862512c533144928ce4e48f6f138128662928964935b166c2ce8a3285130254144431186220d2c18881f3062d20360c8810e8c0f0634250842d07d2126a219c6e10c0e2c3435e843282130424406439f8af616c41cf870c8213042419e8ef713a9268e2cd8e70929b166c2ce8a188f8f1f1c14e4813902626b419683331345226e2cd859f14c2226c04a894c84eb359c6be8275181528962b08d2692c712a45184823897e125a296c59f13dd0696512852d095228ba031cdc700c62e3201ec03d175d02b60d280ac8193208c12780c9180100f65c28ae6800700f401d80028e5b12842f145c39e5a170c75846c98a420ada314c6f7192505be2c486e90dd61b240b745d5871a258a27ac46709e9026e553809a85e31754503872d018904be198812f05e10e9e0948123074d08f6314823c831f0b5c0c749af88d626c203bc53100ed123e18e89ae8847020c24740fb81f6108a0b7c56102dd0fee2cd83fa82fb034c0be45a181f22b7a03bc5a100ed1c0606b87008e67167c39941c983d2072259bc46b1a95033604080cc8577108425b82ba930711ac4c14af58ae615d44e042bd88e2111423882bd024d2bb612f8b788307060c09c8efa8f0311ac4c346c188d62bd20d8c32115da00ba0acc159036118ce31986c10f0232b2480c8ff0a1a2402563c90d0a1a243a108cac7159507b605f8211069a07b2594c4710c551c261648119071e1c22418caed0539037e06f82a087031be46f18c7b0666131477c418f831e20c20e8c20d03a10d7e1c0835e8b9f173c6b94b1f9e8623e2543c46b150d2c461cc8e4c89c70e6423884e2961f))) (q (q (ReplayFast.packedGroup 6 0xe240018009018a1d1c4fd80e907c20c9c23181c7022217aa004c5510c3e08bc1c480bf1cce002417e8097020e165c0db803b186600cc348887f10ea1cca01dcb3715cd00ce082833d110e0d1444240038ab21544019861f070600ec05f81d31cce002417e8097020e165c0fe8af3025a117c59b8003079a365a01dc3830e8e27ec09d8ec503820bdc0014001873a023c2b484ff00b628d42d68063091600044fd8ea70416160c0fe810b0ab5000e5b88d991abe35045fe8d95055a00ec20480c8800300c41ce8e4f0e2615a42d6848b10a2018c27f805b146a292430f808f000609c43528a070272074c11781fd015205741db83cd02a2031c6258c8919b2357c6a08bfd1b2a36446cb8001019e02b2063c8130212119406340a983fa02a432581bf07c205845b8825f17f902a60fe80a9037e0f840b0815515dd02a60fe8389037e02a2063ccdd1a8a358c0bc8c8c815307fc1f0846308ea0554406881302120b1c170883917160f6c4bf400380620e7472787130ad216b4245885100c6187c27f805b146a29241c182b3058a386c73380c701ca071402d822f011e15a401b8c6702760dc41c481c102ca059c2c98463076a1c640548af303462d1c319864100060ac42038e748153330c0548101021a22f443a82e510fd0436196810591260d144484101913e22741a288a68153226c054889f114a097445340a986a637d433c88710c7e21d2031c385090e0d442b485e30a360a5403187fd0ab639642c14063890e0d442f182951cce12fa02bca47063100c604784df06a21c146fb837d00b600c408283c51c32105c7ae83c90766018c2b480a90202050401b86a500ae0dc4114822509163dd478f8009099e09d2054c6850e0a0d440548411018a07ac58681c70ce221ac4368e5310c5042e114810a820b1c141e280311c320d440318df7082e02a426f8f5d0792016c0478569020a1e0c3d3810d092e14741a885ab0a560a843fe41058e0a0d44082808f0ad2319c24980c503fa05ac10582f6820b0df426f808f0ad2041402b837109263bec06240a980b602a455e823f027d00c620b84df1eba1c141e283c907660d4402d822f1bee018c04784e90aa2393c0c88031044e08fc0628e930a5603f41b8821d03d207c40b3421d8aa203f42b6808f092e1f2c2d582870b06161472c84cf043a2bc414d8ceb09f223646b488ea85372494232891c850f04b4570836d099e2bcc42f886d10b60a1c42c4191878a37dc047829b03222a9c09c81fd09c2160c0a985988323064455343a38a5a360a13acd9916e236446ba8d411b36094620784f2821b156c633810d0535018e03184be83df034403c40638e0a37dc248835100b608bc400838909be0e14253856909d207bc0fc83b307920f147ae852b0a3a178c3188e4f0b8a161470c85530ada0c640318251043a2bcc0888ea704ea11941d188eb0612249213ac91d120e184447c42519cb204242328812843b09d46028be517ee2fb460585070a1e087431c825084eb09d45ba8b6d16fa2d945b485070dbd09d612f867704e9018e2c2806314c2171c0e38323022217ac33b8b788bd704244098345196e1a244c045c794c23a9c19382710b8e133c5af45c78c962bb22e2c58318ce0a6c082816681bf0d0419080de8b6b0194043840b0bd514ce2998d071455163612282270a2a3a14382456f8b6a155c00a45458e22081a29dc5630e0514e62b28bea8a6b1b9c6f186f489e7034c15484f2802739e4343845b081e004c2fb45339a0e258a296c7dd190e114464144f98dc61f3a267cef31e1510ce2b084328913319422344818942208a1cbc397197613fa1d3c399074e13fa0d1c1a31972068c5908c2a88bf22b445e845f11650e5e620816481bf037c41840e18b3a0382034c5151eba01a41cb8ae284070464101869d187d11a62cd859d144d11762b288dc889322e44cf8119143910ce2b18565130d10162b08d7687df046448d43af92b6046443943a9864a030a1d1c9130c7a24221c6c20111750cee2b0833a8717166c5ae4059894604a402c8448870315843b243658b3627921a2ca9d1ae50cee21985390a761b3c27c42fb99162622168c38f144109f6726830f0e2e0e6c2aa8b4513e9084604e872c8413292c1d4413f8942062c09f41ed85a21ca403b84e904fa02840f680c504120d0419482111bca2afa16dc03519ad0b4603b84e905a2028410c42d180ee09f415f80070652198c31341ed83da09ac76e427d89d208661228050840705d45b3417384d60c4203bc4e900ed04de2cd859d1255045e35689c280ef045c03b8521008608bc2af82db157e166c306411791be01de2908043045e01da021c27d03c2080c08b80430b361674518404380861ab208bc1370406078413e811700861ab42cd81730a8a28742cd827d03c2010c10c801d040211a44b2888106ca295c6dd417383c209f40218173022d04de0f0827d008604dc2cd899e8407078413e81170086157c45889c10402122451541bd94b2058452f411780a2078413e8043114627fc4be86ad08d2354c2ce8cc513f2199450140d587ca096c28f40438086149413e81e1037a045c00e82fb01aa24ea08bc05103c209f457a820305a2162c19d83450702087c08b4381843e27021a2c21f131d0b46379868105a10cee23489e684072bd4414888b1162) (ReplayFast.packedGroup 6 0x2d41a1851b00b509f6401883b065a1fc2130c3250142030c13e828506860a8c290826110150a8e1518561010e020417f881b071e100434c8c6e85ff020c043808108de12b435b86b90d321c3c200838f0ffe31ec3e642a3810620fc40e84ad00150a166368083010e211c41285630456387c37c85210686213a13ec32501860284041808704fa1fec423882504561aec3368c710f8109f619280c318da028413c827d1036158c37c8521107e13f4149860e84fb020c043846f0d7619b413e87e918e21e9213ec083010e11bc35c870f0d7619b425680850bca31ec3e242798106021474a8279100e211c2f287f284f33a5470f8083010e02142378485060a1fea130c0830fb62074701883e842319bc3cf416f98e21eea097cea70efd03be2db8c7080b3128424f8730809b1554215842708520ed417f8211006d00ae0f6812f00b200ac0b780471cbe1ba4077804d129d03be359807703da148402680ef13a6068c08b89f681df04b44bc405980ee128c0b7812f03da011c13c831f00b209844a882771c4e03ba130c077063e098208bc277022e377213cc52100ee05bc09781ed0d5a0c3c4eb416f83da04bc4844059863e09e402c412f82de04bc008807682df04bc03b804702de09f4050894684fb05bc0978077008e0a144a087d504f90a162cf8521008e157c2ba84050b4a35b432f866d054505be290816f0b3e1ab20b7c077025e011c0b780a11291098613c827c82df01dc75f87aa825f04bc286855f0a4205bc130804d043e1ba41b2869484c324540b78521071e09842cd859f13d505be03b804702de013414288c7034611a2142c38f0a42098623589b4809b15cc0268467084905be2908077008e05bc3568a0e82df166c204895c825f01dc023852102de0cc41c782610b3a14c429e85890dce1bc432e86c307820f6c1428111081224fc3c6878f1d82255c4ac812f15fa07fc1af888109a20d5c19784af082a395a204c1a312990f6e49c81a313090f06290816f071e0d92130c2610c51045e0b883e50add011e03b8117008e0f041ed86e914e600444f843eb948e0c5a1edc21f14590f066b88117008e148c2af87c31a7a1ba43758a7312ee0f04441899a879b3b942628b50822f1c8c28683cd0b36148c6d48116879b1c8c286859b0a461ab44c843c1863e01662138607031a00fc02c8a46808f148c1e086c11d720f0436089951316087c374869f008d0f062918585078207a464e43c18b36148c6d486f719390ede14c8720849309241dac03509ce09a41d740df857e037a1d7c3eb0a3d0e9e488820110d50e76488886b126e166c6a3439799f615f451743878a2e188a1c2c4fb1ad50df651f879085eb0bd46bf43799176046450f43638ac211721aec9fd06d90d6e32d854084073d9c0d08eb0832f15d470986eb1ad2065c2c44097812e3b7a0d4c1a9040502c62b280b10e661694159822f0cda3cf414e41b1845e06c21a0c8e70402216a172c77905c908461928210864f1f9c062431b8a4a358217ec4130ba90bee2cf882085e315ec3dc42bb8b3a0aea13fc59b0b9d06c619282f0825f160409740af84fe0a0471c40078a2a0bec15f835b015e001c0d840af815e00f45c28d8906ba1c141e481b1072a0f141b141b186a209047a38b85064206c4062851d0416178c1a084a513fa0f0456642fb970a01a20b9c31d02e5035603680d500e90bbe6cf838707d50bae2b484df0202151c0bc42e5845202b2170c62b178617a2162cdbd1af62de46da8d49081613ca0e3cdbf19322df46058db9038e371a15cc69305c5055608c8154855b114c6e941919e520d420bac17503210a6e46888c1046a23ba147c71512610a1e6228201101109d650582011179097e2bc84b10ac6268a114c4df002a08fc120819507d200da113c38915fd068e25081a2844b0ccc5a540ab809617bc345868f1c02176c0558f22843b1bfc3808648842729f425c41fb880e17dc22d81f18c0a1a3c2f7411d81ea068408e82b883d3260c17d41c788aa07063ce85dc837f11dc6fb41b7950616b2035c06b0c75068e0c684d6832f08bc58741919ea6194470f8e95045628cc17541798a2a02dc38241658aca167c2d2866d0e6608bc058869b0566096c44641558ac6120a0a8c515074d04ee2bd833d14b504b62b28b80821b13e4419410b896234446b9410788ee12e2082c3af127904062c68d5481fb09142c78adc81d30de41bd40cf83f628a2064ccf51d61031e16d83ea815b0d0c5b040a98af60bbc77186d081471644103406b845e0142001c00300d5025e11781e080c7163405b402f863609ac15f802f0eb61dd425a82db00a6382442480a280b70b6c17f403388a2116c65440318d02196c33685c280131454000400385ee084c1a04001873a0fac018852f0006000424680310ad2002401980af0a8e1e5c17e8097051e03fc28d83968067000c0008493188e0e74018808f0ad200cc0c580fd00b61ff426f855b0e8e160c23a833880b7090411f80368067000c000848d0ad200cc14a85ac8067000c00080331cce07140cb40338012000c000848d0926311c04785691a7e064c5e487fd09be1d1c2ad8e1b0d0a059c23a85828013146c7ae40038a361402000c4df0a02137c27f839d0062023c2b4800100b616ac031851d024a125c02b842f040a0a542d5861f045e)) (q (ReplayFast.packedGroup 6 0x2d45ea805b008e002c021809d01de162c2318009069e068c1da82b3063a09ac1888557002a107c3e68225104901363338009010604bc02c822f00b6020402386670ca6002c03f8c710fda1f142ba8de106c216242318111161e02dc03b804d17050166329808500b20672042c04700161ddc2b8846b0b15016e04380830d6608ac04086830cce03a402d40818c8a02140b78080810b01643b1822f03c2021c04186b3045608bc34186670016157c02180e90f2a02dc41f8525063e12840c68695146e16b2040c6530359016635480470016016410f882c80b3002c69e8776808f045c042808100b218543c480090016011c1db8f1b0f6d045e04280810d661854004800b076e068c3d781170f6502160dc80818cce31c43ae80590d66194c322814d0452020411782e305ba04442a185e902de020c04384850f250206114814d0016016437586b30ca619142af8081010a078402184a31a02048c108843712e61e4a091c31f00fe17a40c686070252048c523882f006d08a60a680590d06021c040838904520784130852108010986341808701021e542928400845319141178261073208a2130c6531ad219140408085086e1e2a114c16f0f29053602c831d0e26002400580590de61a04329814d045e0bcc0218559058e155c16f8b5b14d10536329814d0dd61acc16e8d690a860844005855f0a42220c3eb42118106021c242883e829b02b411782dd058e0b940a641b98cce0024041812f84221e8202cc00b0abe04bc02c81b903c21e5429286950b36213a0dcc6530c8a08bc0b781ad8f1235a43c54059810e020c35981ad0456199c02d822f00b1016e00581e1008620fc0d180b680b3199c329861500b235a4638805b0fb60d0c3e240598d66199c004807f010a1edc3cf805904b208a43d041ad8ca620740f0822f033b1ea46b487cc82df02040428804825f00ac00540098012002c041876b04ee1da2077c00b0aea15cc3e940098ec2002c0f687710ad2151c00581e10ea61c6c6a9800909c61d8a004c083010e02042b482c30a2a151c55e8c1718062f2c004848d06b103a604385f2816f1edc63887f480b7020c040872706f61f3202cc083010e1ea411587b28017002c09787608017002c3a680ef05321d6430b8e1300b208bc6b4875280b3185c709875901de016c3a98f691ad61d8c415877080170164005812f016e1cbc3a4873b04c21c9a05bc12f00b2020c0438081016e211c40a82010d62108441d40b780b2020c0438c6d025e02dc14c86131c3e11bc3d982790c2e384c074881b023236043eb40e980b2002c00e822f1ad21f5a05bc05900b604bc04180870f4a201c2b2846f0d761ae433686fb18e21fa41358521101602dc2ff405980b21f0407480ef00b2016c09788150532185c70983611ed2044471a882481d3016c074856702de127c1d287c482df03bc09787c90f9a0a6408c86170d42191c3e940ef80161c6a074c00b0b3e03a4390856518e219a43368e1301de1cc42d287271ad21cdc11786a10836119423e8b8b09a613ac1c485030e7903be00580e90e4203bc0888e3500b503a6074808301020a6419f86131d2a31c43cf40e980b6002c097808301021cbc3d28c710cd6186c1bd81ad1c6e1ffa02cc12f0016016439781b90106020438987ff02de1fa43d280e918e105be02c812f03721c4c3ff800b0e5e166c041808105ca202c290816e80b306e402c82990c2618746f1819d00b20b9413e428b8ac2298a0cec59b0e2610cc2d28cfd0a421f6a02cc19d00160b9439e852100b6159c0438081074a01641c784010d063a0c39b419d801606720dcc00b063a06e413e819d8e56067439b866d0a8909f60978083010a0a643098de31d2a17943f885b31bfe0a8a0dcc12f0f4a1fa44018c710cda1c442d985bf05450676005812f0106021439585e50e5d05be1b387a480b704bc407800b0e86020c14c86131c3e05bc02d884282df002c3a1812f101e0a640ce884d0c263a540b787f70c321a64304800b0e86021c040808505ca137c3cc8525051633a418d419d80161d0c097880f0532186c2b085210df6166c42a405b8c5e20da005c77f025e016c3b081b90ed631b40ce8083010e004400582610f361f0441285650a4a33c2130c3330106021c2378eb31e99002e04187e50f161f342568525001506e614b819d84c2020c0438081068e09f40ce87fb0f8a0ccc0dc419d84c209f41a385670106021c04082ff0fca0cac671819d180d0bfe130827d068e020c0438081065a06e667181b9180d09f604187e9102a1f2436b866d0e2216fc401426181060984253878504fa1fa43e486d71d9614fa13ec261094e1e143ae8083010a0c0c2bb877684c3021428e827d04c202040dc8bf484fb09f43bb42a38f920cb43e2427d8a3a09840408085040a09f441d81b90a0a114423a8bf284fb020c04284b10aee1fc4652880284c31474041808519aa0e0c2b38083010a3bd465784c508ea334a0dcc567033b06e46c7405b84c2020404382ff00b6108c1a48c07075206745d982a3182a09f4229847518250bfe151805b0752098428e8383010202141a48bed010a02041c1819d17622fd4703850508b609f2151c2610106020404282a303ea108c28e8bba85470ea425d405b84c20204043805b010a09ac5f842858946189202dc3a904c2) (ReplayFast.packedGroup 6 0x74c0f9807116062c042628aae80e3169c2a584971c0e01044e38b3f16721034097807115d1020e2b3856b01062c345924083805a0ecc2b3856b01062c345954083805a00e41dd806f0106079c02f80050ad2159c2b58041010e2d0454d8b0508a626fc06982ab071e01cc50985d1096603a2043c06f010600142b485670ad6021c5468b0108a626fc1c7802b1421021e01c8041005a0eec04181e70a96169c2b4856b01a60aac346812904e21034078820515a612542788532810715ac2b38b0d167d01be002802d0766105c00c803900f201bc5818b2d164e05dc2ec864f0dfe051c561407997f23622037c02d0072006420b806f00f2051c5594079805a00e400c841700de01e401c80050032020c0a38aae810701040f380d3055604a42068147040a2aea03cc3b3028e2ad2037c3bb07660014068806f0ece2be43948d8900f22c6c26185d880df00142628b0116821ca40bb8d890bb2130c5924019807200b400c8b1700de2ac404184c51629020e20b800515ee017c1e883b916322c2c394840f1b120024583406f805a006403781eb01d6169c2d48215027a3984570406f800a15242d4836906de07dc075832680332c5c547802d0032114c22d8b1507722c2a00cc039005a01bc231816d02d6105c73b8a5d0bba174473c81dd00322a82037c02d00722c541dc83c516161bb45844039949e00e451d806f10962932037ca4f007228ec0f2802d07720f145228a4308b6103c2f7868b1c023c8c41a8a3880732904527814f028e29342628a3c805b00b44e380050a5e169c2a5803900de2a5454c8a97077e0f2c5498a910ebe174434384ab098e2a1425484b107f224ac52981c9092d01be037814f02922c5c58984c7156101be4e38b3b162a051c6424039805a271c51d806f149900b64e3802d000a14bc28585670ad600e4041891b1266135404f4083800a14bc28580390ad6370c2c386ef0d9a020c48c891d09aa306c22d850881070014297850b1b8613d401cc5690ace24bc6268930805b159c4e380050a5e142c2b4856b123e248c4d889148037141c4994005800a16a42a68f3b0112006c046802d107a00e463a40058a52001200fca9715822cec5748b25166229fc17480d90562101c00f403f828a0f0c1eb8a8f16162c5422a8086800b00fc0c185690ace020c00282450b1e03945674083807e020a072c5671266095c5334083800a03f201fc0e5030600fc1c485690056020c076891e8107169c2d483dd07b2020c0b18ab11626131c58b8817097a0dac53c40ed8ad6370c2b4802b1596104470684b1126100fe076856b0ad200ac5658dc30b161ba434f86670a9a16a42a58419184210f44c78a2b1382288c0888119116200fc1fb8481104e279a076c56b0ad200ac5068a6b143903962b4856b030602fc07280ed07c20f7423183891b8600ac2c586e90d3e245c2b48419087a263c08881190eae22c20c1c1830b4e15a42b3854b033200144fd82450b1e082c556852b040a2b5c10984c715b506662b48005043106561c7833a832315a42a685a90ace2c1c58b871f032103be34780ee8323050c015817a8307001453c856705ee15a41228ac910120a6c1a5828f06662c1a07ec5690ace03f20c0c031051505e634a870b19f904fe253813e82bf00bc3cb415981b6027207fc2d5105d005e26e84db0c5a005a078c24706f903262ce8e7e80cf04040bc400d8a260324006881702bd003600685131cb10036289800d0192399c1a5815e801b144c064852f01fe03c43bc80b906a21c146fb81c507920fcc0008243001a11d42ca816700ce2f2207fc51d1e2103c62898e59068e0324289815e8193137c28a850101920a5429784ff07920ecc192817d000e08bc7a38635078a165412a856d068e00040d6819511b103260be80070a2a14041a380010422001c28a84ff0a0205f40c1863503723b1439f839501e23d1c12a83470002154423b858509d20ecc1e283c9082e038c07f849d097e07e405c852b03a6138412d8111019205644908191033a119446b40c9868e133c0ce81c70fde14443698e6d0302032446b846511b103fe07f8103033108462978a49017106e631a8183094a375a0c1c3430186001c25c8347030506b61a384cf033a1194483891d163e235a0cec2c51b8d060e3bc809b03060e520bec5150ef205f20cac195000e14544ea83511242280411785770c7619446f181090b61065628a819506a227ac1178e911349065628a819504020b2c28a800706a208bc08485c8832b0d4449088b5045e172a0c8c22f124206444d989a90c7619446f18207139d064611789210322276c31d86511bc616fc5044191924208bc6b486510ca6378c74a867b03220964195825b06aa13f467e838c832308bc6b486511bc637fc4f8417d89be0654352416f9b921314687415f80023c42004c0090439007e004801e829b002417e412f801205f207dc00901f504a6004824e824700242e04117801216e2077c0090be103a600485e6802f002400b40b7801216f204ec0091cad021e3a88b14810b06842d0408387ba057c1ec408188e60bd203fc2350675016e6fb870480b30fbc470404d986a0b8a023c31f031a181c28a84df032204041f5400b90fa025449e40098eb2011c38586e90cf6002c0048de10f0a31ec2628738808f01641178081009a)))) (q (q (ReplayFast.packedGroup 6 0x11ac01c80eb0b0a157c430836511f2247404b8aff161e137c37e8389045e065c19e80d50cfa38a44628007120d025e2358097123903ae5888a8700ab0784117803900aa370c5a7403981d61aa401c40eb8056237201cc02b11ba238c4c183b10dd603ac42c88d30716157c36d81e107621b9c6f18525117e00e411f82410a6a235400d813f16a103ae469802b11ba238c1c588d708d603ac1d886f30d02190c46a800716b103ae6498227136903a618f81b31bb103962f4801a813f027c00d40dd892a006a04dc1250035011e781809a805b011c01640d3837a29b2046c19f011902be1418ce50c2e186c709867f05c602bc1ab40b38aca1be2055c41d039d0236365808c800b00146f9409f800a151a046c00510a1021e0028796810b14e4737829a8107248c015891e80f33b341398ee880ef00142724039800a0c8c37a88510037006c7538039121501c62d98637043500e646d892b11da01bc290803880df166c2b28178807300e400d405f865a02c200dc92b00be01bc494801b04e200b4038401b80de24a402f801b00e3280c4e483330105006e038807700360d0c47e407180ee01e403888da81070974511407980be242a03bc06f005a2582038c8ed125201bc00d8927059613f40cb825b0cd23ba2037c02b1251017e49481ed00be07840038e4b09be04041d7405f9252086402f89ed1082019e002815e80bf265c4948219125224ac00d80a1142a0144235896a808714842cd803f95be0d6c145402d89be019a014c6f30d021ba43338ee51d9a00a47744027800a0e9200dc02712da24ac00d887906fe2632013c027005a00e60068926805b1484432801b1256166c2b285a50d0224ac6d788ec8037006c4854027803600b45028027003625ec4508d530d52241a016c929004e00e4016803f112a354c35489de807f1aa401c8043045e00fc455846b1a4a222201fc92b0b360f9c6a9817d13722ddc6a3403990f225b44958dc1061100b60168879040224ac178896c805b0b2c016822f007218ec329867b0ca2378c49583cd044500e645b82010b920cac4e5402d808624a200fcda70601006e00d801f004f01dc493401b8036007e75389288037006c021822f003e009c27187a2804f1f64034401b9d4e266403b89970036007e0028007008612943cb82ee80371ed40344019800a16b2009c077008608bc009897d1ad2196c379821f13fd004e0098077008608bc4cf8abf0f45004e2ba807710ce0ccc1008da50e71001600980190296058c00f800507aa0f0c1e78853138e00b454b8b3b16562cfc07981fa800b001400f80130032058c0a58b411536212c5a140058026006400281631c9e009c2b3856b0a1600fc1de8b0d0035007e009801902ae057402f40058026001400f83d307ae14ba00fc9c700de009c01c817f0222006400980050ad216a42b38ad916820f541e183cf16762cc4595858f054a03740ae814b15822a5c0eb80f303f62cfc4fe8ac5003d01be01380050ad216a42b3850b00de271c56c801b0b1e08b414e406f80260ef401fc50b007d00e600c89c70059006e5748b410ace006c598402d8026058c01c40278032004c0ae802d004e044402fc01300fa00640a58163000a16a42b381690f620d72013c019004e017c0168013000a16a42b3814b00fa01bc39489fd06da05a2037c05f0032009c53f802d094e15ac66386c080bf004c1e983d7007f0014297402d8032004c01681630ad6004c0ab8a8714fd00e60ab8a7e805b006400981630072169c2d48111039600b400985690ad60ef41e4802b0d0a2b2c54b885315822cfc595845b0dca103c0f840398032004c013803907a600fc00c80270ad6004c00285690b52159c03b814b159611240b48ca31bc900fe2b3856b161a29fa01cc0190026058c016c77d190a2cea013c1570025006600980050032009c1e9852e804f159c2b58b0d1629006600983d7162a0f54589803f09922ac2009c013102e004c00284a70b52159c79884bf06da0bdc0c84013803200e402f802d000a157420b806f07a20ee41e2801316062cb45998b4301a601041b981770e5217442e985d91d3e39e432780711532056c0b08a81158603cc01381d70dfe1b9408b8b270b02116410b82d304aa2a9c57581f30552088455585b501660752038c005160601e459386ff02922b0a009c3d1078a0ee40a7815b02c2020c0388ad50e52175c2ec864f00262a4c53d8ab70dfe2c7455381f3010a2a92009cad51d3e1744069805f081e09440098a89150a076c153822d151501c62d385a9166a2cbc54d8071036d020e0028af915f62a3453a8071881e116c055406f938e01c4037803900be001459f8b01164a2cc406982ab03ce103c07485d115a901c6037802d00e20e2429383de80e300b403889c716560f1c5a0407180de00b420b80390e52362452a8aa703e6020c54b8b3f15822cc403881ee810701bc28583df005a169c2b4856b0e8a00e420885a90ace26fc0f4852102ce04441b8819f039a024420186971c263ac40418a99098a2a12041c0050e821ad454f8aab154a2b54038c0130ba101be01c802d000a0ecc037808300e22a443b38b2d15f22cac0f2872908a6034c553813303e603e4551407186520eec2b485670ad601c45a08b43153626fc229838f1422198c3604071800a105c3948a55154e) (q (ReplayFast.packedGroup 6 0x39e05e802f01e205a4034819d02a2137c2ef815b07121494043834302c2073c19680e707e2006a073c5370e161a7c6458c20817b000c044c525010d01ee3858cfd02bd00ce08c8d2c804b05ac100813e800f0f5400340158b360e02003c015000e0f24006802507a616542cc85510ada055c223890f126a24b447888cb08660ccc2918a6e804b0f4c01280150b32055c1e485950aa2111c2b68007001a10cc492807b169229ba012c0e70b32052c12b8025011200cc3f189fd007a141c63c84551a9100f66e38455193100ce01e8507006632ac22a8dda811300942cc814b002a0ef40448db91ba2327c63b82ac8113039c1e483bd002a095c2cc814b02ae009429580070e52022408683a3068e295417c80c503e602f46e78d4f18ba344c64d8ced0552035c0d084af0b7502f608e84530179047662f8d151b9633bc21a804b023902262ca8551088e003421989fd1b6a36b46298435120e2d5c4748253123900f65bf845b08a231f2012c015099e0ca4073859902ae0f242ca8551088e153c2a98007004a133c194814b001a022479d8313003200f42528193018902265a484cf065205740448326818723a412f88f4811310cc0fe81710616064c28f801b026e0f942108def090900962a98551097e12e401281f50b560c6428e849a80f72424492833311d500f60458185018900561e982f4800f0f54003803d02c60bd2003c3d307aa1654003855302e5001e1ea83d30b32052c0ae859500f60f242a88157088e15b41de8347001a1044295808903c6133c2d583250186129c25f81f504262bcc28e8007045e048c00a865510d90056385870f0ca61b0c00a84cb08ca21da091c8a9116a22c4290853a818716542b6810d12122494431861111f502261ea83d30b32052c0ae807b01ce0d1c0448c630c62189406181bb097207f406240c79c02048a056c1cd15bd023616582c901f9007604680031da2205c0568011157a0072056c08d000609ac18e80b50622155c186851f024a05f4063408d834a02b40098521011a04a62cd8148811b000c194812903460232094ccc303a9023613581cf034a02b400984d5063a0ca40018311038e330c163808d0252079457280f0834b0ca40be8003045e07140098521034907162cd853d038a03c409a85c90346074a0d2c1cf0026135411781a503962b7a0d2ccc3039e15dc53740df88f203c2046c01b034a06b40f283fa80a7241c6a38038805f14840094007853e22346314003800609ac00380130ac2148402d814901aa074404b400380060c8415f800705420a740298831011a0922001c00306423b7406f8019170a001c0178e50800702fc135834d000507ae10384050e1507a607881610af212c47a441e78aee14dc17d870a8027004c497408d80260232005c01300150166009805883cb004c1cb41dd80260e9a0eac01307390416009810483a7004c13a41cf802624ca0e6c0130b1d072e00982d08393004c59e41c78026285a0e2c0131359069600981a4837b004c3b641b980261b620dbc0130d95050e00981428257004c09541b380263c620d6c01318fd067600987bc8333004c4084197802611b20c8c0131421062e00989c48307004c4f4417f8026264a0bbc01313b905b6009886a82d7004c4394169802625fa0b0c01312e9057e009897082b7004c4c4414f802626f20a4c013126d051e009877a828b004c4ad413f8026255209ec01312d104d60098a0a8267004c4f9412f802628ba094c01313a1045e0098a208203004c4a540fd802626aa079c01313c503c600989a081db004c4a240eb80262292074c01311310356009890281a7004c45e40a78026257a04bc0131245021e009893c80d7004c4664069802621f2033c01311c1018e009891080b7004c4794055802622ca028c013123500e600988ac8057062c00d4029884e006a00acd690c760ae2009c0130072005401482eb0d5204d44714029802a244c01c88cf0026078411784df0ef200a42af802d0bbe1aa4053886d071200ac10080d5012a11ac0694039802605f4014402b923a0056009802900560b94009802b0052006c25684df002a331c285805a8057014423583b10dd21a7c015801b184209941f68a768057014423583b10dd6004c0f0802b0b3600a42af80391e82215a028c01303c22f9c014802d0056004c42b88610a4a138c15b403989420634074402b80260784117802b0b36157c01c80551d6a1ba40318b5707320b84028406380aa3ad4374859b0abe354c02840558056004c2cd855f09c62d5c2358d5307621ba4028c291117d00e600981e10072018c57f4039803612b4015871d033e004c0148eb50de21b0c0348b57094a11ac6a980871e9e2352015c01303c208bc2cd855f056e327457f84df08d60e241cc80d51189004e01589310b36004c5a48438802700ac009877300ce00a2009c02b002600ac498803900520c7c01583b10de21b0c02a801b0942063455c8707099a01ac19481ff121a0c540e68edb00a101ae01c83b10dce378c0158c7b11dd015601c8535076100e60158a7080530154015806b126200e447f891708d6088c11783b105960144014890c80d700ac02a88ff0b3e01ac21c80a1169101ae02a858500d6087c041406b80560154433803911fe24c437482630ca601ac4864013802623ba02ac0550d52) (ReplayFast.packedGroup 6 0x1140d581af03be04440728d19019612ac19a8357056a03ba028c0130ac205242cd81b90002002434a86bf0b4a18741c4809507da01140d781111bf20392022c00303b900260a4859b007606e403280130ac201140ec874f00ea101c06c837700120a241578e8b080e09fc1d540458292166c01d81b9002602540328561000616943a780750d0218742038377035606bc0ef80f5008a08dc11880b700a20d5c03140518556036c2da40458ac21d3c036828d15be036c26c80448077052401cc0390372025c2cd80130ac2000468b810d00523a7403340398b3606e400180130ac204fc6a3816a806711c421489f5024e08f2016c10d00521b12011c10d0159000e001851500061c141cc8000803f00a40404003933a004c00180230292019c035801f00b5008e00181b8804312c40534001806600b404f80390066008c016808d037a330c00180010db6384c16e822f039a355426980208073057c019802302c200b40788cc3000204ec04f403380b2000401c803300a100e6044809902fd00ce232812904cd00b603380b9005a014c04e8cc30002167c37c8e95025a19ec16587330066045c03c8144806700043998cc30b3e1bec35186f91d2a04b433d82cb006611945c54033825e01e4053402d800200e40168033012603ca01cc0b9013a000401c815501a6015401d88448073045c01c80bb0321014e000805300ba0074049c0930265017600080b9003a06f402e8325028602c202ec05300ba02e2029c01d037a02e46618001022e03cc0d980b500a502e609a859b120e027400089090836273204ec09d00a102d608b832d0002059204ec389071e17840094033863e00ca049c25f030502262cd812e80bb000403d8b6b003a06f403d80010126046419681b7016100ce2f18010800300040dc8525028a02240198105014e332c0764033827a137c01182eb1aaa040409f822f017d0006001801d00020174002803280bb0304017822f00ba02e40cf8003003a1454382808907120b2c16e86590ca61a8c33d80b5013a190c08b409d8232027202ec0b9033e000c48380890256017448440b98006000405c800501d502e605c80c183c200ba05cc22f0172034c04480bf8b96073a05cc001000b04740024001800600740008521002614543828389026612b407981c9030609bc71740018002045c2908013011214540ba870506a206dc0698389045e00b427e8a6504b60a4c0888cf719a10006000801d0366148400980890a2a0d440e7822f1c4a14da000c089005e06a40db8515017e0ca41968001033203ac016839503c202e408f8293038502fe20e85a30a2a079c0e7403381d200740c1813302ee03cc100803281770dfc0a740b5830601540c8812f030e2422019c033011102b60cd8150813339bc0c5409189522482010c1e5035a37b200ec01d02fa02b418e826b091e0c5401080990122053204cc7df018a281c04c875a804309ac18e829d016a0b0400c81371ce60084447409984d61fac16b831d062a123c05f809909ee052c52340938126045a042c809051e0a6c143881e808f0d8c37c80851bc6238c46a8cfd11a100b601685210026137c3bc8023023a35542ef81bf0172367c1498047072900b62518cc3005a008c0a1814919f61c0a016c15b0239008e0568023005a0042015c59d0aca169467f80c88023004c0158067046a148c00881e5003601440d680bb0dfa065205dc59d0a460b243f081ce811f023c0a8402b815a01aa00dc1250035008e3aa802280370474015808f0176030425e801a8057047406e831f01fe08340da8189148e00dc18b802b1552033a06ec12302960542065cddd121102b606e831f019605c41a180130a4202b42cd807b0b5e02ca056c0ad01bb049418f80cb803a09ac18a40ad8686004c18f859d04d6148400e82ed062a0b1c0c281b101bd006e092811d0035027620d843a812703c408c80d280b301640b6409185b6223a040c10d01b9009e01381490b36009c0e783890732004c26a8081037202b2040c081004e000c0314081804e166c208872907120f141cd8399002626740338521008602043a5822f039a0824048832518ad020629081470ac20d3c2cd816d03aa07743a78337066a1d2c2028e2b012619ec259809d06ad009e285838901020f140658173004e064c1bf83ad031a21620c9c5610822064c0ce852105ea12c42cd885f0e9638ac0d38e6e833b0bd446a41938a160eb20c6c52100dd009e1e282f5122605cc065850b078a10fc040841107121484285800d075a06344718561004e0d84436811104021114070810c804f158432d8e130b4a220c08680270715063614788e3143235a4164865708f21af443d417381960f14040892505ea2424290806f11b1032e28583c505ea003404083ad1262247c486837f10cd0206040850b001a10441d688eb11de158447a83410b3612c4065416380520434222415b895a12a4097401b8932006a0a8c49b003505360c9801a82970fa400d4137891a006a092c18d0035048e216801a823b128400d410d893e006a073c56112e502f6232834481470e440a6407b800605a4051801301e2166c202807a814705f40518cc30112000c0b481e902fd028e001816101e206740b4815100d208040514089817a02240b480f10a42004c0be80e704020584051c0a302fd))) (q (q (ReplayFast.packedGroup 6 0x240df854f001e09b428f4009804e002c007810d001200a404d801f029a08140108aa707c100a6013810d0012002c007802902a2081440b802107be17b41c9851d00ad00a6007814d097d009e0058551004200ea008c01114520c62007c001001e009c354803f0ac2148413f800c804f009c0108033020e058c011800f007a009c010810700a1003e01381070052129c0178043001a003c32a87110d021c5c1aa820110c5009e0108033005a002c013402d805a010c258800c805b00cc0228021000e10c41258dc51a1a01645bd80d1004e0f1c2258db10046010401e802c804f092c003803b00aa1544013844280b3008400383d507923b4c01d405582de371a01ec00b0042001c01d855108860ecc013803d1b710006010800080a3058c0058053067100960178421083600d40108163004a008c0288dd1089e327a028c459089a32a2000c051000e11142a8800080470504011405382ae008a028c1530045013e277806e809b135419982c90af608e411a82330aca08bc622804d16a631ec054827b07f619cc385824d03ae035c329836101f61932026c4d50666013c0268352809f0b242bd85650b3619ec33e86dd0cc2173422b8862809b0ccc164857b0aca0acc5ea885d19fa0e7c3dc870b049a076c3298667047611ec02780f706c1008e01580228097148c03f4047800e1112008c0110695011600884ce80870044084403f802205ea000ce19000100ee2ca80008073004448640358022241a019c011068d00c6008890e805f0044484402d80e61abc0cb4025821a00a422183931e7d008e6bf8000804311cc000400d80020084436800d123a30a42a88001001a0b9c48e40218002003448e8473000e008408884450aa238c2010c0111226238c01088cf040202bc711809519c9008600080111226008c436800d123a238c3c38473000e18d40108931006a139c13485210a3e223c0b181111c4632d45b5817109ae2412011c001001a0a1448e400d8002238c012800d004624c2012c92510da009420d8465000600b403b838a805b364c4984025800200b4436811d0b3a107449284651b260092016c011005a238c4898201124a11947168ccc805b2494000802b11c612a408e886d0232008c0268931045e0e1a015c475000100960068930804714841c78154804300cc15e401d922a2474008890706fe23a2009c001001a245a008cea70001003e2bb85791241001e000810d0016041c2ca85530aa2166425185ab05ea008c008800702ba14bc010800f06220d1c00e40118002002c2ca8551004600442d5800d05b2128c01280e30025008e000800b001a091408684a305ea021405281070046009401583df004e06fc69c8d3b17c234cc5b18d3508a20702015c00105ea002c0118025021a16741d98489022200040068b49008d0096005833880470004003807d176d0086000801105b2008407187bf0a3214ba010c0010a3200441c980010b2a154c2d582a505b21f1c606810d020e004422082f5140e316401b8139021e063c0b38675000e0076267824a8023110c223881905b20044001811b0b56004e29581e280230004223800b0b32055c1f1400b8a320002001c00d0003000c35480008013022c04740038292002c0418003002200bc01880130ac22b4406a40038292000c009802f0012021c0e6802a8013002c0098561005e052404b84b700621084064859b0df21a9c2bc800908c203e470f8e17003a0cdc199806700c215842d2865b046a359401f82dd00960dd416680c70261007601d800380f60074021802f0016052400985610006345c01081828007000c00e8142801700bc0188013005a0524005807b003a15842cd86f91bc6169432d80010052043423884c102c6110c088812105c6008c1178a5104d21f1c6b98025036d00b600080a1001700040148717029200c401c833301da052400985610b36169430e80010052043474e8001006201a4005802d19c900860de80310026158402280d30a420082022c1bd0062004c0c08039036e148405840318006004c09a80030a4201144844025825e00c40c1400980120094021c0a10001009600980090022010c01281330306148c022c56104fd00960218025002608d431d8e130012000407380290e2d010e0018009002206f4009813f0202029c0f5813c804b009403d8086804b0024008800302d205fc00985230ac207a2004c009000600740de80130ac201ec01280eb026a05dc29082cb000600044848e21057600b6088810d005236ca012c00900f600740de8013004a034c0db80e90a42017a012c00900f6009400e81bd002606040a44025801201ec00e80130266148403780fc8043169433686db1c26080c77c4009807606e400180130292002409f8335066e000c2b0859b0b4a1a0436d8e1302d604fc0328087022600ac1198021005a00941ab402d80ca1584016874b07fa102c066402d80ca101c0ac40218b36000c2b08021004a028c715402b8b36158400186f91c3e1b6c00080a7007e00b468c83ed004a0382004c1490b3600ec0dc80130ac2000400480550dc21b6c37c86091c26387c0348235005a0b740218d19096e0b3c16683f50056188421b4043846a010a004c1490b3600ec0dc800300ca004c2b08001012a00241c486e10b4a1be434c86810c3a387c02883ff080e) (ReplayFast.packedGroup 4 0x166c2ce80010036003a005c0070016004c0598de30aca05e46b98014800b002c0028967071e012a002c00b000a16740488521015500060008364802b00044db4013800200d2006c0011435002e0008a1e800f004c003801d0016003400188ef00061dbc01c827119fa3a4438586531ed20d844338049022a001400b841d003d004e0068007003a15942bb80030072232447780191c823a441408a6e8017000400980078002001c01a800b003a148403788e88017001c000891c800f001c00588eb0002003406184ed0179002e00a800c800f003426a801d000e002c20d802f009e3a42005c59b0afe0b242b286dd003e1c2c6b9802e800f0e3c2cd857f059213541c280070a42083a003c00b09d2107420d8025118e3a4400380050232013200fc47f1d910076000800d11b215e400588d708ca042c2588d73017a104438683890d5600ac7b083a107b1006601c833311dd004647883330061003e000801d115d0026000892106f2332a003c3610ca2378c67e4001804e00040108053008d0006013800b0042001c221839300023cfc1f04001801600040108007004e111401d8023088600240df81070a9e003c00f8417002207f428f8307003100460078021001600ec2a98010803f008400380270bda110c1c984450206022c01b800b0076)) (q (ReplayFast.packedGroup 1 0x1c00680010ac600740028008801b001c001800112420044038400b8002119400389208007001c001892c800300740018007001a0004290800a8003) (ReplayFast.packedGroup 0 0x16000c003800d139e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25075 : (runProg 6 (evenMask 217) (s25075,get4 s25075 0) p25075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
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
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h48 h64 h76 h84 h90 h91 h100 h102 h107 h117 h119 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2853 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2854 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2855 117) 119) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u38 Z2362 38) 48) 62)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25075 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4434 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u48 Z774 48),(R (R Z5624 u107 107) u127 127),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z6996 u28 28),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,Z3427⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4952 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1089,Z6158,Z1089,Z1089⟩,⟨(R Z2318 u46 46),Z7232,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3619⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5110 u20 20) u84 84) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1470 u30 30),Z6518,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2608 u118 118),Z7428,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3877⟩,⟨⟨Z625,(R (R Z5351 u90 90) u127 127),Z625,Z625⟩,⟨(R u65 Z1695 65),Z6863,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z3034 57),Z7712,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4584,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z827 1),(R Z5788 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u57 Z2095 57),Z7056,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3470⟩,⟨⟨(R Z295 u102 102),Z4983,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1126 u118 118),(R Z6254 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u126 Z2384 126),Z7278,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3710⟩,⟨⟨(R u76 Z470 76),(R (R (R (R Z5160 u20 20) u84 84) u107 107) u115 115),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1541 126),Z6578,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7484,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,(R Z4059 u90 90)⟩,⟨⟨Z653,(R (R Z5417 u90 90) u127 127),Z653,Z653⟩,⟨Z1765,Z6893,Z1765,Z1765⟩,⟨(R u62 Z3181 62),(R Z7750 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4628,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,(R Z5990 u28 28),Z909,Z909⟩,⟨Z2180,Z7101,Z2180,Z2180⟩,Z3522⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1224 120),Z6334,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z7309,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,Z3760⟩,⟨⟨(R u76 Z575 76),(R (R Z5213 u91 91) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1579,Z6694,Z1579,Z1579⟩,⟨(R u57 Z2946 57),(R Z7588 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4114⟩,⟨⟨Z693,(R (R Z5475 u91 91) u107 107),Z693,Z693⟩,⟨(R u100 Z1853 100),Z6923,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z3323,Z7787,Z3323,Z3323⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4911 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z6067,Z1044,Z1044⟩,⟨Z2215,Z7158,Z2215,Z2215⟩,Z3575⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),Z6425,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2541 121),Z7363,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3839⟩,⟨⟨(R u76 Z591 76),Z5286,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1643,Z6800,Z1643,Z1643⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7646 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R u7 Z720 7),Z5545,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1869 100),Z6957,(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z3375,(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4446,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z787,(R (R Z5646 u115 115) u127 127),Z787,Z787⟩,⟨(R u7 Z1986 7),Z7005,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3443⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4958 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1100 u30 30),Z6182,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2325,(R Z7248 u28 28),Z2325,Z2325⟩,Z3645⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,(R Z6538 u28 28),Z1476,Z1476⟩,⟨(R Z2634 u55 55),Z7456,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3881⟩,⟨⟨Z631,(R Z5380 u90 90),Z631,Z631⟩,⟨Z1712,Z6871,Z1712,Z1712⟩,⟨(R (R Z3093 u28 28) u64 64),Z7719,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4592 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R (R Z5802 u107 107) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2117 121),Z7062,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3489⟩,⟨⟨(R u7 Z302 7),(R Z5012 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),Z6271,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2402 48),Z7288,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3718⟩,⟨⟨Z484,(R (R Z5170 u20 20) u84 84),Z484,Z484⟩,⟨Z1553,Z6610,Z1553,Z1553⟩,⟨(R u120 (R u119 Z2911 119) 120),(R Z7525 u28 28),(R u120 (R u119 Z2911 119) 120),(R u120 (R u119 Z2911 119) 120)⟩,(R Z4064 u91 91)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5426 u91 91) u115 115),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1782,Z6897,Z1782,Z1782⟩,⟨(R u126 Z3206 126),(R Z7756 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4648 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z6006,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2187,Z7122,Z2187,Z2187⟩,Z3545⟩,⟨⟨(R u7 Z335 7),(R (R Z5067 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R Z6362 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2472 48),Z7323,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3776⟩,⟨⟨(R u76 Z579 76),(R Z5230 u115 115),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1603 u87 87) u127 127),Z6716,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u121 Z2951 121),Z7601,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4119 u127 127)⟩,⟨⟨Z700,(R Z5482 u91 91),Z700,Z700⟩,⟨(R u100 Z1857 100),Z6928,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z3333,Z7794,Z3333,Z3333⟩,(R Z4319 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4916 u20 20) u84 84) u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1056 117),Z6079,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u48 Z2248 48),Z7174,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3593⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5092 u20 20) u84 84) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,Z6434,Z1358,Z1358⟩,⟨Z2560,Z7371,Z2560,Z2560⟩,Z3859⟩,⟨⟨(R u76 Z595 76),(R Z5312 u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1654 u128 128),Z6820,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7661,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩,⟨⟨(R u71 Z733 71),(R Z5557 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u117 Z1914 117),Z6967,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3384,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4464,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z798,(R Z5759 u107 107),Z798,Z798⟩,⟨Z2030,Z7022,Z2030,Z2030⟩,Z3449⟩,⟨⟨Z247,Z4969,Z247,Z247⟩,⟨Z1105,Z6202,Z1105,Z1105⟩,⟨Z2336,Z7258,Z2336,Z2336⟩,Z3665⟩,⟨⟨Z440,(R (R Z5125 u20 20) u84 84),Z440,Z440⟩,⟨(R Z1495 u125 125),(R Z6547 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),Z7468,(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩,Z3886⟩,⟨⟨Z638,(R (R (R Z5385 u90 90) u107 107) u115 115),Z638,Z638⟩,⟨(R u38 Z1731 38),Z6885,(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨Z3106,(R Z7734 u28 28),Z3106,Z3106⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4602 u107 107) u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z871,(R Z5827 u127 127),Z871,Z871⟩,⟨Z2136,Z7070,Z2136,Z2136⟩,Z3500⟩,⟨⟨(R u7 Z309 7),(R Z5023 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),(R Z6310 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2407 48),(R Z7297 u28 28),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3733⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5182 u20 20) u84 84) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1559,Z6638,Z1559,Z1559⟩,⟨(R u57 Z2938 57),Z7546,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4083⟩,⟨⟨Z680,(R Z5437 u91 91),Z680,Z680⟩,⟨(R (R (R Z1817 u103 103) u107 107) u115 115),Z6905,(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R (R Z1817 u103 103) u107 107) u115 115)⟩,⟨(R (R Z3233 u55 55) u64 64),Z7773,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩,(R Z4282 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4692 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),Z6030,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2194,(R Z7134 u28 28),Z2194,Z2194⟩,Z3563⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),Z6377,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z7337,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3789⟩,⟨⟨(R u76 Z583 76),Z5239,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1614,Z6733,Z1614,Z1614⟩,⟨(R u121 Z2956 121),Z7615,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨Z704,(R (R Z5508 u91 91) u127 127),Z704,Z704⟩,⟨(R u100 Z1861 100),(R Z6936 u28 28),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z3351,Z7828,Z3351,Z3351⟩,(R (R Z4334 u91 91) u107 107)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4932 u115 115),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1076,Z6094,Z1076,Z1076⟩,⟨(R u100 (R u76 Z2283 76) 100),Z7185,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3609⟩,⟨⟨Z387,(R (R (R (R Z5097 u20 20) u84 84) u91 91) u115 115),Z387,Z387⟩,⟨(R Z1364 u28 28),Z6470,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2576,Z7383,Z2576,Z2576⟩,Z3863⟩,⟨⟨Z599,(R (R Z5325 u90 90) u91 91),Z599,Z599⟩,⟨Z1659,(R Z6839 u28 28),Z1659,Z1659⟩,⟨(R u57 Z3020 57),Z7675,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4167 u20 20) u84 84)⟩,⟨⟨(R u71 Z742 71),(R (R Z5580 u115 115) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u38 Z1928 38),Z6976,(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3390,(R Z4387 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4556 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R Z5767 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2083,Z7031,Z2083,Z2083⟩,Z3455⟩,⟨⟨Z285,Z4977,Z285,Z285⟩,⟨Z1116,Z6222,Z1116,Z1116⟩,⟨(R Z2345 u125 125),Z7263,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3675⟩,⟨⟨Z459,(R (R (R Z5152 u20 20) u84 84) u115 115),Z459,Z459⟩,⟨(R Z1499 u125 125),(R Z6562 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u120 (R u100 Z2709 100) 120),Z7475,(R u120 (R u100 Z2709 100) 120),(R u120 (R u100 Z2709 100) 120)⟩,Z3967⟩,⟨⟨Z647,(R Z5395 u90 90),Z647,Z647⟩,⟨(R u100 Z1752 100),Z6889,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z3123 u128 128),(R Z7738 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩,Z4247⟩⟩,⟨⟨⟨Z35,(R (R Z4618 u107 107) u127 127),Z35,Z35⟩,⟨Z884,Z5958,Z884,Z884⟩,⟨(R Z2159 u46 46),Z7076,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3506⟩,⟨⟨(R u7 Z317 7),(R Z5046 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1206 u56 56),Z6325,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z7302,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,Z3739⟩,⟨⟨(R u76 Z520 76),(R Z5198 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1564,Z6658,Z1564,Z1564⟩,⟨(R u57 Z2942 57),Z7562,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4088 u107 107)⟩,⟨⟨Z686,(R Z5465 u91 91),Z686,Z686⟩,⟨(R u100 Z1849 100),Z6919,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z3319,Z7780,Z3319,Z3319⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z969 u87 87) u91 91) u115 115),Z6043,(R (R (R Z969 u87 87) u91 91) u115 115),(R (R (R Z969 u87 87) u91 91) u115 115)⟩,⟨Z2204,Z7146,Z2204,Z2204⟩,Z3569⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6386,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u57 Z2516 57),(R Z7353 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3830⟩,⟨⟨(R u76 Z587 76),Z5269,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1633,Z6761,Z1633,Z1633⟩,⟨(R u121 Z2963 121),Z7627,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4131 u20 20) u84 84) u91 91)⟩,⟨⟨(R u7 Z713 7),Z5515,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1865 100),Z6941,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z3357,Z7837,Z3357,Z3357⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z4944 u90 90),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1082,Z6138,Z1082,Z1082⟩,⟨Z2306,Z7218,Z2306,Z2306⟩,Z3614⟩,⟨⟨(R u1 Z398 1),(R (R Z5105 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z6502,Z1447,Z1447⟩,⟨Z2585,Z7392,Z2585,Z2585⟩,Z3873⟩,⟨⟨Z615,(R Z5342 u90 90),Z615,Z615⟩,⟨Z1680,Z6852,Z1680,Z1680⟩,⟨(R u57 Z3030 57),Z7699,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4172 u20 20) u84 84) u115 115)⟩,⟨⟨(R u71 Z749 71),Z5611,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u38 Z1937 38),Z6986,(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3417,(R Z4418 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4435 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u48 Z778 48),Z5626,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z6999 u28 28),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,Z3428⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4953 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1092,Z6162,Z1092,Z1092⟩,⟨(R Z2319 u46 46),Z7241,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3620⟩,⟨⟨(R u65 Z418 65),(R (R Z5113 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1471 u30 30),Z6522,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2611 u118 118),Z7438,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3878⟩,⟨⟨Z626,(R (R Z5373 u90 90) u107 107),Z626,Z626⟩,⟨(R u65 Z1698 65),Z6866,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z3069 u91 91) u107 107) u115 115) u127 127),Z7714,(R (R (R (R Z3069 u91 91) u107 107) u115 115) u127 127),(R (R (R (R Z3069 u91 91) u107 107) u115 115) u127 127)⟩,(R (R (R Z4186 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4586 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z830 1),(R Z5790 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u57 Z2097 57),(R Z7058 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3471⟩,⟨⟨(R Z296 u102 102),Z4985,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1127 u118 118),Z6262,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u126 Z2393 126),Z7279,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3713⟩,⟨⟨Z473,(R (R (R Z5163 u20 20) u84 84) u107 107),Z473,Z473⟩,⟨(R u126 Z1542 126),Z6579,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2790 62),Z7495,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4060 u90 90)⟩,⟨⟨Z654,(R Z5421 u91 91),Z654,Z654⟩,⟨Z1776,Z6894,Z1776,Z1776⟩,⟨(R u62 Z3188 62),(R Z7751 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4643,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5998,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2183,Z7109,Z2183,Z2183⟩,Z3524⟩,⟨⟨(R u71 Z327 71),(R (R Z5060 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1228 120),Z6338,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u48 Z2459 48),Z7311,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3762⟩,⟨⟨(R u76 Z576 76),(R Z5216 u91 91),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1582,Z6702,Z1582,Z1582⟩,⟨(R u57 Z2947 57),(R Z7591 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4115⟩,⟨⟨Z695,(R (R (R Z5476 u91 91) u107 107) u115 115),Z695,Z695⟩,⟨(R u100 Z1854 100),Z6925,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z3324,Z7788,Z3324,Z3324⟩,(R (R Z4312 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u53 53),Z6070,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2242,Z7159,Z2242,Z2242⟩,Z3579⟩,⟨⟨(R u71 Z364 71),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6426,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2542 121),Z7364,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3841⟩,⟨⟨(R u76 Z592 76),Z5301,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1644,Z6804,Z1644,Z1644⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7648 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4151 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),Z5549,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1870 100),Z6959,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z3376,(R (R Z4366 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4447,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z790 76),(R Z5652 u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u7 Z1990 7),Z7007,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3445⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4960 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1101 u30 30),Z6186,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2326,(R Z7251 u28 28),Z2326,Z2326⟩,Z3647⟩,⟨⟨(R u65 Z427 65),(R (R Z5119 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1481,(R Z6542 u28 28),Z1481,Z1481⟩,⟨Z2666,Z7457,Z2666,Z2666⟩,Z3882⟩,⟨⟨Z632,(R (R Z5381 u90 90) u127 127),Z632,Z632⟩,⟨(R u38 Z1717 38),Z6878,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7720,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4598 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R (R Z5806 u107 107) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2119 121),Z7063,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3491⟩,⟨⟨(R u7 Z304 7),Z5013,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),Z6282,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 Z2403 48),Z7290,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3719⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5171 u20 20) u84 84) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1554,Z6614,Z1554,Z1554⟩,⟨(R u120 (R u119 Z2914 119) 120),Z7533,(R u120 (R u119 Z2914 119) 120),(R u120 (R u119 Z2914 119) 120)⟩,Z4067⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5429 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1787 u36 36),Z6898,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 Z3209 126),(R Z7763 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4686,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z6007,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2188,(R Z7128 u28 28),Z2188,Z2188⟩,Z3546⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5068 u20 20) u84 84) u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),Z6366,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z7326,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,Z3778⟩,⟨⟨(R u76 Z580 76),Z5233,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),Z6725,(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨(R u121 Z2952 121),Z7602,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4120 u127 127)⟩,⟨⟨Z701,(R Z5486 u91 91),Z701,Z701⟩,⟨(R u100 Z1858 100),Z6930,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z3337,Z7800,Z3337,Z3337⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4919 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1058 117),Z6082,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u48 Z2254 48),Z7176,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3595⟩,⟨⟨(R u71 Z369 71),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1360,Z6438,Z1360,Z1360⟩,⟨Z2567,Z7377,Z2567,Z2567⟩,Z3860⟩,⟨⟨(R u76 Z596 76),(R (R Z5313 u90 90) u91 91),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1655 u128 128),Z6823,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7667,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4159 u20 20) u84 84)⟩,⟨⟨(R u71 Z736 71),(R (R Z5558 u107 107) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6972 u28 28),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,Z3385,Z4382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4466 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z801 76),(R (R Z5760 u107 107) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u48 (R u38 Z2032 38) 48),Z7023,(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,Z3451⟩,⟨⟨(R u38 Z262 38),(R Z4970 u107 107),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1108,Z6206,Z1108,Z1108⟩,⟨Z2339,Z7259,Z2339,Z2339⟩,Z3670⟩,⟨⟨Z446,(R (R (R Z5126 u20 20) u84 84) u127 127),Z446,Z446⟩,⟨(R Z1496 u125 125),(R Z6550 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u120 Z2703 120),Z7470,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3899⟩,⟨⟨Z641,(R (R Z5388 u90 90) u107 107),Z641,Z641⟩,⟨(R u100 Z1740 100),Z6886,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z3107,(R Z7735 u28 28),Z3107,Z3107⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4604 u107 107) u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,(R Z5837 u127 127),Z873,Z873⟩,⟨Z2145,(R Z7072 u28 28),Z2145,Z2145⟩,Z3501⟩,⟨⟨(R u7 Z314 7),(R Z5027 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,Z6314,Z1182,Z1182⟩,⟨(R u48 Z2409 48),Z7298,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3735⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5185 u20 20) u84 84) u115 115),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1560,Z6642,Z1560,Z1560⟩,⟨(R u57 Z2939 57),Z7550,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4084⟩,⟨⟨Z681,(R (R Z5438 u91 91) u115 115),Z681,Z681⟩,⟨(R u100 Z1845 100),Z6911,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z3234 u64 64),Z7776,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4730 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,Z6034,Z943,Z943⟩,⟨Z2196,Z7138,Z2196,Z2196⟩,Z3564⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1250 57),Z6378,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2507,Z7339,Z2507,Z2507⟩,Z3794⟩,⟨⟨(R u76 Z584 76),Z5241,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6742,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2957 121),Z7618,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨Z705,Z5511,Z705,Z705⟩,⟨(R u100 Z1862 100),Z6937,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z3352,Z7830,Z3352,Z3352⟩,(R (R Z4335 u91 91) u107 107)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4935,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1077,Z6114,Z1077,Z1077⟩,⟨(R u76 Z2284 76),Z7195,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3610⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),Z6471,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2579,Z7384,Z2579,Z2579⟩,Z3864⟩,⟨⟨Z602,(R (R (R Z5326 u90 90) u91 91) u127 127),Z602,Z602⟩,⟨(R u1 Z1663 1),(R Z6842 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z3021 57),Z7676,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z5586 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u38 Z1930 38),Z6978,(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z3412,Z4391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4559,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z5774 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2086 57),Z7047,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3456⟩,⟨⟨Z287,(R Z4978 u127 127),Z287,Z287⟩,⟨Z1119,Z6226,Z1119,Z1119⟩,⟨(R Z2346 u125 125),Z7274,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3677⟩,⟨⟨(R Z461 u12 12),(R (R Z5155 u20 20) u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1530 126),Z6570,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u119 (R u117 Z2757 117) 119),Z7476,(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨Z650,(R (R Z5396 u90 90) u127 127),Z650,Z650⟩,⟨(R u100 Z1753 100),Z6890,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7739 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4619 u107 107) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z885 u20 20),Z5962,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2161 u46 46),Z7077,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3517⟩,⟨⟨(R u71 Z318 71),(R (R Z5050 u115 115) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6326,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z7303,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,Z3741⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5202 u90 90),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1565,Z6674,Z1565,Z1565⟩,⟨(R u57 Z2943 57),Z7564,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4091⟩,⟨⟨Z687,(R Z5467 u91 91),Z687,Z687⟩,⟨(R u100 Z1850 100),Z6920,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z3320,Z7782,Z3320,Z3320⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z6046,Z1023,Z1023⟩,⟨Z2207,Z7152,Z2207,Z2207⟩,Z3570⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1296,Z6390,Z1296,Z1296⟩,⟨(R u57 Z2521 57),(R Z7356 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3833⟩,⟨⟨(R u76 Z588 76),Z5275,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1637,Z6764,Z1637,Z1637⟩,⟨(R (R u121 Z2964 121) u125 125),Z7628,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩,⟨⟨(R u7 Z714 7),(R Z5516 u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1866 100),Z6942,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z3359,Z7849,Z3359,Z3359⟩,(R Z4347 u91 91)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4946 u90 90),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1083,Z6142,Z1083,Z1083⟩,⟨Z2308,Z7221,Z2308,Z2308⟩,Z3615⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1461,Z6506,Z1461,Z1461⟩,⟨Z2586,Z7399,Z2586,Z2586⟩,Z3874⟩,⟨⟨Z620,(R Z5344 u90 90),Z620,Z620⟩,⟨(R u65 Z1689 65),Z6853,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z3031 57),Z7701,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4181 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),Z5615,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u38 Z1940 38),Z6988,(R u38 Z1940 38),(R u38 Z1940 38)⟩,Z3422,(R Z4419 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4438,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z779 u12 12),Z5630,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1981 7),Z7002,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3430⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4956 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1095,Z6174,Z1095,Z1095⟩,⟨(R Z2320 u46 46),Z7242,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3627⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1472 u30 30),Z6526,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2612 u118 118),(R Z7447 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3879⟩,⟨⟨Z628,(R Z5374 u90 90),Z628,Z628⟩,⟨(R u65 Z1703 65),Z6869,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z3071,Z7715,Z3071,Z3071⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4587 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z5794 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2100 57),Z7059,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3472⟩,⟨⟨(R Z297 u102 102),Z4989,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1128 u118 118),Z6266,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2396 u102 102) u112 112),Z7280,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3715⟩,⟨⟨(R u76 Z479 76),(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1546 126),Z6586,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7506,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,(R Z4062 u91 91)⟩,⟨⟨Z657,(R (R Z5422 u91 91) u107 107),Z657,Z657⟩,⟨Z1777,Z6895,Z1777,Z1777⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7754 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4646 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z6002,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2185,Z7112,Z2185,Z2185⟩,Z3528⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R (R Z5063 u20 20) u84 84),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R (R Z1229 u84 84) u87 87),Z6350,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u48 Z2461 48),Z7314,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3763⟩,⟨⟨(R u76 Z577 76),(R Z5220 u91 91),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1600 u87 87) u91 91),Z6713,(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u57 Z2948 57),(R Z7593 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4116⟩,⟨⟨Z696,(R (R Z5479 u91 91) u107 107),Z696,Z696⟩,⟨(R u100 Z1855 100),Z6926,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z3325,Z7791,Z3325,Z3325⟩,(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4913 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1047 u53 53),Z6077,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u48 Z2243 48),Z7160,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3589⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1353,Z6427,Z1353,Z1353⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7366,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3854⟩,⟨⟨(R u76 Z593 76),(R Z5302 u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1646,Z6809,Z1646,Z1646⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7654,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z5550 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,Z6962,Z1871,Z1871⟩,Z3378,(R (R Z4367 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4462,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),(R Z5755 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u7 Z1992 7),Z7010,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3446⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4965 u91 91) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1102 u30 30),Z6190,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2330,(R Z7253 u28 28),Z2330,Z2330⟩,Z3649⟩,⟨⟨(R u65 Z430 65),(R (R Z5121 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,(R Z6545 u28 28),Z1485,Z1485⟩,⟨Z2668,Z7458,Z2668,Z2668⟩,Z3883⟩,⟨⟨Z635,(R (R Z5382 u90 90) u107 107),Z635,Z635⟩,⟨(R u38 Z1718 38),Z6879,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7727,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4213⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4599 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5810 u107 107) u115 115) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2126 121),Z7064,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3495⟩,⟨⟨(R u7 Z305 7),Z5019,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z6294,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2404 48),Z7294,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3722⟩,⟨⟨Z493,(R (R (R Z5178 u20 20) u84 84) u115 115),Z493,Z493⟩,⟨Z1557,Z6618,Z1557,Z1557⟩,⟨(R u120 Z2923 120),Z7537,(R u120 Z2923 120),(R u120 Z2923 120)⟩,Z4070⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5433 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1788 u36 36),Z6899,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7769,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4687,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,Z6014,Z935,Z935⟩,⟨Z2191,(R Z7131 u28 28),Z2191,Z2191⟩,Z3547⟩,⟨⟨(R u7 Z337 7),(R (R Z5071 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1244 57),Z6370,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z7332,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3780⟩,⟨⟨(R u76 Z581 76),(R Z5234 u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),Z6727,(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨(R u121 Z2953 121),Z7612,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z702,(R (R Z5498 u91 91) u127 127),Z702,Z702⟩,⟨(R u100 Z1859 100),Z6933,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z3339,Z7820,Z3339,Z3339⟩,(R Z4331 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1067 117),Z6087,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2266 u12 12) u36 36),Z7179,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3596⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1361,(R Z6454 u28 28),Z1361,Z1361⟩,⟨Z2572,Z7379,Z2572,Z2572⟩,Z3861⟩,⟨⟨(R u76 Z597 76),(R (R Z5319 u90 90) u91 91),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1656 u128 128),Z6830,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z3018,Z7673,Z3018,Z3018⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R u71 Z739 71),Z5560,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u38 Z1925 38),Z6973,(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3386,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4467 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z808 u112 112),Z5762,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u48 (R u38 Z2045 38) 48),Z7024,(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,Z3452⟩,⟨⟨(R u38 Z267 38),Z4971,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1113,Z6214,Z1113,Z1113⟩,⟨(R Z2342 u125 125),Z7261,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3672⟩,⟨⟨Z450,(R (R (R Z5148 u20 20) u84 84) u107 107),Z450,Z450⟩,⟨(R Z1497 u125 125),(R Z6554 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u120 (R u100 Z2704 100) 120),Z7471,(R u120 (R u100 Z2704 100) 120),(R u120 (R u100 Z2704 100) 120)⟩,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨Z644,(R (R (R Z5389 u90 90) u107 107) u127 127),Z644,Z644⟩,⟨(R u100 Z1741 100),Z6887,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z3118 u128 128),(R Z7736 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4614 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R (R Z5868 u115 115) u127 127),Z882,Z882⟩,⟨Z2151,Z7073,Z2151,Z2151⟩,Z3503⟩,⟨⟨(R u7 Z315 7),(R (R Z5028 u107 107) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1196,Z6318,Z1196,Z1196⟩,⟨Z2412,Z7300,Z2412,Z2412⟩,Z3737⟩,⟨⟨(R Z518 u12 12),(R (R (R (R Z5186 u20 20) u84 84) u115 115) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1562,Z6646,Z1562,Z1562⟩,⟨(R u57 Z2940 57),Z7555,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4086 u107 107)⟩,⟨⟨Z682,(R Z5441 u91 91),Z682,Z682⟩,⟨(R u100 Z1846 100),Z6913,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z3317,Z7778,Z3317,Z3317⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4731 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z6038,(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨Z2198,Z7139,Z2198,Z2198⟩,Z3566⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),Z6379,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2509 57),Z7340,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3800⟩,⟨⟨(R u76 Z585 76),Z5245,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6757,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2961 121),Z7619,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5512 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1863 100),Z6939,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z3353,Z7833,Z3353,Z3353⟩,(R (R Z4336 u91 91) u107 107)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4936 u127 127),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1079,Z6126,Z1079,Z1079⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7196,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3611⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5101 u20 20) u84 84) u91 91) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1439 76),Z6474,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2581,Z7385,Z2581,Z2581⟩,Z3866⟩,⟨⟨Z609,(R Z5338 u90 90),Z609,Z609⟩,⟨(R u1 Z1666 1),Z6849,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z3022 57),(R Z7688 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4170 u20 20) u84 84) u115 115)⟩,⟨⟨(R u71 Z746 71),(R Z5608 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u38 Z1931 38),Z6979,(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3413,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4567,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z5778 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2089 57),Z7050,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3458⟩,⟨⟨Z290,Z4981,Z290,Z290⟩,⟨(R Z1124 u118 118),Z6238,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2347 u125 125),Z7275,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3707⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5156 u20 20) u84 84) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1535 126),Z6574,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u119 (R u117 Z2761 117) 119),Z7477,(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨Z651,(R Z5406 u90 90),Z651,Z651⟩,⟨(R u100 Z1754 100),(R Z6891 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7742 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4254 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4620 u107 107) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z887 u20 20),Z5970,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2162 u46 46),Z7078,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3519⟩,⟨⟨(R u71 Z319 71),(R Z5056 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,Z6327,Z1222,Z1222⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z7307,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,Z3756⟩,⟨⟨(R u76 Z573 76),(R Z5206 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1566,Z6678,Z1566,Z1566⟩,⟨(R u57 Z2944 57),Z7572,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4099⟩,⟨⟨Z689,(R Z5471 u91 91),Z689,Z689⟩,⟨(R u100 Z1851 100),Z6921,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z3321,Z7783,Z3321,Z3321⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z4907 u20 20) u84 84),Z88,Z88⟩,⟨Z1025,(R Z6062 u28 28),Z1025,Z1025⟩,⟨Z2210,Z7154,Z2210,Z2210⟩,Z3572⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6394,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2522 57),(R Z7358 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3835⟩,⟨⟨(R u76 Z589 76),(R Z5276 u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1638,Z6773,Z1638,Z1638⟩,⟨Z2965,Z7637,Z2965,Z2965⟩,(R (R Z4135 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),Z5519,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1867 100),Z6947,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z3372,(R Z4348 u91 91)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4950 u90 90),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1086,Z6150,Z1086,Z1086⟩,⟨Z2310,Z7223,Z2310,Z2310⟩,Z3616⟩,⟨⟨(R u1 Z404 1),(R (R Z5107 u20 20) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1464,Z6509,Z1464,Z1464⟩,⟨Z2602,Z7405,Z2602,Z2602⟩,Z3875⟩,⟨⟨Z621,(R Z5346 u90 90),Z621,Z621⟩,⟨(R u65 Z1692 65),Z6854,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z3032 57),Z7703,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨Z754,(R Z5616 u127 127),Z754,Z754⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z6992 u28 28),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,Z3424,Z4430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4439,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z785 76),(R Z5642 u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u7 Z1984 7),Z7003,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3441⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4957 u91 91) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u30 30),Z6178,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2323,Z7245,Z2323,Z2323⟩,Z3642⟩,⟨⟨(R u65 Z422 65),(R (R Z5117 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1475,(R Z6534 u28 28),Z1475,Z1475⟩,⟨Z2623,Z7455,Z2623,Z2623⟩,Z3880⟩,⟨⟨Z629,(R Z5376 u90 90),Z629,Z629⟩,⟨(R u65 Z1704 65),Z6870,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z3092 u64 64),Z7718,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4590 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R (R Z5795 u107 107) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2115 121),Z7061,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3473⟩,⟨⟨(R Z298 u102 102),(R Z4990 u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1132 7),Z6269,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2401,Z7287,Z2401,Z2401⟩,Z3716⟩,⟨⟨(R u76 Z481 76),(R (R Z5166 u20 20) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1547 u90 90),Z6590,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u120 (R u119 Z2910 119) 120),Z7513,(R u120 (R u119 Z2910 119) 120),(R u120 (R u119 Z2910 119) 120)⟩,(R Z4063 u91 91)⟩,⟨⟨Z663,(R Z5425 u91 91),Z663,Z663⟩,⟨Z1779,Z6896,Z1779,Z1779⟩,⟨(R u126 Z3205 126),(R Z7755 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4647 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z913 u84 84),Z6005,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2186,Z7114,Z2186,Z2186⟩,Z3531⟩,⟨⟨Z334,(R (R (R Z5064 u20 20) u84 84) u107 107),Z334,Z334⟩,⟨Z1235,Z6354,Z1235,Z1235⟩,⟨(R u48 Z2463 48),Z7320,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3775⟩,⟨⟨(R u76 Z578 76),(R Z5226 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),Z6715,(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R u121 Z2949 121),Z7599,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4118 u127 127)⟩,⟨⟨Z699,(R (R (R Z5480 u91 91) u107 107) u127 127),Z699,Z699⟩,⟨(R u100 Z1856 100),Z6927,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z3326,Z7792,Z3326,Z3326⟩,(R Z4318 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4915 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u53 53),Z6078,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2245,Z7167,Z2245,Z2245⟩,Z3591⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1355,Z6430,Z1355,Z1355⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7367,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3858⟩,⟨⟨(R u76 Z594 76),(R (R Z5306 u115 115) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1649,Z6812,Z1649,Z1649⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7658,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨(R u7 Z725 7),(R Z5553 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1897 u53 53),Z6965,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3382,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4463,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z796 76),(R (R Z5756 u107 107) u115 115),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u7 Z1995 7),Z7016,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3447⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4966,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R Z6194 u28 28),Z1103,Z1103⟩,⟨Z2332,(R Z7254 u28 28),Z2332,Z2332⟩,Z3651⟩,⟨⟨Z436,(R (R (R Z5122 u20 20) u84 84) u115 115),Z436,Z436⟩,⟨Z1487,(R Z6546 u28 28),Z1487,Z1487⟩,⟨(R (R Z2690 u20 20) u36 36),Z7459,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3885⟩,⟨⟨Z637,(R (R Z5384 u90 90) u107 107),Z637,Z637⟩,⟨(R u38 Z1729 38),Z6884,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z3105,Z7728,Z3105,Z3105⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4600 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R (R Z5816 u107 107) u127 127),Z864,Z864⟩,⟨(R u121 Z2128 121),Z7069,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3498⟩,⟨⟨(R u7 Z306 7),(R Z5020 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),Z6306,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2406 48),Z7295,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3732⟩,⟨⟨Z512,(R (R Z5181 u20 20) u84 84),Z512,Z512⟩,⟨Z1558,Z6622,Z1558,Z1558⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z7540,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩,Z4071⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5434 u91 91) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1789 u36 36),Z6901,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z3232 u55 55) u64 64),Z7770,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4691 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),Z6018,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2193,(R Z7132 u28 28),Z2193,Z2193⟩,Z3550⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1245 57),Z6374,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z7334,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,Z3782⟩,⟨⟨(R u76 Z582 76),Z5237,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1606,Z6732,Z1606,Z1606⟩,⟨(R u121 Z2955 121),Z7614,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z703,(R (R (R Z5502 u91 91) u115 115) u127 127),Z703,Z703⟩,⟨(R u100 Z1860 100),Z6934,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z3341,Z7827,Z3341,Z3341⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨Z141,Z4931,Z141,Z141⟩,⟨(R Z1070 u87 87),Z6090,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u100 Z2282 100),Z7182,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3606⟩,⟨⟨Z386,(R (R (R Z5096 u20 20) u84 84) u91 91),Z386,Z386⟩,⟨(R Z1363 u28 28),Z6469,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2573,Z7380,Z2573,Z2573⟩,Z3862⟩,⟨⟨(R u76 Z598 76),(R (R Z5321 u90 90) u91 91),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1658 u128 128),Z6833,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z3019 57),Z7674,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4165 u20 20) u84 84)⟩,⟨⟨(R u71 Z740 71),(R Z5576 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u38 Z1927 38),Z6975,(R u38 Z1927 38),(R u38 Z1927 38)⟩,Z3388,(R Z4386 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4554 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,Z5766,Z811,Z811⟩,⟨(R u120 (R u100 Z2075 100) 120),Z7025,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,Z3454⟩,⟨⟨Z268,Z4973,Z268,Z268⟩,⟨Z1114,Z6218,Z1114,Z1114⟩,⟨(R Z2344 u125 125),Z7262,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3674⟩,⟨⟨Z457,(R (R Z5151 u20 20) u84 84),Z457,Z457⟩,⟨(R Z1498 u125 125),(R Z6558 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u100 Z2706 100),Z7474,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3919⟩,⟨⟨Z646,(R Z5391 u90 90),Z646,Z646⟩,⟨Z1746,Z6888,Z1746,Z1746⟩,⟨(R Z3120 u128 128),(R Z7737 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4615 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z883,Z5891,Z883,Z883⟩,⟨(R Z2157 u46 46),Z7075,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3505⟩,⟨⟨(R u7 Z316 7),Z5034,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6322,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2413,Z7301,Z2413,Z2413⟩,Z3738⟩,⟨⟨Z519,(R (R (R Z5192 u20 20) u84 84) u127 127),Z519,Z519⟩,⟨Z1563,Z6654,Z1563,Z1563⟩,⟨(R u57 Z2941 57),Z7561,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4087 u107 107)⟩,⟨⟨Z683,(R (R Z5464 u91 91) u107 107),Z683,Z683⟩,⟨(R u100 Z1848 100),Z6918,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z3318,Z7779,Z3318,Z3318⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4904 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R Z968 u84 84) u87 87) u91 91) u115 115),Z6042,(R (R (R (R Z968 u84 84) u87 87) u91 91) u115 115),(R (R (R (R Z968 u84 84) u87 87) u91 91) u115 115)⟩,⟨Z2202,Z7141,Z2202,Z2202⟩,Z3568⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),Z6382,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2515 57),Z7347,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3823⟩,⟨⟨(R u76 Z586 76),(R Z5268 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6758,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2962 121),Z7620,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4130 u20 20) u84 84) u91 91)⟩,⟨⟨(R u7 Z710 7),Z5513,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1864 100),Z6940,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z3355,Z7834,Z3355,Z3355⟩,(R Z4339 u91 91)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z4942 u90 90),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1080,(R Z6130 u28 28),Z1080,Z1080⟩,⟨Z2295,Z7209,Z2295,Z2295⟩,Z3613⟩,⟨⟨(R u1 Z396 1),(R (R Z5102 u20 20) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6494 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2582,Z7386,Z2582,Z2582⟩,Z3868⟩,⟨⟨Z611,(R (R Z5339 u90 90) u127 127),Z611,Z611⟩,⟨(R u1 Z1672 1),Z6850,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z3029 57),(R Z7691 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4171 u20 20) u84 84) u115 115)⟩,⟨⟨(R u71 Z748 71),Z5609,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u38 Z1936 38),Z6983,(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z3415,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4582,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R (R Z5782 u115 115) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u57 Z2091 57),Z7055,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3469⟩,⟨⟨Z294,(R Z4982 u107 107),Z294,Z294⟩,⟨(R Z1125 u118 118),Z6250,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u126 Z2380 126),Z7276,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3708⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1536 126),Z6577,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7483,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z4058 u90 90)⟩,⟨⟨Z652,(R (R Z5407 u90 90) u127 127),Z652,Z652⟩,⟨(R Z1763 u102 102),Z6892,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7748 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4255 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4627,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,Z5971,Z897,Z897⟩,⟨Z2164,Z7089,Z2164,Z2164⟩,Z3521⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1223 120),Z6330,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z7308,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,Z3759⟩,⟨⟨(R u76 Z574 76),(R Z5212 u91 91),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1574,Z6690,Z1574,Z1574⟩,⟨(R u57 Z2945 57),Z7582,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4100⟩,⟨⟨Z692,(R (R Z5472 u91 91) u127 127),Z692,Z692⟩,⟨(R u100 Z1852 100),(R Z6922 u28 28),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z3322,Z7785,Z3322,Z3322⟩,(R (R Z4310 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4908 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1028,(R Z6063 u28 28),Z1028,Z1028⟩,⟨Z2212,Z7155,Z2212,Z2212⟩,Z3574⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z5083 u20 20) u84 84) u90 90) u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6410 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7359 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3837⟩,⟨⟨(R u76 Z590 76),(R Z5283 u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1640,Z6787,Z1640,Z1640⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7643 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),Z5543,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1868 100),Z6950,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z3373,(R Z4362 u91 91)⟩⟩,⟨⟨⟨Z194,(R (R Z4951 u90 90) u127 127),Z194,Z194⟩,⟨Z1088,Z6154,Z1088,Z1088⟩,⟨(R Z2316 u46 46),Z7224,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3618⟩,⟨⟨(R u1 Z405 1),(R (R Z5109 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1469 u30 30),Z6511,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2607 u118 118),Z7417,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3876⟩,⟨⟨Z623,(R Z5350 u90 90),Z623,Z623⟩,⟨(R u65 Z1694 65),Z6857,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z3033 57),Z7706,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨Z758,(R Z5619 u107 107),Z758,Z758⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z6995 u28 28),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,Z3425,Z4431⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25075 ok25075)
