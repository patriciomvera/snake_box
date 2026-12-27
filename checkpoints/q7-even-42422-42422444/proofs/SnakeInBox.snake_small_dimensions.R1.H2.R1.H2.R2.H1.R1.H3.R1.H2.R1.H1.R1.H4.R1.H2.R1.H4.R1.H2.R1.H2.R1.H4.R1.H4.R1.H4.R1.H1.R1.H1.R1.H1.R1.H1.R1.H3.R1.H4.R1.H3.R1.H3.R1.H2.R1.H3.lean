import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s38237 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116553870016523) (lf 57349) (lf 57349)) (node (lf 6862972516324592599178) (lf 7822320301741961707564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504387) (lf 1103464381473275916) (lf 14698504387) (lf 14698504387)) (node (lf 16040927409) (lf 972878685722574886) (lf 16040927409) (lf 16040927409))) (node (node (lf 1302673) (lf 102260353220615) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 8265096208204882935862) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544200348022960848916) (lf 1103500667102363686) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16577716415)) (node (node (lf 1777825) (lf 1008926169741606923) (lf 1777825) (lf 1777825)) (node (lf 855786745484361882) (lf 1026922976467779642) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241869909) (lf 828750301761896460) (lf 6241869909) (lf 6241869909)) (lf 3326257)) (node (node (lf 1335331) (lf 1026926274868150312) (lf 1335331) (lf 1335331)) (node (lf 46734143692867) (lf 1026930673049174088) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108474425541) (lf 7305631313796454940698) (lf 128108474425541) (lf 128108474425541)) (lf 3539291))) (node (node (node (lf 1335443) (lf 837764092583575563) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786292748) (lf 1008900880974135340) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695823) (lf 1103475377126588436) (lf 1695823) (lf 1695823)) (node (lf 13651140118577370775602) (lf 972881985465417790) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 5436219409) (lf 900825483422728203) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 1008906378935009334) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 134705745166440) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3514795)) (node (node (lf 2214813717) (lf 125351171489803) (lf 2214813717) (lf 2214813717)) (node (lf 106115691372703) (lf 8265096213702441074752) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913153249393488019486) (lf 8560145011103226118156) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3522875)) (node (node (lf 2751766563) (lf 116555078336552) (lf 2751766563) (lf 2751766563)) (node (lf 15369576645) (lf 9150566961834990714964) (lf 15369576645) (lf 15369576645)) (node (lf 108203214755541699262988326) (lf 909828290133966874) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359079))) (node (node (node (lf 13221601413) (lf 94567328956460) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 9150611975841031946284) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845519) (lf 1103500666028621846) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 891820483728162884) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 981894675969933319) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 8633941019886220738618) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930389) (lf 1103509466953613406) (lf 136904298930389) (lf 136904298930389)) (lf 3326231)) (node (node (lf 2214846487) (lf 864785690750451752) (lf 2214846487) (lf 2214846487)) (node (lf 1441187619047604256) (lf 8412724209487914467392) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12986944728738600452128) (lf 6272613642368306118676) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3227975)) (node (node (lf 1368103) (lf 1053965465221333032) (lf 1368103) (lf 1368103)) (node (lf 13826064583) (lf 1026943867054456918) (lf 13826064583) (lf 13826064583)) (node (lf 16712016073) (lf 828753601907441700) (lf 16712016073) (lf 16712016073)) (lf 3424627))) (node (node (node (lf 1155211) (lf 1008906378532012043) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 8043645207327418089526) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 1103509462792863776) (lf 6107586579) (lf 6107586579)) (lf 1121531563521933496)) (node (node (lf 12282159251) (lf 1026937269984591883) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957909034) (lf 9150539925943575281722) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357895706) (lf 8559955859918876213260) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3408169)) (node (node (lf 12819095703) (lf 1053942375476805672) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 9150539933640156676168) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 7453250299084138692628) (lf 15369789635) (lf 15369789635)) (lf 3391829)) (node (node (lf 1333122667527872548) (lf 8633895976193365557292) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 128106595147973) (lf 9150612001129799385178) (lf 128106595147973) (lf 128106595147973)) (node (lf 130857656139946) (lf 8560145024297365651492) (lf 130857656139946) (lf 130857656139946)) (lf 3416479)))) (node (node (node (node (lf 286731) (lf 119856096297000) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 8412616112101741101100) (lf 1417261) (lf 1417261)) (node (lf 129207314768067) (lf 1103473177566429196) (lf 129207314768067) (lf 129207314768067)) (node (lf 15973810352) (lf 7969885243834116915238) (lf 15973810352) (lf 15973810352))) (node (node (lf 1433739) (lf 981886982677020730) (lf 1433739) (lf 1433739)) (node (lf 12953460909) (lf 9150539923744552026166) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406036) (lf 1103512761730449446) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16510599358)) (node (node (lf 1269787) (lf 119853613269003) (lf 1269787) (lf 1269787)) (node (lf 105565801365676) (lf 1116994970223165498) (lf 105565801365676) (lf 105565801365676)) (node (lf 761941) (lf 720652911562194956) (lf 761941) (lf 761941)) (lf 3473717)) (node (node (lf 3422871587) (lf 954873077803057192) (lf 3422871587) (lf 3422871587)) (node (lf 46734143692805) (lf 1117002666804559944) (lf 46734143692805) (lf 46734143692805)) (node (lf 1099005867797004484) (lf 6125057707475405668378) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3375457))) (node (node (node (lf 1089541) (lf 900814492802809900) (lf 1089541) (lf 1089541)) (node (lf 103915728511147) (lf 1116987273641639980) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449747535) (lf 1103490770289606676) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 972886383511928902) (lf 2007219) (lf 2007219))) (node (node (lf 1319057) (lf 981890277923356683) (lf 1319057) (lf 1319057)) (node (lf 3422855189) (lf 8634103147273783115830) (lf 3422855189) (lf 3422855189)) (node (lf 48934106603593) (lf 1103500669115629636) (lf 48934106603593) (lf 48934106603593)) (lf 3195149)) (node (node (lf 6241345557) (lf 1117018059967332359) (lf 6241345557) (lf 6241345557)) (node (lf 105015911309487) (lf 9150539929242110165056) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321423) (lf 6051225691885624573972) (lf 15101321423) (lf 15101321423)) (lf 3408193)) (node (node (lf 6778331173) (lf 123151745466408) (lf 6778331173) (lf 6778331173)) (node (lf 14295801989) (lf 9150593983432754987092) (lf 14295801989) (lf 14295801989)) (node (lf 57731273498697) (lf 7969849208440028119066) (lf 57731273498697) (lf 57731273498697)) (lf 3539303))) (node (node (node (lf 188423) (lf 1116987274916986924) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 7084387493895012302902) (lf 3288719399) (lf 3288719399)) (node (lf 1513254010252492816) (lf 134702523695130) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986798647) (lf 999906875724660804) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 1026930672914726919) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 8043681238323460374586) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 6051198665889813790732) (lf 16711885013) (lf 16711885013)) (lf 3473693)) (node (node (lf 4228112411) (lf 981879282806915112) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 1026926275002662976) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958095064) (lf 7305631310497920057364) (lf 123709958095064) (lf 123709958095064)) (lf 3457353)) (node (node (lf 88859811120685952352403462) (lf 128649974825000) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 125351171489878) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930565173323) (lf 828755800930730020) (lf 59930565173323) (lf 59930565173323)) (lf 3252619))) (node (node (node (lf 1155085) (lf 100062403674123) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 8633941017687197483062) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 134702523777060) (lf 14295916691) (lf 14295916691)) (lf 1007707)) (node (node (lf 1237141) (lf 1053958870366240852) (lf 1237141) (lf 1237141)) (node (lf 105016045559987) (lf 102261427191866) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610379350171) (lf 6125012663782550487052) (lf 122610379350171) (lf 122610379350171)) (lf 3244331)) (node (node (lf 1318945) (lf 954865381221548072) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 109958008586312) (lf 5033746499) (lf 5033746499)) (node (lf 1053967672365564066) (lf 6051225692985136201750) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 3539285)) (node (node (lf 58827831861283) (lf 8043618180232095678508) (lf 58827831861283) (lf 58827831861283)) (node (lf 128107668906181) (lf 1026943867188707424) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742765) (lf 891802891542118436) (lf 7315742765) (lf 7315742765)) (lf 3539325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6845431819) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964965) (lf 954857684774584364) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832722061) (lf 134699570298892) (lf 14832722061) (lf 14832722061)) (node (lf 974931) (lf 1044936280029069354) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 1026922976333217803) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 100062403936310) (lf 1466419) (lf 1466419)) (node (lf 48934106587159) (lf 1103512761998884906) (lf 48934106587159) (lf 48934106587159)) (lf 3195139)) (node (node (lf 120407194820755) (lf 1117012563684425818) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356211743) (lf 8043681241621995257920) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305045) (lf 7010501415318493364236) (lf 15101305045) (lf 15101305045)) (lf 3408183)) (node (node (lf 15235063971) (lf 1026930672914726952) (lf 15235063971) (lf 15235063971)) (node (lf 11953940565910645915652) (lf 1026937269984608340) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099005867796758692) (lf 7010501423015074758682) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 94567328825388) (lf 4630683653) (lf 4630683653)) (node (lf 103915460059277) (lf 8634058105779951190060) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989319) (lf 1103509461987557396) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 1044946176573243466) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 105559961894923) (lf 1543675923) (lf 1543675923)) (node (lf 20669825044) (lf 9150639002936354357302) (lf 20669825044) (lf 20669825044)) (node (lf 66526426882121) (lf 1103503967784779846) (lf 66526426882121) (lf 66526426882121)) (lf 3244303)) (node (node (lf 6241394701) (lf 128652189450342) (lf 6241394701) (lf 6241394701)) (node (lf 12819325087) (lf 105559962075200) (lf 12819325087) (lf 12819325087)) (node (lf 1008928926708908190) (lf 7010456383720266088468) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522881)) (node (node (lf 125905692565667) (lf 136347495612456) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 1053958868151615572) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273269289) (lf 891813892027105312) (lf 57731273269289) (lf 57731273269289)) (lf 3457387))) (node (node (node (lf 1646725) (lf 900819990360948790) (lf 1646725) (lf 1646725)) (node (lf 4228243499) (lf 8264979114614571089974) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1103475377931894816) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 972886377069412422) (lf 2023607) (lf 2023607))) (node (node (lf 14295408787) (lf 1053952273296474184) (lf 14295408787) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 8633977048683239768122) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885001) (lf 828743704692031500) (lf 16711885001) (lf 16711885001)) (lf 3277089)) (node (node (lf 6375858207) (lf 1053936877918584872) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171361) (lf 1116998268758048832) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709823844512) (lf 8560009907512451268628) (lf 123709823844512) (lf 123709823844512)) (lf 3244363)) (node (node (lf 12215238823) (lf 7084369473998944649260) (lf 12215238823) (lf 12215238823)) (node (lf 57730333745223) (lf 136347495743574) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288176133265261609002) (lf 7305703376888051138596) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3449251))) (node (node (node (lf 11611021453) (lf 1116992771199516683) (lf 11611021453) (lf 11611021453)) (node (lf 26941189365801) (lf 8043681236124437119030) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 1103500666968145956) (lf 1744981) (lf 1744981)) (lf 893021)) (node (node (lf 1515671) (lf 123151745466379) (lf 1515671) (lf 1515671)) (node (lf 105015911276715) (lf 8412697184591615311930) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 7010456379322219577356) (lf 122610245001371) (lf 122610245001371)) (lf 3440941)) (node (node (lf 12953329823) (lf 1026922976333217832) (lf 12953329823) (lf 12953329823)) (node (lf 15235326147) (lf 8412697192288196706376) (lf 15235326147) (lf 15235326147)) (node (lf 59930430971973) (lf 828755799991205910) (lf 59930430971973) (lf 59930430971973)) (lf 3178841)) (node (node (lf 102816082665643) (lf 9150422824656682041388) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044953874296258756) (lf 1117015860944093280) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 61030076833839) (lf 8781695104366632828964) (lf 61030076833839) (lf 61030076833839)) (lf 94567328481320)))) (node (node (node (node (lf 1597573) (lf 136347495235595) (lf 1597573) (lf 1597573)) (node (lf 59926672416781) (lf 954857685848326188) (lf 59926672416781) (lf 59926672416781)) (node (lf 13557596300) (lf 1103466581033435156) (lf 13557596300) (lf 13557596300)) (node (lf 1007667) (lf 972878686393663536) (lf 1007667) (lf 1007667))) (node (node (lf 3288473613) (lf 1053944574500093963) (lf 3288473613) (lf 3288473613)) (node (lf 417811) (lf 8412697182392592056374) (lf 417811) (lf 417811)) (node (lf 52232641470487) (lf 134703463465030) (lf 52232641470487) (lf 52232641470487)) (lf 3293443)) (node (node (lf 981871590588432522) (lf 1053965465221333003) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11732412989545260630046) (lf 8633977051981774651456) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034775) (lf 828755799320117260) (lf 53332690034775) (lf 53332690034775)) (lf 3391803)) (node (node (lf 12013887651) (lf 116554004594728) (lf 12013887651) (lf 12013887651)) (node (lf 14295802051) (lf 8265123246295321624660) (lf 14295802051) (lf 14295802051)) (node (lf 61029808365639) (lf 6494019610548032061466) (lf 61029808365639) (lf 61029808365639)) (lf 3424613))) (node (node (node (lf 1351813) (lf 1008900880973791243) (lf 1351813) (lf 1351813)) (node (lf 103915460010125) (lf 8634085127377715462188) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 1103473178237517846) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 1071975470918910040) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 954873077803057159) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 8043645209526441345082) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 134705744511056) (lf 66526963769417) (lf 66526963769417)) (lf 3162391)) (node (node (lf 1279072873453092876) (lf 1117021358502264843) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1581121) (lf 8412697187890150195264) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 693635711844433940) (lf 53332689952801) (lf 53332689952801)) (lf 3260741)) (node (node (lf 1026915284114751620) (lf 1053962166686400552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 1026940568519524438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 7305793446681575456800) (lf 66527500509225) (lf 66527500509225)) (lf 3342703))) (node (node (node (lf 106507) (lf 100061329932299) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 9150422830154240180278) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 1103490771094913056) (lf 6107619411) (lf 6107619411)) (lf 206716307161176)) (node (node (lf 10256632915856606773254) (lf 116557561380948) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 8265096210403906191418) (lf 16711688377) (lf 16711688377)) (node (lf 51133398278171) (lf 7453151215494289850380) (lf 51133398278171) (lf 51133398278171)) (lf 3227943)) (node (node (lf 14966595743) (lf 981884780365135912) (lf 14966595743) (lf 14966595743)) (node (lf 869299194305118368) (lf 8265096218100487585864) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6778806339) (lf 7305649324896429572116) (lf 6778806339) (lf 6778806339)) (lf 3260753)) (node (node (lf 57727649128487) (lf 8043600165833586163756) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333810761) (lf 8634085152666482901082) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411962059) (lf 891813892295540772) (lf 131407411962059) (lf 131407411962059)) (lf 3187075))) (node (node (node (lf 139271) (lf 900822189384204346) (lf 139271) (lf 139271)) (node (lf 35737416572945) (lf 8633977046484216512566) (lf 35737416572945) (lf 35737416572945)) (node (lf 48933972254741) (lf 855775196920397862) (lf 48933972254741) (lf 48933972254741)) (lf 1810621)) (node (node (lf 1515669) (lf 9328967766) (lf 1515669) (lf 1515669)) (node (lf 855787295844221098) (lf 8412724206189379584058) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 990912328639266970) (lf 7969687071156861091852) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178801)) (node (node (lf 15100813457) (lf 900825483422728232) (lf 15100813457) (lf 15100813457)) (node (lf 14161633475) (lf 8412724213885960978504) (lf 14161633475) (lf 14161633475)) (node (lf 13134568226422340206628) (lf 6272613645666841002010) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3391835)) (node (node (lf 129205167038635) (lf 8412580083304722071596) (lf 129205167038635) (lf 129205167038635)) (node (lf 12175328513094792527882) (lf 9150639028225121796196) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943791) (lf 882806693175001126) (lf 16040943791) (lf 16040943791)) (lf 102263909990440))))) (node (node (node (node (node (lf 548869) (lf 5771689995) (lf 548869) (lf 548869)) (node (lf 8633859947400709554314) (lf 900814489246040108) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246211) (lf 1103466580496564236) (lf 15772246211) (lf 15772246211)) (node (lf 1949928) (lf 999900283486847014) (lf 1949928) (lf 1949928))) (node (node (lf 1433745) (lf 102260353220619) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 8412670160794827784246) (lf 11879702701) (lf 11879702701)) (node (lf 12544200349672429617172) (lf 972868787232243750) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 16040845503)) (node (node (lf 14564139169) (lf 1008926172627337306) (lf 14564139169) (lf 14564139169)) (node (lf 12953559227) (lf 8634103149472806371386) (lf 12953559227) (lf 12953559227)) (node (lf 761947) (lf 7010483400919983849484) (lf 761947) (lf 761947)) (lf 3375413)) (node (node (lf 2617548835) (lf 105559961894952) (lf 2617548835) (lf 2617548835)) (node (lf 55530236715075) (lf 8634103157169387765832) (lf 55530236715075) (lf 55530236715075)) (node (lf 128108474425509) (lf 7453205266386399789082) (lf 128108474425509) (lf 128108474425509)) (lf 3277151))) (node (node (node (lf 1597587) (lf 837764098019508268) (lf 1597587) (lf 1597587)) (node (lf 11068532857727317475340) (lf 1026915279752052780) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465227) (lf 1103478675661520916) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 1044939579503476798) (lf 2023669) (lf 2023669))) (node (node (lf 1187981) (lf 954868679756480523) (lf 1187981) (lf 1187981)) (node (lf 12550824099) (lf 8634085132875273601078) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 134706147819630) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3547567)) (node (node (lf 2214813709) (lf 125353654534244) (lf 2214813709) (lf 2214813709)) (node (lf 12953575607) (lf 8412670166292385923136) (lf 12953575607) (lf 12953575607)) (node (lf 123710025195727) (lf 7969903243938975268876) (lf 123710025195727) (lf 123710025195727)) (lf 3326271)) (node (node (lf 6778298403) (lf 1053958868151468072) (lf 6778298403) (lf 6778298403)) (node (lf 125908377215173) (lf 8412724220483030745172) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563297027211302) (lf 972878684917268506) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408231))) (node (node (node (lf 11074183301) (lf 1053936877918584843) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580074636) (lf 1053936877919060012) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750412361) (lf 1103503964563554326) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147479) (lf 7969885260326791331908) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 981894675969933323) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 9150449853951027707962) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272277) (lf 5534689831825006821388) (lf 15101272277) (lf 15101272277)) (lf 3375389)) (node (node (lf 4228128799) (lf 900814488306286632) (lf 4228128799) (lf 4228128799)) (node (lf 175926222913568) (lf 1008911876493148224) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944727638820388896) (lf 828750302298767380) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3260743)) (node (node (lf 56628540153895) (lf 1117015860944044072) (lf 56628540153895) (lf 56628540153895)) (node (lf 13826056386) (lf 123152148201558) (lf 13826056386) (lf 13826056386)) (node (lf 136355080077512) (lf 7305658340891777351716) (lf 136355080077512) (lf 136355080077512)) (lf 3473779))) (node (node (node (lf 1269899) (lf 1008906381418037302) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 8265006136212335362102) (lf 11745452199) (lf 11745452199)) (node (lf 102157552558725185994768402) (lf 1103473179177041956) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1121531563521802424)) (node (node (lf 12282224791) (lf 1026937272601968724) (lf 12282224791) (lf 12282224791)) (node (lf 11585104751532957909018) (lf 981886979388653626) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584816600607743361050) (lf 8781316788803793485836) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3457321)) (node (node (lf 14966579351) (lf 1116992771199516712) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 981894675970048072) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 1044936278552674324) (lf 15369789603) (lf 15369789603)) (lf 3424597)) (node (node (lf 1400875) (lf 9150404810258172526636) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 1053962166686498906) (lf 13490512069) (lf 13490512069)) (node (lf 130857655943338) (lf 7305793448880598712356) (lf 130857655943338) (lf 130857655943338)) (lf 3441021)))) (node (node (node (node (lf 548875) (lf 123151745089547) (lf 548875) (lf 548875)) (node (lf 26941055131685) (lf 900814490319781932) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478159274122) (lf 1103475376589717516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1900720) (lf 8560181054193896308774) (lf 1900720) (lf 1900720))) (node (node (lf 1695883) (lf 1008908577555300359) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 981884780365398070) (lf 11879686289) (lf 11879686289)) (node (lf 9002984002601856041108) (lf 1071947979034574886) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 15973728446)) (node (node (lf 3959676955) (lf 1053962166686400523) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 9150639005135377612858) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 7969714092754625363980) (lf 15101305051) (lf 15101305051)) (lf 3506485)) (node (node (lf 11208532131) (lf 109956934729768) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021381) (lf 9150639012831959007304) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099005867797004452) (lf 6272631660065350516762) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3408225))) (node (node (node (lf 2483134469) (lf 954857684640038923) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 8265123224305089069100) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 134700107169812) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 999907981276201030) (lf 2023651) (lf 2023651))) (node (node (lf 1450129) (lf 1008911876090232843) (lf 1450129) (lf 1450129)) (node (lf 20669939748) (lf 9150611981338590085174) (lf 20669939748) (lf 20669939748)) (node (lf 66526426882133) (lf 1103509465208782916) (lf 66526426882133) (lf 66526426882133)) (lf 3326221)) (node (node (lf 6241345549) (lf 1117018059967332363) (lf 6241345549) (lf 6241345549)) (node (lf 105015911309471) (lf 981890277923536960) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321375) (lf 6125012668180596998164) (lf 15101321375) (lf 15101321375)) (lf 3440961)) (node (node (lf 6778363941) (lf 125351037157416) (lf 6778363941) (lf 6778363941)) (node (lf 15369543813) (lf 1026937270118940756) (lf 15369543813) (lf 15369543813)) (node (lf 57731273498665) (lf 6272631663363885400096) (lf 57731273498665) (lf 57731273498665)) (lf 3359083))) (node (node (node (lf 319495) (lf 837769590141796363) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 7379535399074901999670) (lf 4228259887) (lf 4228259887)) (node (lf 1513262256791076880) (lf 1103500666297057306) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986667575) (lf 1044942872669454404) (lf 7986667575) (lf 7986667575))) (node (node (lf 172051) (lf 1026930672914726923) (lf 172051) (lf 172051)) (node (lf 9076653869361651925142) (lf 8265042167208377647162) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930377) (lf 6124985642184786214924) (lf 136904298930377) (lf 136904298930377)) (lf 3490077)) (node (node (lf 6375596059) (lf 1008900880973791272) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389089) (lf 8634103152771341254720) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013431976714764448) (lf 720657309608706068) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490121)) (node (node (lf 100067236438178) (lf 136347495743528) (lf 100067236438178) (lf 100067236438178)) (node (lf 57729259987013) (lf 1053967664244621398) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930565173291) (lf 7453250307880231714852) (lf 59930565173291) (lf 59930565173291)) (lf 3375481))) (node (node (node (lf 3020038157) (lf 1053942375476805639) (lf 3020038157) (lf 3020038157)) (node (lf 16040452263) (lf 9150449851752004452406) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 1103486373316771876) (lf 14698569923) (lf 14698569923)) (lf 1007675)) (node (node (lf 1319063) (lf 1117009263874179083) (lf 1319063) (lf 1319063)) (node (lf 105016045559979) (lf 1053944574500323386) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510733373595) (lf 6272586616372495335436) (lf 121510733373595) (lf 121510733373595)) (lf 3309867)) (node (node (lf 4362346527) (lf 102260353220648) (lf 4362346527) (lf 4362346527)) (node (lf 13356277955) (lf 1053952271081717832) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 828747003898052630) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 90067113590792198824411146) (lf 8264979109117012951084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564270277) (lf 8634103170363527299168) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 7969885242734605287460) (lf 7315693613) (lf 7315693613)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 9328967720) (lf 1138821) (lf 1138821)) (node (lf 59926403964941) (lf 8043735273822407524396) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832672909) (lf 1103500665357533196) (lf 14832672909) (lf 14832672909)) (node (lf 974899) (lf 7969903260431649685546) (lf 974899) (lf 974899))) (node (node (lf 927837191354318986) (lf 1026922978950807610) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 450611) (lf 1053942375477067830) (lf 450611) (lf 450611)) (node (lf 52232775721031) (lf 134702523875376) (lf 52232775721031) (lf 52232775721031)) (lf 3227907)) (node (node (lf 120409073901723) (lf 1026943867054456843) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576148527) (lf 8265042170506912530496) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843421) (lf 7453223273088327909388) (lf 1843421) (lf 1843421)) (lf 3424567)) (node (node (lf 11476983971) (lf 109958008471592) (lf 11476983971) (lf 11476983971)) (node (lf 13490495683) (lf 116555078352980) (lf 13490495683) (lf 13490495683)) (node (lf 61029942616135) (lf 7453223280784909303834) (lf 61029942616135) (lf 61029942616135)) (lf 3539297))) (node (node (node (lf 4630814725) (lf 981879282806915083) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511141) (lf 9150566939844758159404) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 1103512760522489876) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 127555697705040) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 1053947873035026443) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 7379562422871689527354) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 1103512763877933126) (lf 53332287332425) (lf 53332287332425)) (lf 3260687)) (node (node (lf 1279039888104259596) (lf 136347495743495) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 12819292335) (lf 1053947873035206720) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 7231817312605183361044) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 125905692565637) (lf 1008926169741606952) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687883331) (lf 1117009263874326612) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738633) (lf 909828290536620064) (lf 66527500738633) (lf 66527500738633)) (lf 3506539))) (node (node (node (lf 1646737) (lf 954863182198259719) (lf 1646737) (lf 1646737)) (node (lf 7449468971) (lf 8412553067204515938358) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 134702523744288) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 1044943972181082182) (lf 2039929) (lf 2039929))) (node (node (lf 14295408773) (lf 1117002668079775816) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 9150485882748046737466) (lf 12953526455) (lf 12953526455)) (node (lf 1117015867454554312) (lf 7010429357724455305228) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326241)) (node (node (lf 10805829787) (lf 1116987273641295912) (lf 10805829787) (lf 10805829787)) (node (lf 106115557105825) (lf 9150639008433912496192) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859683) (lf 6125057704176870785044) (lf 1859683) (lf 1859683)) (lf 3178833)) (node (node (lf 100067236438178) (lf 7379517379178834346028) (lf 100067236438178) (lf 100067236438178)) (node (lf 48933703852101) (lf 1117021358502264918) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176133265261412394) (lf 7969786163542802956324) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3473785))) (node (node (node (lf 11610988677) (lf 1116992772475125814) (lf 11610988677) (lf 11610988677)) (node (lf 35737416622121) (lf 8265042165009354391606) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972369477) (lf 1103509463061299236) (lf 48933972369477) (lf 48933972369477)) (lf 208915397443676)) (node (node (lf 1777815) (lf 123154631229526) (lf 1777815) (lf 1777815)) (node (lf 105015911276699) (lf 981886980193992762) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867210) (lf 7231817308207136849932) (lf 999920078253867210) (lf 999920078253867210)) (lf 3457325)) (node (node (lf 15100813471) (lf 102261426962472) (lf 15100813471) (lf 15100813471)) (node (lf 13624729795) (lf 981894676775387208) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 1044936278686892054) (lf 57731139018789) (lf 57731139018789)) (lf 3277145)) (node (node (lf 129204361732267) (lf 7822284272944942678060) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 9150639026026098540640) (lf 1663051) (lf 1663051)) (node (lf 1648378493627121710) (lf 828755801064947750) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 100059182333963)))) (node (node (node (node (lf 1204363) (lf 136348770959400) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 8634031084182186917932) (lf 59926403915789) (lf 59926403915789)) (node (lf 14765605004) (lf 1103469879568367636) (lf 14765605004) (lf 14765605004)) (node (lf 811091) (lf 1044936280431722544) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 1053944576715079738) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 8634058111277509328950) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 16443179088) (lf 47834326425623) (lf 47834326425623)) (lf 3318163)) (node (node (lf 981886983952621706) (lf 1053965467436007520) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115691405495) (lf 9150485886046581620800) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690001999) (lf 7010555458514021908492) (lf 53332690001999) (lf 53332690001999)) (lf 3440955)) (node (node (lf 15235113123) (lf 981901273039798312) (lf 15235113123) (lf 15235113123)) (node (lf 15369543875) (lf 8412697198885266473044) (lf 15369543875) (lf 15369543875)) (node (lf 61029808136231) (lf 828755800259641370) (lf 61029808136231) (lf 61029808136231)) (lf 3457381))) (node (node (node (lf 1613957) (lf 1008900883859898412) (lf 1613957) (lf 1613957)) (node (lf 846773498580123812) (lf 9150593961442522431532) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714443) (lf 134702523662358) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 1044957171689521246) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 954873077803057163) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 8265006138411358617658) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691792317210438565960) (lf 1103503968992739416) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211543)) (node (node (lf 1279072873855746060) (lf 1117021359777448042) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 35738356162593) (lf 981890278728876096) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 7969687075554907602964) (lf 53332287299617) (lf 53332287299617)) (lf 3342661)) (node (node (lf 125355399856260) (lf 1117012562409111592) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217821735768226848774) (lf 119853613269078) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16712016101) (lf 882793493264105504) (lf 16712016101) (lf 16712016101)) (lf 3482023))) (node (node (node (lf 221195) (lf 100064886964278) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 7379562420672666271798) (lf 11879702699) (lf 11879702699)) (node (lf 5839151171) (lf 134700912476192) (lf 5839151171) (lf 5839151171)) (lf 206716307046488)) (node (node (lf 10256777031044682629126) (lf 981901273039798283) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136352328261814) (lf 8412670162993851039802) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 666609716033650700) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 10671579287) (lf 1008906378532012072) (lf 10671579287) (lf 10671579287)) (node (lf 869299194305052832) (lf 8412670170690432434248) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7181492323) (lf 738671708118220820) (lf 7181492323) (lf 7181492323)) (lf 3342673)) (node (node (lf 57727649128485) (lf 8264961094718503436332) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532535098123534404) (lf 9150593986731289870426) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 131407411962027) (lf 909828290805055524) (lf 131407411962027) (lf 131407411962027)) (lf 3219847))) (node (node (node (lf 647215) (lf 954865381221548039) (lf 647215) (lf 647215)) (node (lf 11215841098488869093392) (lf 9150485880549023481910) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51132995510293) (lf 1103490771497566246) (lf 51132995510293) (lf 51132995510293)) (lf 16376365244)) (node (node (lf 1777813) (lf 128652189450326) (lf 1777813) (lf 1777813)) (node (lf 855787295844221082) (lf 1008908577958264890) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999919527894007962) (lf 6051252709085342334988) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211569)) (node (node (lf 15101075617) (lf 954868679756480552) (lf 15101075617) (lf 15101075617)) (node (lf 15235375299) (lf 1008916274539659336) (lf 15235375299) (lf 15235375299)) (node (lf 13134550210374361710628) (lf 828750302701420570) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3440987)) (node (node (lf 129204361715875) (lf 864785693300752428) (lf 129204361715875) (lf 129204361715875)) (node (lf 13893198019) (lf 1117021358502264934) (lf 13893198019) (lf 13893198019)) (node (lf 1958095) (lf 891813892429758502) (lf 1958095) (lf 1958095)) (lf 105557411561483))))) (node (node (node (node (node (lf 548871) (lf 9328836648) (lf 548871) (lf 548871)) (node (lf 8633913991695816810634) (lf 8043681230626878980140) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15772377291) (lf 1103469879031496716) (lf 15772377291) (lf 15772377291)) (node (lf 15973810352) (lf 1044936279760633894) (lf 15973810352) (lf 15973810352))) (node (node (lf 1695889) (lf 102263910219834) (lf 1695889) (lf 1695889)) (node (lf 12953460911) (lf 954863183406465078) (lf 12953460911) (lf 12953460911)) (node (lf 119311307530389) (lf 1103503965637296166) (lf 119311307530389) (lf 119311307530389)) (lf 16510730462)) (node (node (lf 1777849) (lf 1026940568519524363) (lf 1777849) (lf 1777849)) (node (lf 12685107373) (lf 9150611983537613340730) (lf 12685107373) (lf 12685107373)) (node (lf 6510321749) (lf 7231844329804901122060) (lf 6510321749) (lf 6510321749)) (lf 3391797)) (node (node (lf 2885984291) (lf 1053947873035026472) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021443) (lf 9150611991234194735176) (lf 55531042021443) (lf 55531042021443)) (node (lf 125909316706469) (lf 720660608143589402) (lf 125909316706469) (lf 125909316706469)) (lf 3318163))) (node (node (node (lf 1597603) (lf 864785690750451723) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786243596) (lf 94564845797420) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465223) (lf 134702523645972) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 972885284000301124) (lf 2007267) (lf 2007267))) (node (node (lf 10805715085) (lf 954868683447631936) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 9150593966940080570422) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1103500668712976446) (lf 1777753) (lf 1777753)) (lf 3383707)) (node (node (lf 6241394715) (lf 1053967664244621323) (lf 6241394715) (lf 6241394715)) (node (lf 12953575599) (lf 954868680964603968) (lf 12953575599) (lf 12953575599)) (node (lf 15101321435) (lf 5682272796012252938260) (lf 15101321435) (lf 15101321435)) (lf 3350935)) (node (node (lf 3020234789) (lf 1117009263874179112) (lf 3020234789) (lf 3020234789)) (node (lf 125907571875973) (lf 1008922871609426004) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908841) (lf 1044936278955327514) (lf 1908841) (lf 1908841)) (lf 3424615))) (node (node (node (lf 13221666949) (lf 1053936880133685292) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 1116987273641771052) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 1103509462121775126) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147447) (lf 8560181070686570725444) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 981894679258415176) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 7822320309438543102010) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762026697) (lf 5682263784414951669772) (lf 136903762026697) (lf 136903762026697)) (lf 3391773)) (node (node (lf 6375612447) (lf 954857684640038952) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421881) (lf 8634085138372831739968) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025212065) (lf 7010483405318030360596) (lf 123710025212065) (lf 123710025212065)) (lf 3293511)) (node (node (lf 88858040197222780681601030) (lf 125351171489832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 1053965465221333078) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 8560036937906308562980) (lf 1925227) (lf 1925227)) (lf 3506547))) (node (node (node (lf 1400971) (lf 1026920777309929483) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 8412580088802280210486) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 747687706351681572) (lf 14698586323) (lf 14698586323)) (lf 1121530463204868280)) (node (node (lf 100615985488019) (lf 116555078336523) (lf 100615985488019) (lf 100615985488019)) (node (lf 11585104751532957843482) (lf 1008908577555529786) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825607806998102042) (lf 5682272791614206427148) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3522857)) (node (node (lf 14966841503) (lf 864793387331960872) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 1008916274136924232) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 999880487445594132) (lf 15772442819) (lf 15772442819)) (lf 3473749)) (node (node (lf 58827831877675) (lf 7379535393577343860780) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564270279) (lf 1117012562409209946) (lf 14564270279) (lf 14564270279)) (node (lf 129207784521898) (lf 882795692287361060) (lf 129207784521898) (lf 129207784521898)) (lf 3473789)))) (node (node (node (node (lf 548883) (lf 125351036780555) (lf 548883) (lf 548883)) (node (lf 26941055131661) (lf 8633977040986658373676) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832722117) (lf 134702523580428) (lf 14832722117) (lf 14832722117)) (node (lf 1007735) (lf 891813892698193962) (lf 1007735) (lf 1007735))) (node (node (lf 1433759) (lf 1008908577555300363) (lf 1433759) (lf 1433759)) (node (lf 12953460881) (lf 1008906378532274230) (lf 12953460881) (lf 12953460881)) (node (lf 9003002017000365523092) (lf 134702523826218) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162371)) (node (node (lf 6107160603) (lf 1053962168901124186) (lf 6107160603) (lf 6107160603)) (node (lf 35738356244535) (lf 7822320312737077985344) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853205) (lf 6272631652368769122316) (lf 14832853205) (lf 14832853205)) (lf 3522869)) (node (node (lf 11476967587) (lf 981894675969933352) (lf 11476967587) (lf 11476967587)) (node (lf 11953868501719538221060) (lf 981901273039814740) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9003056068993060733092) (lf 6493992588950267789338) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440993))) (node (node (node (lf 4630618117) (lf 954857688331354156) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059301) (lf 8412697176895033917484) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989323) (lf 1103500665894404116) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 1044943977549987910) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 1026926274868150283) (lf 11879587985) (lf 11879587985)) (node (lf 20669939732) (lf 1053942375477198902) (lf 20669939732) (lf 20669939732)) (node (lf 53332287348809) (lf 134703462613062) (lf 53332287348809) (lf 53332287348809)) (lf 3162383)) (node (node (lf 2214764557) (lf 1117018061242564708) (lf 2214764557) (lf 2214764557)) (node (lf 12819325111) (lf 1008911876090413120) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 6272586620770541846548) (lf 14967070927) (lf 14967070927)) (lf 3473729)) (node (node (lf 6778298373) (lf 6845808680) (lf 6778298373) (lf 6778298373)) (node (lf 125908377182341) (lf 8634103163766457532500) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755017) (lf 828752502127362080) (lf 66527500755017) (lf 66527500755017)) (lf 3391851))) (node (node (node (lf 581639) (lf 837769595577647158) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 7822257256844736544822) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 1103472079396962336) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040055) (lf 8191327254005001420868) (lf 2040055) (lf 2040055))) (node (node (lf 172037) (lf 1026930675532202056) (lf 172037) (lf 172037)) (node (lf 9076626847213796245654) (lf 8412616119798322495546) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 6272559594774731063308) (lf 15101272265) (lf 15101272265)) (lf 3522845)) (node (node (lf 4228112407) (lf 1026915279751708712) (lf 4228112407) (lf 4228112407)) (node (lf 106115691323553) (lf 9150611986836148224064) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709958095008) (lf 7969714097152671875092) (lf 123709958095008) (lf 123709958095008)) (lf 3162443)) (node (node (lf 11678310562) (lf 1117021358502264872) (lf 11678310562) (lf 11678310562)) (node (lf 48933703852103) (lf 1117018059967332438) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 828759099465662500) (lf 61030076604459) (lf 61030076604459)) (lf 3408249))) (node (node (node (lf 9887652990688889487364) (lf 1053942375476805643) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040583343) (lf 7822320307239519846454) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 1103490771363348516) (lf 14698569875) (lf 14698569875)) (lf 1007725)) (node (node (lf 12416458903) (lf 1117009265149542484) (lf 12416458903) (lf 12416458903)) (node (lf 105016045559963) (lf 1116994970223034426) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066955) (lf 6493947545257412608012) (lf 122610245066955) (lf 122610245066955)) (lf 3375405)) (node (node (lf 6510092321) (lf 981886979388424232) (lf 6510092321) (lf 6510092321)) (node (lf 13624713411) (lf 1117002666804428872) (lf 13624713411) (lf 13624713411)) (node (lf 59930162520101) (lf 828752501456273430) (lf 59930162520101) (lf 59930162520101)) (lf 3424599)) (node (node (lf 90068884478223274941366282) (lf 8412553061706957799468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638012101) (lf 9150612004428334268512) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 8560181053094384680996) (lf 1957999) (lf 1957999)) (lf 136348770959367)))) (node (node (node (node (lf 1204357) (lf 128649974317067) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 8265096202707324796972) (lf 26941055082509) (lf 26941055082509)) (node (lf 14765605060) (lf 1103503963892465676) (lf 14765605060) (lf 14765605060)) (node (lf 1007715) (lf 891813893100847152) (lf 1007715) (lf 1007715))) (node (node (lf 1187857) (lf 102261426962443) (lf 1187857) (lf 1187857)) (node (lf 483379) (lf 1116992771199778870) (lf 483379) (lf 483379)) (node (lf 52232775720983) (lf 134702926594110) (lf 52232775720983) (lf 52232775720983)) (lf 3260675)) (node (node (lf 120409073868947) (lf 1026943869671735392) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576148511) (lf 8412616123096857378880) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810645) (lf 8781388846397831544844) (lf 1810645) (lf 1810645)) (lf 3522871)) (node (node (lf 12013854883) (lf 1053952271081603112) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853827) (lf 1053958868151484500) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616103) (lf 8560027925209495666714) (lf 61029942616103) (lf 61029942616103)) (lf 3375461))) (node (node (node (lf 1155205) (lf 981879286095626284) (lf 1155205) (lf 1155205)) (node (lf 97318390243469) (lf 8412724198492798189612) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1103469879702585366) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 999917876880851032) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 1116998268757737483) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 7822284280641524072506) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 134704670638160) (lf 66526963769429) (lf 66526963769429)) (lf 3293455)) (node (node (lf 1279072873855795220) (lf 136347495743499) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 12819292319) (lf 1116998268757917760) (lf 12819292319) (lf 12819292319)) (node (lf 53332690018385) (lf 7305604288900155785236) (lf 53332690018385) (lf 53332690018385)) (lf 3178821)) (node (node (lf 94569074278532) (lf 1026940568519524392) (lf 94569074278532) (lf 94569074278532)) (node (lf 56630687948871) (lf 9150639019429028773972) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 972878685319921696) (lf 66527500738601) (lf 66527500738601)) (lf 3539307))) (node (node (node (lf 13422952580) (lf 954863182198259723) (lf 13422952580) (lf 13422952580)) (node (lf 4228243495) (lf 837769593094619190) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 101165808181280) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264484952) (lf 8560262136579375169606) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 116558232961156) (lf 116554004594695) (lf 116558232961156) (lf 116558232961156)) (node (lf 136902151184567) (lf 954865381355978810) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 7231790286609372577804) (lf 1794139) (lf 1794139)) (lf 3178789)) (node (node (lf 10805829783) (lf 900819985864507432) (lf 10805829783) (lf 10805829783)) (node (lf 106115288670369) (lf 954873077937373256) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 828752501322055700) (lf 6913040483) (lf 6913040483)) (lf 3211601)) (node (node (lf 26940786663461) (lf 7822239236948668891180) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 8412724223781565628506) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288167125515646877738) (lf 8560081973902582349860) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506553))) (node (node (node (lf 774698310208405636) (lf 864793387331960843) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605737) (lf 8412616117599299239990) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995625029) (lf 134702523793446) (lf 51132995625029) (lf 51132995625029)) (lf 2007261)) (node (node (lf 14564139159) (lf 125353654517846) (lf 14564139159) (lf 14564139159)) (node (lf 105015911211163) (lf 8634058113476532584506) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867162) (lf 7305604284502109274124) (lf 999920078253867162) (lf 999920078253867162)) (lf 3506477)) (node (node (lf 123708011454623) (lf 1053944574500093992) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161600707) (lf 8634058121173113978952) (lf 14161600707) (lf 14161600707)) (node (lf 59930162274341) (lf 6051252716781923729434) (lf 59930162274341) (lf 59930162274341)) (lf 3342681)) (node (node (lf 102815948431523) (lf 864785692227010604) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979639883) (lf 1053967664244637796) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958123) (lf 828759099599880230) (lf 1958123) (lf 1958123)) (lf 100064886702120)))) (node (node (node (node (lf 1335435) (lf 819749693805658123) (lf 1335435) (lf 1335435)) (node (lf 11068262641749675245580) (lf 9150539918246993887276) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 120959836651660) (lf 1103472078591655956) (lf 120959836651660) (lf 120959836651660)) (node (lf 811059) (lf 891817192172601406) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 1116994970222805003) (lf 3288604689) (lf 3288604689)) (node (lf 12550856883) (lf 9150566945342316298294) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 134704671424600) (lf 52232641372183) (lf 52232641372183)) (lf 3326211)) (node (node (lf 981886983751221386) (lf 1117015860944044043) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953575611) (lf 954868679890862144) (lf 12953575611) (lf 12953575611)) (node (lf 53332690001951) (lf 972878683977744396) (lf 53332690001951) (lf 53332690001951)) (lf 3473723)) (node (node (lf 8338730055520019054755) (lf 1008922871206674472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 981901273845153876) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798918) (lf 7453250302382673575962) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506533))) (node (node (node (lf 10000375941) (lf 1026915279751708683) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 1026915279886385196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 1103490770423824406) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 1071978769453793374) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 954873081494143048) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 8412580091001303466042) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987481672) (lf 1103509466550960216) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3227927)) (node (node (lf 1302559) (lf 819749693805658152) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 8634058116775067467840) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 6051252713483388846100) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162439)) (node (node (lf 1026915284114751620) (lf 1026943867054456872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113263121064130) (lf 1053962166686400598) (lf 113263121064130) (lf 113263121064130)) (node (lf 15638241481) (lf 7969876233336327274528) (lf 15638241481) (lf 15638241481)) (lf 3359091))) (node (node (node (lf 352267) (lf 981884780365135883) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 7822284278442500816950) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 1103500666699710496) (lf 5839151123) (lf 5839151123)) (lf 136904835801273)) (node (node (lf 10256777044239291965446) (lf 981901276328181844) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1531963) (lf 954865382429720634) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 7969660049559096819724) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3309863)) (node (node (lf 12819095707) (lf 1026920777309929512) (lf 12819095707) (lf 12819095707)) (node (lf 869299194036617376) (lf 954873079011115080) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7181459523) (lf 8191093040436098662420) (lf 7181459523) (lf 7181459523)) (lf 3277139)) (node (node (lf 10920940892388331929636) (lf 8412535047308448284716) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12101532535098593321030) (lf 1026940568653824090) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 131407411765419) (lf 1044936279626416164) (lf 131407411765419) (lf 131407411765419)) (lf 3375485))) (node (node (node (lf 81605370723245044590002182) (lf 954865381221548043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 954863182332723254) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544200349672429731908) (lf 891803993939427366) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 16577847519)) (node (node (lf 14564139157) (lf 136347495612427) (lf 14564139157) (lf 14564139157)) (node (lf 855787295844155546) (lf 8634085135074296856634) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810525) (lf 6125039685380314759180) (lf 1810525) (lf 1810525)) (lf 3244337)) (node (node (lf 123708011454609) (lf 105558888153128) (lf 123708011454609) (lf 123708011454609)) (node (lf 8338874188302428700867) (lf 8634085142770878251080) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134568224772871192612) (lf 7010483408616565243930) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3473755)) (node (node (lf 129205167055019) (lf 8633941012189639344172) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698537163) (lf 134704670924888) (lf 14698537163) (lf 14698537163)) (node (lf 1958063) (lf 909828290939273254) (lf 1958063) (lf 1958063)) (lf 105562444922920))))) (node (node (node (node (node (lf 155659) (lf 119852807553035) (lf 155659) (lf 155659)) (node (lf 8633913991695749628042) (lf 8265042159511796252716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314800843) (lf 1103472078054785036) (lf 129207314800843) (lf 129207314800843)) (node (lf 1949872) (lf 1071957877524906022) (lf 1949872) (lf 1949872))) (node (node (lf 1302667) (lf 981886979388424203) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 8634031089679745056822) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406084) (lf 999890384996515878) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16510730430)) (node (node (lf 972878685320429716) (lf 1026940571136852058) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953559213) (lf 1053944574500454458) (lf 12953559213) (lf 12953559213)) (node (lf 794717) (lf 7305631306099873546252) (lf 794717) (lf 794717)) (lf 3424565)) (node (node (lf 2886000675) (lf 1116998268757737512) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 1053952271081848904) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474179749) (lf 7969714100451206758426) (lf 128108474179749) (lf 128108474179749)) (lf 3342687))) (node (node (node (lf 873787397950750852) (lf 900814488306286599) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 97318390292645) (lf 1053936877918928940) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 1103486372243030036) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 1044942878038360132) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 105558888153099) (lf 11879456909) (lf 11879456909)) (node (lf 837769598262853778) (lf 1026920777444524086) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287348821) (lf 134703328395332) (lf 53332287348821) (lf 53332287348821)) (lf 3178765)) (node (node (lf 1812111373) (lf 1053967666459263076) (lf 1812111373) (lf 1812111373)) (node (lf 12953575583) (lf 8634031095177303195712) (lf 12953575583) (lf 12953575583)) (node (lf 123710025195679) (lf 6051207677487115059220) (lf 123710025195679) (lf 123710025195679)) (lf 3375425)) (node (node (lf 55528357437477) (lf 119852807929896) (lf 55528357437477) (lf 55528357437477)) (node (lf 15369674949) (lf 8634085149367948017748) (lf 15369674949) (lf 15369674949)) (node (lf 66527500755045) (lf 7305766421785276301338) (lf 66527500755045) (lf 66527500755045)) (lf 3457383))) (node (node (node (lf 13221798021) (lf 1116987273641295883) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 9150638997438796218412) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502259728) (lf 1103469879971020826) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986798679) (lf 972885277557784644) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 1008916277022687304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 900822185827434554) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 5903624713299868942348) (lf 14564368585) (lf 14564368585)) (lf 3440925)) (node (node (lf 2080595991) (lf 94563771711528) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421873) (lf 9150593972437638709312) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709890961569) (lf 7231844334202947633172) (lf 123709890961569) (lf 123709890961569)) (lf 3342663)) (node (node (lf 88859811084653856798556166) (lf 1117018059967332392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 1117015860944044118) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084363) (lf 8781397866791225835556) (lf 61030211084363) (lf 61030211084363)) (lf 3539315))) (node (node (node (lf 1663115) (lf 1026920779927552054) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 864791190858891318) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 1103475378200330276) (lf 14295916739) (lf 14295916739)) (lf 1007723)) (node (node (lf 100066162565266) (lf 1053958868151468043) (lf 100066162565266) (lf 100066162565266)) (node (lf 11585104749883086422042) (lf 1026922976333447226) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350219) (lf 6051225687487578062860) (lf 122610379350219) (lf 122610379350219)) (lf 3195179)) (node (node (lf 8191210140627843104918) (lf 900822184887795752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5570601027) (lf 1026930672914841672) (lf 5570601027) (lf 5570601027)) (node (lf 15772442787) (lf 5903651740395191353366) (lf 15772442787) (lf 15772442787)) (lf 3490133)) (node (node (lf 58827831894059) (lf 7822257251347178405932) (lf 58827831894059) (lf 58827831894059)) (node (lf 15638012103) (lf 9150639022727563657306) (lf 15638012103) (lf 15638012103)) (node (lf 7315742821) (lf 7969876235535350530084) (lf 7315742821) (lf 7315742821)) (lf 3506557)))) (node (node (node (node (lf 548899) (lf 125353654517800) (lf 548899) (lf 548899)) (node (lf 24741897609229) (lf 9150485875051465343020) (lf 24741897609229) (lf 24741897609229)) (node (lf 13624713357) (lf 1103490769752735756) (lf 13624713357) (lf 13624713357)) (node (lf 974947) (lf 909828291207708714) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 1008908580441292858) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 1026920777310191670) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002018649834291348) (lf 1103500667370799146) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3187075)) (node (node (lf 6107389979) (lf 1117012562409111563) (lf 6107389979) (lf 6107389979)) (node (lf 35738356211759) (lf 900825484362317888) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810651) (lf 828752500785184780) (lf 1810651) (lf 1810651)) (lf 3359031)) (node (node (lf 12013838499) (lf 1008916274136809512) (lf 12013838499) (lf 12013838499)) (node (lf 11953940559313576148996) (lf 1008922871206690900) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1099004218327990436) (lf 828752501724708890) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490145))) (node (node (node (lf 2483200005) (lf 94563771711499) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 981879283612598316) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 1103503964429336596) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 1071965575314260038) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 1026926277485690944) (lf 1204243) (lf 1204243)) (node (lf 169328146415636) (lf 1116992771199909942) (lf 169328146415636) (lf 169328146415636)) (node (lf 66526963769431) (lf 1103500669249847366) (lf 66526963769431) (lf 66526963769431)) (lf 3211535)) (node (node (lf 6241394709) (lf 128649974824971) (lf 6241394709) (lf 6241394709)) (node (lf 12819325103) (lf 1026926274868330560) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 828747003763834900) (lf 14967070879) (lf 14967070879)) (lf 3506497)) (node (node (lf 88255274378863047984037892) (lf 128649974693928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 9150611997831264501844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500754985) (lf 828753601639006240) (lf 66527500754985) (lf 66527500754985)) (lf 3441003))) (node (node (node (lf 1187973) (lf 864791188308672523) (lf 1187973) (lf 1187973)) (node (lf 3154468903) (lf 8043618185729653817398) (lf 3154468903) (lf 3154468903)) (node (lf 1513262256791027728) (lf 747685507328426016) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16712130743) (lf 8560262135479863541828) (lf 16712130743) (lf 16712130743))) (node (node (lf 696341) (lf 109960491745352) (lf 696341) (lf 696341)) (node (lf 9076653869361651826838) (lf 900822186901176378) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950553) (lf 6493920523659648335884) (lf 16711950553) (lf 16711950553)) (lf 3178785)) (node (node (lf 6375596055) (lf 94564845453352) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171377) (lf 1053947873035337792) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709958062240) (lf 8191075026037589147668) (lf 123709958062240) (lf 123709958062240)) (lf 3195211)) (node (node (lf 12215181474) (lf 6863008545114027376684) (lf 12215181474) (lf 12215181474)) (node (lf 57729796874311) (lf 128649974825046) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261609034) (lf 7010555471708161441828) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424633))) (node (node (node (lf 9731940485) (lf 1053942377691824182) (lf 9731940485) (lf 9731940485)) (node (lf 1450033) (lf 900819986804178998) (lf 1450033) (lf 1450033)) (node (lf 981901281160872082) (lf 134701180911652) (lf 981901281160872082) (lf 981901281160872082)) (lf 1007709)) (node (node (lf 14563942551) (lf 119856096297046) (lf 14563942551) (lf 14563942551)) (node (lf 103916399583387) (lf 8265123232001670463546) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066907) (lf 828747003226963980) (lf 122610245066907) (lf 122610245066907)) (lf 3391789)) (node (node (lf 10625756967207516225552) (lf 1008908577555300392) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161584323) (lf 8265123239698251857992) (lf 14161584323) (lf 14161584323)) (node (lf 55531981545509) (lf 828753600967917590) (lf 55531981545509) (lf 55531981545509)) (lf 3490135)) (node (node (lf 96218878664867) (lf 8633913990591875072044) (lf 96218878664867) (lf 96218878664867)) (node (lf 15638143177) (lf 1053965465221382240) (lf 15638143177) (lf 15638143177)) (node (lf 61030076833871) (lf 972867685371740196) (lf 61030076833871) (lf 61030076833871)) (lf 94560953106443)))) (node (node (node (node (lf 1335429) (lf 128652189450280) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 8412670155297269645356) (lf 59926672416805) (lf 59926672416805)) (node (lf 120959836651660) (lf 1103464382010146836) (lf 120959836651660) (lf 120959836651660)) (node (lf 1007699) (lf 909828291610361904) (lf 1007699) (lf 1007699))) (node (node (lf 2214731789) (lf 102263910350906) (lf 2214731789) (lf 2214731789)) (node (lf 417827) (lf 8265123229802647207990) (lf 417827) (lf 417827)) (node (lf 48934106488855) (lf 134703329247300) (lf 48934106488855) (lf 48934106488855)) (lf 3285391)) (node (node (lf 837756402512576650) (lf 123152148201483) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11732417495893935505438) (lf 900825485436059712) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1826911) (lf 828753600296828940) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 15235080355) (lf 1117002666804314152) (lf 15235080355) (lf 15235080355)) (node (lf 125907571876035) (lf 1117009263874195540) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273252903) (lf 828753601236353050) (lf 57731273252903) (lf 57731273252903)) (lf 3391845))) (node (node (node (lf 1220741) (lf 1008900880973791239) (lf 1220741) (lf 1220741)) (node (lf 103915728511117) (lf 1008900881376870444) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 1103472078725873686) (lf 13893198023) (lf 13893198023)) (node (lf 1108019663920054450) (lf 1044953873154637912) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10134659219) (lf 1116998270033264704) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 864793388808405050) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 134705073340496) (lf 66526426865737) (lf 66526426865737)) (lf 3326223)) (node (node (lf 1279072873855795212) (lf 136348770959462) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 7084410014100092207262) (lf 8265123235300205346880) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690018337) (lf 7453178241490100633620) (lf 53332690018337) (lf 53332690018337)) (lf 3227973)) (node (node (lf 125355869642914) (lf 119853613269032) (lf 125355869642914) (lf 125355869642914)) (node (lf 98530627489893313900199942) (lf 1008926169741606998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139051561) (lf 1044936279357980704) (lf 57731139051561) (lf 57731139051561)) (lf 3285391))) (node (node (node (lf 1138699) (lf 954863185889493046) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 8633913996089433210934) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 1103489671583268896) (lf 5704933395) (lf 5704933395)) (node (lf 206716307161192) (lf 1044953867785797712) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 47832447049751) (lf 116554004594699) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 8043735281518988918842) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278219) (lf 7305577262904345001996) (lf 51133398278219) (lf 51133398278219)) (lf 3227941)) (node (node (lf 12819112095) (lf 954863182198259752) (lf 12819112095) (lf 12819112095)) (node (lf 869299194305118384) (lf 8043735289215570313288) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7181475939) (lf 7231862348601457147924) (lf 7181475939) (lf 7181475939)) (lf 3244369)) (node (node (lf 57727112241189) (lf 819749695953223724) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 1008926170144309338) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288176132714901618730) (lf 855785095276511268) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3539321))) (node (node (node (lf 139275) (lf 900822184887795723) (lf 139275) (lf 139275)) (node (lf 26941055115281) (lf 900819987877920822) (lf 26941055115281) (lf 26941055115281)) (node (lf 46734814781461) (lf 101166210834470) (lf 46734814781461) (lf 46734814781461)) (lf 2007229)) (node (node (lf 1319061) (lf 6845808651) (lf 1319061) (lf 1319061)) (node (lf 102816351084699) (lf 9150566947541339553850) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253801626) (lf 693631313797922828) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522861)) (node (node (lf 12953329809) (lf 1116994970222805032) (lf 12953329809) (lf 12953329809)) (node (lf 15235342531) (lf 9150566955237920948296) (lf 15235342531) (lf 15235342531)) (node (lf 13134568226422340206660) (lf 6125039693076896153626) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3359067)) (node (node (lf 129204227498147) (lf 8043645201829859950636) (lf 129204227498147) (lf 129204227498147)) (node (lf 12175256455500754599946) (lf 1117018059967348836) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943823) (lf 855785095410728998) (lf 16040943823) (lf 16040943823)) (lf 102258474024971)))) (node (node (node (node (lf 1597579) (lf 819749699509993516) (lf 1597579) (lf 1597579)) (node (lf 11068532859376786292772) (lf 981879282807259180) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14765555852) (lf 1103473178103300116) (lf 14765555852) (lf 14765555852)) (node (lf 679987) (lf 909831590682116158) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 1116994971498381370) (lf 5436088337) (lf 5436088337)) (node (lf 12282388643) (lf 8412724203990356328502) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 134705074077790) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3449251)) (node (node (lf 8043618172539877081226) (lf 1117015862219309152) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691372719) (lf 8043735284817523802176) (lf 106115691372719) (lf 106115691372719)) (node (lf 105784551419033653416149022) (lf 1044936278015803404) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506491)) (node (node (lf 1351717) (lf 1026937269984591912) (lf 1351717) (lf 1351717)) (node (lf 14295834821) (lf 8634058127770183745620) (lf 14295834821) (lf 14295834821)) (node (lf 108203214782563847118798886) (lf 891813891624452122) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539301))) (node (node (node (lf 11074117765) (lf 94564845453323) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580123788) (lf 8634103141776224976940) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714439) (lf 134700241387542) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 1071984267011932264) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 109960491614280) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 864793389882146874) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622493385) (lf 1103512765085892696) (lf 123709622493385) (lf 123709622493385)) (lf 3277079)) (node (node (lf 2214846491) (lf 837764092583575592) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 9150566950839874437184) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944728738600517664) (lf 6125039689778361270292) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211591)) (node (node (lf 125355869642884) (lf 123152148201512) (lf 125355869642884) (lf 125355869642884)) (node (lf 13423403202) (lf 1117012562409111638) (lf 13423403202) (lf 13423403202)) (node (lf 136904835899593) (lf 8191237162221244547104) (lf 136904835899593) (lf 136904835899593)) (lf 3391859))) (node (node (node (lf 614411) (lf 981884783653765174) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 864791189785149494) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 1103503965234642976) (lf 6107586627) (lf 6107586627)) (lf 1121531563521933528)) (node (node (lf 10671546515) (lf 1008922874092453972) (lf 10671546515) (lf 10671546515)) (node (lf 34638576050203) (lf 8634031091878768312378) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961242) (lf 8191020978444014092300) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326247)) (node (node (lf 14966579355) (lf 100062403674152) (lf 14966579355) (lf 14966579355)) (node (lf 869298094524989600) (lf 8634031099575349706824) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15772459235) (lf 828753600833699860) (lf 15772459235) (lf 15772459235)) (lf 3375445)) (node (node (lf 1333122667058085924) (lf 819749697026965548) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 119310502125765) (lf 8634103167064992415834) (lf 119310502125765) (lf 119310502125765)) (node (lf 130857656139978) (lf 1071957877390688292) (lf 130857656139978) (lf 130857656139978)) (lf 3391869))) (node (node (node (lf 1187979) (lf 954865384912748602) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681310224) (lf 8043735279319965663286) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12544200349672429731860) (lf 91267720151078) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 16577847487)) (node (node (lf 1515681) (lf 136348770959446) (lf 1515681) (lf 1515681)) (node (lf 846779546229620890) (lf 9150593969139103825978) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510321755) (lf 6272613637970259607564) (lf 6510321755) (lf 6510321755)) (lf 3309873)) (node (node (lf 1008911880453079184) (lf 981890277923356712) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1613893) (lf 9150593976835685220424) (lf 1613893) (lf 1613893)) (node (lf 13134568226422339960868) (lf 7231844337501482516506) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3490139)) (node (node (lf 129205167022243) (lf 9150449846254446313516) (lf 129205167022243) (lf 129205167022243)) (node (lf 15772278987) (lf 1103463281961631756) (lf 15772278987) (lf 15772278987)) (node (lf 16040943823) (lf 101166210482214) (lf 16040943823) (lf 16040943823)) (lf 109960491499560))))))
set_option maxRecDepth 524288 in
private def p38237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0e3f186728c431f1c31047bd8f8a18823aec7c30c411a763de862088c71d7423140118d3a004234cc69900211a5634a80108d271a4c00846918d220042346c68d00213eee13285f5063a081a79dc0b500923cea7b9c6691ee53b1e0328ec69d8701947614ec580ca3b122c5c63b0b15081e032820684030194100420380ca080a102c065040939d60328e748cbf18e432f44898c7a122203ac06100e9164631d85908b1b18ec2c6458f8c76163a247c63d091d122e31e848a890f18f4243448d8c7a1232330c6390cc1198e31c86629cd7018c735411980c6046208bc063022d0476031811c9d370dcc74d4e8380723a0a7dcc565004d3ede1118fb58e121bce3dd86f29f670c1c11d4f758292012c15a8f7484fb0cec13e4fb18ea6112a7d7c5f50d153eb633c83569f5702c406c4fa98ae62f027d3c53b088d3e960d48e729f47062c0dd4fa181c2031a73bc0651ced3e7e01c80549f3b03c41684f9b899a15427ccc0ab002e3e5e1f380548d4f1a9c0364f9580c2019c20d4f938ea611327c8c73f0e9f1f6c3a74f8f80ca096c0494f8d8516024a359cf45083501f603e86b301b5102e033840a9f1709740494f8984ba181a356c25b0c0d1a3e03e868f0d591ade35b807c9cff14e473f4f878d5a01f27c2cf2f038d1efe3f087bf0c413e0e144835a84ff0cec13f4f378a7211323c2c01100fa3cdc34846eb8f0a1baa79cc0651e711cde3e487369f0306dc0dd8f7f831a08fa3a3c7250e8d1a9e353807c9efb06340da46af8d5e01f273fc07d089a39fc3564f7b84c2180a7bccf6506853dde144823e9eeb02d406c41eb85be07aa7b9c4ff08b2146426f4f7180ba07aa7b7c27506851c663f087189edb12942a54f6b8eb61c943554f69814e08d41474f4580c2029c11a8f449ecf05ec2a84f658f9e1caa0e5c25d03953d8e32b8f618ce61f343f087de9ebf1c24371c7bb0dc51a8635087669ebb3aec29f47798fc21de2780c5ed0c091c5e78087168f9f1f443e746b58d6a01f23b0c7e10ec13d6e14a82ac8d4b0cf435287169eb30a541554f578aaa3d562d38e729ea7029479e4f51852a0b8c38b87eb0f96195a7a7c0a31e813cae04080871e55072614a8f4e830f061c2cd81c88db31f2436c4f4f85563bd41714f4d8fd61c5a7a5c2ab1e933c4c32b46a98fb61aa2796cf2d04f539e631086731cf21ef27a3c5791e67188479987949e8b00fc03a46e78fb61b9a37fc04b0dfd1a9e35687d90d4d3d0e04c821504f53d06030803500e91ac6358807c8e831f243a046dd8dba1e143a246ff830e071a37dc6a90fb61bea34bc69700f91af63e486bc8d671af43e486b08d2f1a5c359469b8d361bfa79fc03f03693cf60308f2a8d731f6435c46bf83522f0234bc6970d7e036279dc14701b13ce60c682068e7b1f6439e4f378fb61aba08dc06302353cd6040828e8db71afc3db86da9e671fac3de41bf80ca06fa74cc0671d313cc634d86dc8f5b1f843d64f2f8dba01f434d86b4837f099410241b7836e005c0df411f80c602fc08f4f2d80fa1be43ec86ac9e5700f403a4f2986d60efa793c019004a06d23eec7dd0ce53c96031811e8e2b18f41cf8515090d1a8e35187149e47075c15b4ef59dea1c5a790c195032e18da78fc64d1e3b132478dc63905b2198a350c6a10fa93c6631e867a9e2f19042d686549e2b043c09a4ee19dc21c5a789c7cd0e0b1f84382469f8f9e1a7c395833c9e23181c787c26f06791a3e347875308913c3632383b1093d3c2e3278f098c720b5c3314f078c9e18e416a86629e0b3a7401346a58d4a1c9a781c76308fd3c063528727067d3bfe393870f8fd61c3a77ec4d11db93bee3b087e10f153be60b6833e9def12bc51147078e0e0cfc34f872a9deb1fac3814ef3855a3a7e3398e9f0e0d3bc6287867a9ddf0a4c776c1c3056d1f063e086209dd71b1c3b1c7d10ec51dde3bb87eb0d853ba632686869dcf1dfc3c8871e9dcb1d7c771c7eb0eed3b863f587ca9dbf02b41474edd8c72170432f4edb89be3b66310877b0fa21f0276bc49f0ebe1dae3f5876a9dab0bec17e82a304053b4e76486369da31b1c767c7d10e0d3b361ad8ecb851a0a1614280929d93008401185689d8f066c13382029d8b09941004ec384c6080a760c515074e1052230c45508c23afe1c680110e6a1f643464ebd8a1e101420a4ebb8f9e1f443c645898c76162275cc4a91d6f114c23e4eb5831e063417f4eb3887a3a42758c31d05f53abe033843706e6102a756c30505fd3aae04080850a613aa621e81630a613a9e183867a9d4b1d0c751c7b70d7d3a8633987991d3f1f443f14e9d831e064431b4e9b886e0ef274cc43908153a5e301860b04c23a5622080929d27144c20d4e9182b214c2747ca29060a2bb2746c42308953a2e289841e9d1327fc1828ac28ccb18e43324e878c7219343314e85811a05fa741c0ab00a93a061f680549cff1f643a94e7d8ce60cf43ef87e10e5139ee33987771cf31fac3ee4e7784ce081273ac193040139ce32b85791ce31f343cbc7e10f2d39be289867a9cdb13fc26f4e6b818a0462734c5b90972196a733c6450cb139962338469004d398e30982aa9cc319ac14d830d05c1397e0c9826303a5397627f86690a32116426e4e5b9cb612bc2588b129cb72c3c25c8b2c9cb3396453784b91519396625784b114e5) (ReplayFast.packedGroup 6 0x1a1449085f5026e24bc36485e70f6240a2408c30b08c2245c2e9903f20a623942848811121213d402d805900ba19ec09b82ed0d8622547a682e4a0ab3d9419f505388c2245c81f85d320a3130c2a4504d82d21532821c6f30e3940fe02d805f0a2e149448488f708b2139281ac0cf02714076176867aa02b12ac8124f238f621f12458c2ed1129204602d805f09c6116447b45d380b6017c27e850b0a224142230c5d30ce2410c81f871f0efe0164365805b026e05a480e88b10e361c4c767904d124219e4336901506160c74191889510d240d414d883f05120d7c16c8811126a118415586451e454146484874511c940fe2e98671207e22c480e86cb0e5e1b0c771816d202a413e185833ea02b410c2e98671202a016c02f86890a2e414281fd0430ba619c480a805b00be40fc3448517209e1b0c771905189c2143c484504f8ce2016c02c8139019e1454472504da086174c338901500b6017c2f3892f0a1e14542fa890911ca1a1c3a287810d9a1c8480e903f1161410e2e98671202a016c02f805d2086225482689210bce17ac497883f0bea1a14343851706160b9438f86cb0efe407427088b112123a9c20286250bbd413682188950ba619c402d805d0c7640d441f8ea711620a5480e82e720933d3436150358ba619c480a805b00be01742f4892f0abe17d42ef8685206a1a1a821c5d3202a410c490863b0cf60c1441f85e9125e157c2fa85e105d61a1a821c5d30bce17ac497883f0bea0c140fc867b0c4a178281dc1f90bc140d628b830b080a0b94484871f0efe13822e9c507206a24bc333901500be017433987dd0d9a1c843d585d30bda1a1c81f901f116140d681d90351162410c44a90490cf618f431c88e5126a12d480e86c70d9a1f3c825c6730c1a1962824c05900ba407c18286c9107e1bcc11181a51021411e2af858aa08719ac02d805d2085411633590438fba0a547a682e6a0833d8432a503f80b6017418582e5063a225281ec1f905f140ee81a88b1203a1b3428789090cd219ca81ad015206a225481cc31d206140de1448606a06b19ac80a805b00ba1fac1729033861640c62fa8686a05f0a54173502d898a3b72815c18d040540a602f805d2021409e3e787aea04b3d8432c502382d20d6a80ac8f70c9a24d4257865110d240544588e6720431f34362901f8a0e407602d8059203705b409b501591ee193449a84af0ca218fc311805b202a242480ccf7320261dea80ac86911ee405444a83030cf613f428688e508a6405e32c87cd0ec2033c23f501580b6017414d82e70e36404e3e786589e63017c02e85ed0bea3cc2808c5570ba93cc62e9892e8e8b1154271400980961d143a08f310d6200240e3500f80c20294049500d802a06d2805c6790829402628784f887bf0dac1ef83bca00f167c3aec7a70eb94016205836d1d15400e31d81baa003018c29480929fff056c05f81169ffb13bc7354ffb899a153a7fcc0ab1d0300ec7404ff7829a0ad406c4ff5822e046c06284f29fe700e41f780549f73159c7dc4f7580460f0a1bbc6510d090dd61bb83750c6d1b6e2898414838b0ad47ba86db03893fc63f382e086a70d4c33d4fef846e3d3a7f6c5fb0d093fae22a84dc9fd3109c3a64fe79d3e0aba7f2c34f0cf53f8e77f833c9fc317fc3424fdf8abe16227eec5f50bc53f6e27f87c29fb309841474fd787de041a7eac165066d0b3e0b28fc883db06140f682cf035d3f4e1b183b69fa317dc0494fcf86de0eba7e6c1c7001e0ee27e5c43d07853f261368e949f8f10f41e04fc58abe17927e1c36b1f8310f41de4fbf852a0b827dec75b089d3eae28a84889f0f00940dd4f8585563d46382872906793cde75186949cdb08e433d47eb9e9a1f723f4c6390cf51f9e39086208fb31f6419b47e586d60f0a3f1c5150cf51f861b583bc8fb71a7438147d984da1a123e8c363077106460da81910bc91dbe3b787bc86e319cc398833e86df0dc41b786368daf1c3c38142cf8dae1ba2163c2c70c5e0b3a36ec6dd07711a9e02c86a68f93012c7c244618c8a3d4222fc45f08c107ae02e81ea8f8f109c79b427f849609fa0c3c04d030d1f060a08faa839319ac0e447bb808606d22ebc6670bad174e33385d28bab199c2ea45d18cce17422e7c6670b9d139633484e489c319a427044dd8cd213720e2c04b038901b602c806c83db01740f643b9809a0ee21fcc05f07f10ede02683b6877701341dd41c78096071a06dc04901b5037602480dc81b3012406c43f780be0fda170c66b05c1138e33484e289bf19a426f47b98cd239b2173c66b05cd0b9633582e485c719ac17147b78fa21f023d2c7d10f491db63e8876c8e271f4438947998fa21e623c8c7e10f8d1bbe3f086ee8d8b1f8436246938f921a4a36bc7c90dad1d363ec8f868d1b1f6434647338fb21d32398c7330e611c8639987208e1b1ccc38646f78e661bda372c7330dc91b3639986cc8f1f1e443c7477f8f221dfa3b7c7910edd1d9e3c887668e971e443a546cb8f221b2a3d8c7bb0f611e9e3dd87a68e931eec3a4479b8f761e6a34ec7eb0d391eae3f587aa8f431fac3d047258e4a1ee23c3c7250f0d1dd639287748eb71c943ad473b8e4a1cea231c7b708c51e0e3db87828ee71edc3b946d18f6e1b42348c7db0d2119ce3f486728fbf1f9c33947c78fbe19ca3e2c7e50ce5)) (q (ReplayFast.packedGroup 6 0x7941a5834906aa1eec7e285e3037218043fa82df1012203e491880f0b4e204a491c5af0b6a248a404cd21041e37823fac209003a004c0dc808903a6018403188090fea219c2da81a71b292026404820f1ace3642404cce519d20ad467847bb90de20243dd88178a2a438a3ddc06100c63494681434b83ca0d3c044801d03a60824033801300ca0d2c68d8ced1b1606e43dd8fc510de205c87c81c31261346e0f28d451013143c86a434b84120184009801d0696202416f8d1b036a373a404c20900260074404434f81fe0d3a68dc20f0416346a86fce9f1eb1363631d867a98331f343828f58901333b40da8d8a869f2024030806500c60d3c60c90df1b1a33b60308063041e082c67650df868a03e486f8c6698330d141a78209002600740da8d8b183203e486fc2df1a05373e688820d1b9d36ae0d281ab101d35060f287ea9a5b155c2bc4cff80ce018c29284f698cf01946968c670246049c6a04c679a5a01840328ccd024233fa60cc06100ca34340918daa9013019c0098065003a018c33d86270c4a437c80184f90bca30644868809034a07946334c1980c2018c0878c03183204b4623510388aa11fa7bbc06700c614347bb4d89a1fa227c4398d89021e244488184fd0a16143448f88ed0536033c156870b0ece421447f5103913e43f46c4810f122221cc14d806700c613dc27c88ff08ca23b428480cf055a1c2c3b390850a4a247a880c47f21ff0ab46ccc70d0ed1363667582151b31362e030806500c6339c6c5820d1b193dde23284f89b133ddc6c4881b034a07227bbcd8910e6022400e80631eee074c40d81a51acd3dde1048013003a06d26c4c8491ad33ddc87b4d679b120ad46b44d25a1f20ad46928d67025a339287ec0870036039a87dc51709bd43e603080631aee34ac0968ce88fd719ac3f582e6a1ef0c1c030801300ca00747539003048143d62f481e505ce1744879c7b10e3935e63e2879b0aed34b6030806500c633ac6bc812d1a5943c63d885d0a1df0904876c013003a06ea875cf230ba143a687286569eef19e403080651eed4356087890ca19719ac3c84d4580ce01947ee4d318cd6432a681c06100c634c486a8d45024e340a6bec7190e2134c66988d7ca1cf1964872c6a30fad438e00d801301a9437603380650bd217ac86e886ea1c30a5477950df8036004c31e80d4a1bb3f1443346a18d4211fa67bc12d024233da781cf030f85436e836847ca1b317d430350d78caa1f343cb87910c2a15e2698cd31025a33c286ac1210246334a685c1271a15434e13190d183260732867c25d21854336307861b093d086e382879104360ac2865c5e903ca1f74864cf4d05c1431e0cc819b0c6d431672e84af0a321de43c5853ea187062c0e64e4d8096060c3464355815a0d541474dbf816a01f26decdbd0a6a14ec6df4dbd9c9a14e46de50c1815a42fe0ab8092a17b02b485dc159012542e621f83c0a16f096c2ef8202a16b096c113818d040142ce0ab825f069a0cda858ce710cad42be2ab857ca15b4284049806305fd42ae7b08e66a153136c1fb50a784be0cda852c25f051d428e3c787dea14301941328092a13f09a40e9509d816202d4662509b8a8a05fa03ec04900f942661438307212f01c411f50958866164c1dc5093812202140e69091802e0152847c15b017e039a846c15d05ea099419b508b9d9e1caa844c31b053a0be2843c5550af1421622984a708fd420e3d087949e8f15547a350818a22121a83fc64f0b76198283ec0b9022d41ee3188588a0f3119438a507788ca121a83ac4c120d141ce3cc87aea0e3197c315858aa0df0a4c38682aaa0db1d9c3ef506b89fe14fa834c50d08ca1222833c5e720514196232848ca0c716f42c4506188ca0e9c246505f8972196282ec0ad0a92056474b505b8f8a1ec42ea46ed8f561bb282cc55320af0e9c2c74f8d8e363b3c7ad4f6d83f23ab2798c51709e924be252854890d312ac434847e9243157c2ef49178a1e101427949098d961f7a47bc3a30b1122c62b18026912b17b430148698ece1f5432c483f8e8a1154408cf030ef5174e3e6865888c3158c2b0802685cb11942794221907e24bc23089170442242428585250ba61e04390805b00ba204479884f50d0a1a2c311830b0cf60b94458483f88c2245c11089090a1614942e987810e42016c02e88111f5e17d427a830b0d0a0b94315889505ea1782110c461122e08842fa892f0a263cc2110c461122e21a447b85290a56174c3be86f300ae016402e86030c0e09bc4908935044220fa49ac2831f19248602b85d30ef61f3c7b689350b763ba4490825f0bd6024c145883e9edb1694321865690d3118448b851310d217d4798892e90d3174c3c086cd0ef61f3c230891700b6016434286510c9a21a449a8503026e399c0b48f6c9e63174c3be87b10f021c8402d805f00ba17b479885d70bd2179c30e883f12420b9c31d8895207f0c1433d48118ba61df43d887810e42016c02e86270c5a19ec3448685061617d479882e5125e17a444a8305107d174e2308917207e204431686850bf617f434485d300ae1534829c15702f2024a3a2c5010e8923962fe80929023118448b85d3207e414c472850900b601642a6854902d2129482b813710221b1c34487cf0ca219344348e671269415e2308917207e016c02c86230c76) (q (ReplayFast.packedGroup 6 0x196a28fc51f0f0e1b0289ec7d70cb544ee38682b0a273190c32c51378cae44d678982ac8aff17ac0d582b119ca15fa37fc24f0dfd44ce326865ea26305040b7512f9e920d2a7d8c74d1f614336866859ca20714048814d259a4a3d6a896c613055944ae3e691298e0a0d2a893c7430e823a8c358800701b5449638486e303bd448e2ab85e70af11d2e3a587d4a24315542bb4d818e0a0ac2683c141198533d667a8d81024e341a67ac12d024233d288fc61f0c26127a88ec4050bbd446e11b828ea2331a0c301511786d20fda6dfc1471b7d44563e691138e0a0aaa888c1a91eb120c6418865aa21f06ac2f5857ea21b141429f510b852617a40c8510988a63c32883c30705120d7a882c64f05aa1982880c64d0cc143f616c8e869f0b0a4c7c250e38fb60aaa86ecce50555435e1858ee8a1ab0c74181835aa14736647ad476f8c8e1dbc78650898c6218d40ce4f25853a3b6e18282fa9cf70d8c1e483b6838f095c0e34e1188460fdc1c687370ea1383e21f83bc9bc3194434344ef89de3c9218cc15104b20c626e7c0a500e936ae1bd86369b37028c02a4d95875a010c2c74d91a0aa196a6c7c7630e55362e0be854c9b131f146b8c7b10b9d35ae8028e929acf1eac3814d53860642226a0c3f30b9d34be3e687970aed33fe28186690536043c76d49318efe137a493c4df12371ddc09b4915860619ea47dc6410ca923762628714912f0e1c449c5570aed222630886132201221632883230d1121fe0ab90a090c7186c23b857c90bf101420e485b8abe07cc2f043a58ab6173a1cbc397074a009a42bc5eb034e09d4112484d898641a2372c79f0dca0772411cdf31bfa1734703481f838638121a8cd6900d506e63e18ecf055501ae03581b9113e213441183510b96223c442881f0f9a1e443338d451135207e28284ff10fe3ddc44447f98972141c81243459c22347c1068e1a837301ac411884d068a004c00e88570c9a198444b85bb112606e43fc81a703863702035c5cb00d6019c030851508350646324855b1cf101ae035881f11da247c28288490322019c030841b0a1e244408788dd1a8a24ea40fc64d068a198c2648345103e19840338061003e004c2dd83af0831215e044801d03a5105e287806700c2215c1f4841690af019c030801f002616ec1d7841c903f17043304817854e18da0c8c66b103e43740c88863102e217c7bb88570a0a1f7c3b3885b019e4212477d0a30a7d205e087886309fe207c86e866b10b639ec7b9419180d621cc1a28817021e064440f4817868a019c031885f0a1613e43168213899e198a035c06b0426218c2e5c5131f2906460338061002601940318d9b19de0794107886f0322363a109d0fd068a172c03588ef1eee084c40b8902842702240308065003a018c281810f053619ac6cd8cef1ad6084c339872105c60ad40e98d9691df3e542e5806b0a2613f414d86450cd6019c03288df0a1e240c22a810f11ba246c7e285e5122a154c2f58e7891bb0a6c2f48d40908b1ef43f8c76708f90c563b387bc80d7172c33585070fe201ac86e88570fba3ddc771885f021e3dcc42d406b8fe2141c2e5866b068a43f403585eb0f221f3418a8e67095e236218ad0fd068a172c3f885070cd601ac2f587910f9a19cc390829b1eee0c54171810f1cce12bc477483b8a623eba18ac30b1eee43f41a285cb0fe20c54299808b010e019c03285310d1218ac2f243158a0e19ac03585eb0fba3b8c14d86450a660c547bb883b121a43547b988fa907719ac2f587dd0f560a6c045808703ca155c69885d1061617b43f5c5310d150c5633585eb0fba019c03188e903ca155c3f5869d021e114480488dc80d71914283866b00ce018402b806500c620ec3ef87910f1e1f3432c84af00d623ec7e288f480d70a6c28381e51a62366c6b88d191c1e0c54189806b024636fc211842d0a8120ee033806100ca17a441d8fc511d214541d3841c8fe3172c1a287f09077351449347f18a0e12d43f8876708e219ac030801b0026033c06a847f0c221964668821b0f9920b62f6830b0d0d1fc633587d50fbe399c86e45cb868a207c3f8882d0a120a6c322866b00c2006c00980630b9620ec06a80cf02f621066a18d2f0246334241ac50b19fd172e0338065096a19643e68791106a1efc2a985e5108a17242e58e0e906b019c031845108aa402441a47f1868a022400e8f77106a074c3f8881f00c6043c6cb81c3108120c63e687051eb50d1616c8d89068a24c46b4881f1f2a0a6c32288310a2a20b2418cd53095620c26a9c0cf1a4f0ab4692c70d0fae1962690c5ed0d0d346e030801300ca00740dd82409a070184032823e99e312fc2434ced8af233963cd870892630d146b4882286970a4c156434585b2362487e8089003a0d2c42681d306a21fe4322806700ca0d144478507110a1f343c886690cce222444d8f771f8a21fc44984b50b6a069c86b48859cce12bc442435180ce01942f485eb11363f144494345902e438c43f834506a1248e285867a86a339bc009801d0c76400c6d580cf18390d163fc8209002600741a28351036a340c0d280cf1a4e0ad46a948178a223e52404cecf1eb11fd669e812319910d3e0d58e7286970d3c1a580ff102e319a3ddc5bd00a90d56137860686970d3c87e82d91b12022400e81d30412019c030801300ca) (ReplayFast.packedGroup 6 0x5b42da8f6586863d9432b51ab8c7e1a2c328917b0c020b6c8ff91ab1aa3353c6a851ab97de2a8c5f9881f13813546067816d2356468c69e8d510ae6479a8ffcb53169e29a440f8984a3fb2c9c7248b22a3e339245a047bb845a102c0118119010200641b6837b03ea0c148f8824323fa1eec2c44ff188a63fc28ded1bd0bce2d0241fc0cf1c9220fc59c51fda3ea102a8fdcee30f1147e6767877aa3ef05b486251f5803206ea8f8c2f5060a10446dd51e78d8e1b0c3e78ee30e8a2f545f08d4f0cb147763bb9034a33b188c33d4fbb83ea0c1414490f30816008c8ce86071f76476e76d862f0d11467617a811902a60d6a879c43b0c0d363e229886895ab40bc77a8f58845b143c8ce84f508a2189c316863123b6363c28783fd07e63a9c0f1867b0d121a14116830b0bda47748f88e4921e6163c2c5837f074216942dd8ad523ce47d47df871d0e321ec439485d70ab63be45d251f595b22b745628ae10c8e12e48f9c3b107b5479e3338ab516522c9414a8fbf0c86479a56ac66715aa2e5c5c982951f7e19048f3c55b0fcd43ce3338adb21e6479c5d551f195be2e545d8866b052a3efc323871b20261edc2aa8bad1cd316ec2c54d8fa33a363c73451ef8f6e1ebc2ea51ed8c8e1eda8f5c18d0b1d363e8ed850f09ea18c4316862708a20ff41f98ea703c619ec3448685045a0c2c2f691dd1b1d47a606790849b1f363c2c7858b06fe0e842d285bb23d247ac25384ab09522dfa8f5c47d0eca1d7c3b387b11e9a1f542eb8fbf0c1e156c32a8b08a3d347a40678480a3d31d943af87b11e9a175c7df855b15d1363e72491e921e6363c3338af923ce2fa2879cae717923efc2ad90f2a3d3199c5978abd1692479e14a8fbf0ab6191c3f351e5870e3ae28f1c5c10c1539a68ce91db0a1e39a427a5151894e033c0b69151210939a6318862d0c4e114428783fd1cd2477434450c9899615227f8c0cf10d139a62878ea703c619ec344822d06163fc42c7858b074216ec1bf8e69019e21a42408b0b0ebe0a548644e6996662f145b589af17a639a48f0cf651df13fc68f091e31b1e2bf45f78ff117d5478e5e58aeb019e19ac14a82e10e361c8476787630ce60abc2ba8480a3c32b045998b4b169e3fc633582950c8e15547f851df8742163a8eec54d02f221fa8edc50f09ea189c81f48698c8621a28ecc4b3094e2daa8ebc70d0559404e5d38b27176a2e5477c8643095e404c39551d5896a033c23f87690e621c3477c834b14d1474e5a98bd31b1f05b4067833f1b1e4212895d12b1ccd47463b491cf8e1a0d2a89ac293019e44d473351cda0aa399a8e5c3ab239306cc2c751c79d9e0ab28e2c7b70f5d470e0bd854ca383054c04951bf9d9e0d2a8dec6671c921f0c82d8ba31d9e18748ddc0cf055946e62d68be8a36f1c84173505b8cce416a8dac4b3096a2e2a8d9c3eb020d46c606791af8906366415851ab819e468c7758482a34705b409a519da346467c8d5919ca35b099c30242638326098c1034d43819e05b46a151ab802e0054103808d022d467e0418081040e008408b519da33e143c20f919d074201528d4c64d0d11469e25984b5094e2db28d2c2db020d46761fe919f0a1e107c20083af233a08a41f6860aa347143c18282f51b75467e28783fd00e2467a879d0f30bad46860f881130125467e118919d80ce46746ddcdbb0cf546568ca85350a76317a8cec265233705740494e498cce179c724519988fe465e30f82ac9c93155c82d4dbd9ec2196a6ddc6230d11359613386069a9f12946b285350a7636f423c8d4e9acb359472485371b75465662e85391975464e16d8c9c9acb11e46b285371a9545de2579024924f140c4934d2f8b4e34ba20bcf77082d38461b28e10903f16bc40f500182be40020e2c25503893dd621f8f74a27f18cc8bb4d0b8c86342a7e4c0611f9100ae015913e912f179c44b485f8a1e217a84dc1592135430612f90c083d709440f547c7813e1f1a13fc09d04fd061e129818699e3144467851678846459a8c8c15f229d4576053915ca15f179c85750858a0a42123e0c0490f813e5e0558f969d630c0c75844ef82be13ba6cdc0351b353b1e0af8ffc8bb7176c7634e7584c639d2814d19100b2017441c8913205224628c8c8390356244a8c7c05b00ba40ba8c6c44104ce024a1efc43d07bd462e31782f8a31306ac111518781920ac28c2c4bf0a9140a611186ed2051460e14e82c8a3030c8c6f0517f861637828bec5ab034e17ac843517b84ba07428bcc021002a06ea8bbc2fb06020c14763511b814e446a7c4c1d104d63e228bac18b039d45ce31a82cc9b0f010c06a4d0b8956114c2514cf999f2342c6c351718a2212228b7c0cf16b513be06284ee9f93028c7e4516d88ca13d28b5c15f20f945a604d84290d4d3c562818f14a2cf0d941fb4ec383263b0a8b2c03307aa15cc1c7437786ee0cda8b1c5650806177a8b0c1f90475457e12e81cca2bb08ac8adc04100e934be32085551a5e195a8acc2931cf1455e2aa85a70cae1f343cb87bf0cda15da0e3c59b038d455628a848ca2a7140422a847ca2a31d843c58542a29f13c408c514d836a163a8a5c46f0c6d33e6096812119f145262898550a28f053c8a2c49d01b503660a780d8a287143c20d51418b121d2e318848c87b719543a583daa27f085403647878fa6)))) (q (q (ReplayFast.packedGroup 6 0xb5c83f52d5895612dc5b252d387424b467a7841ea59f193c95a5115a22a399a376c5570bce42bc2bc837f0b4a107c301860b00d217b413785cf0dda0892966ca47252627f2962c1ab25894b2e7619182a59349e451c52019d9e1d8c90082aea58f033c284850f2406129425a854917d54b160678509056246bc385837f0d96107c034813aa0473b2c81152c38cce14242f486730d9a1f0c76780cf05620ab430e905b03c6083c10590351cfa04241858300a583033c284892f25794afe15882ad0c3e184c24085730cad24be4979202a57b199c0678509240612d454f8a3525770d2c2f48e9ea57312dc73352b78b66225a95ac2d70cc14ace3268684a563199c6c487c30bda3b3c342864d15124a7450e52af83560aaa956c1ab0c923d52955c6490b4e3d8a907c0cf0a12483c901850b125d35c66b88708a5533b3c15752a789963b72952c34b13b94a8e2558a8e89d70c0c27552638c82498a950c5ed0c0d4a7e0bd854aa53b06ac94dc29305554a66229847e9b570de46d5513ba27619ca94bc4ab144d4a562dd8602a5270c0c3f452918cc217045c0528f895612d45e0528d83560ac28a6c02500324532941c091010a4a0a945c6270cf541be8378672a5131c3415752878876024a942c303053a0c6c17d5283851e43ca8a6c37b06da4532940c4b524ff033c901525b860a059c27e8dbb103e40fc313862309ea1a1417a925aa4df0a4c937527d82da0dc293dcce5055d49d63ce879f0e1a1d9c93a82aea41f483c9015279896a480a93bc5a711f5480e4449202a4eb187c24052738b4a180a936c0cf24da0cf455191290e5149c632085af225d49b606784b5111249b2937c19f055549b625a816d1ef149ae236811509e949a60d4908689d70c746dd868909d6499e3178eb0a4cb01a412152638b4e195a930c70b0e1a1d9c33986170901497e6978b4ea39f033c8e7525d865a49563288688a49b465c240506da0da120a924c0cf1e05486e2298f02881b486c5f64167860a059c924924d24aa1044206823f04824974047840b06f6497a92ec167060a493492a840d082208fc120926124b64974301526185f218cc92fc58924bb16f4741525b80ce10ec1369096a49b059c924830500ce4954208824122f20c148c58331249a04647f6862f05fd462e8c58688a4b3179c3c85257853a0cac17c5255a4aa0c140b3925702ba496292bc30524ae0be292ac30502ce495492cc2ff24af18a481f5255860a492408c802323b6102a925c935249606c411d52538cce49462ab85e7249f3a842bc511585264452926c935212e09b4303524b926a009c039823ea4930c1428783fd02ce019c40f8dbb065e425a6c4c6670aae179c6c45097926a425c04951dd80b6016448588e723ba1d1291bc081246d491e7759084a48b1f343bc8e5ca487021420552418b7216b44e2523f8452181a91ecd510cb148ee789865a9f4303447d05239967a3be45ec4ebb8a7e3aec32a523782320214011840aa46b2d2c8fb8bcaa45f0db49175233860e1fa2918c7af0f32224a917c4c9090d48b625c84b1178948ae18691cca453145431e903ea44f131c38a51a1822a07d428a91a1004e01c41d4841e9dcb033c7725225860a07c47f6868908160bc4198837906f60db431b90ad0cea01c420f51778c8645da911c0c90559488618582b6a43f09bc1a14f799ef2196290ec4af172140462f39010a437129c5e6422d926a181a0b3c22d02ce486a870c66b21c1470e28991c2a437484c3458265040e0094205808f206e0dda909c43b04ce484a90cc40b06f60db42c4521785a60b2290ac30705120b4c1ab5213840e00942055211895612dc5b5520f896a48362558bc4a4170a4c3ed834aa413115432c87cd0fae1d843bc873108fe1d14090833ea40f0b2c902c15b017e0462901c65923331f3438287612331480630f847ea3ff366423f4ee59cba3b9484251fda22a196a8f3c707069544b63c887c30f9a3b3c8968656a3c315548ac51d3a3a612d48f08658a3ab05b409d5013a0da12027ddc7af1d9e0ac243fc7030555059e11683f31f76059c21d91e70a2610343038603044e16948f8887e9c9312bc25c8b549aa336043e6487f84de078c7f6868b0c5618fc328830b0b1e404c43f8e491aa247545f68ff1178147568ea8453019e05b443491ab1555475654791bd819e46f243fc87f23f9404e80991d5067a1cac3e7865723a62fca8eacb4516a62ccc22991d4a3f314e47d851f18c9a3fb28f3c30523b746747f647bb835227320b3c0670f76059c49a833123b546f60b691ab8696422c1a1487fa3e2392459c8a65165e033c1a591f91cb9059e3dd822d08160dec1bc81670c76181c43f862f0cfe3b6a0b3c1f5045a102c00c81bb02cd21fe31b82f10d11207e1988dba82cf1eec18282430822019c0f8807101260c14121807102ce21fc6dd4167903e0cc40b34fa581421a3a40fc30502c236ea3ddc22d0816008c1b6837b06f23eec1f9810905ee0bd408c81530f7608ac11390052352163c0f1841f0cea18dc8d5881f23fa39246a8cba317362ebc0b690c51721207e8d580230032035440f4d4f8bce155c41fc5b51f49207e31f81e30d161944869860105b620fc7248d51137a2fa454f881f17d920fe8de8d4f107d46ae31f826f0046006406a91ab176a2c9c5d38bad1346) (q (ReplayFast.packedGroup 6 0x43cc301863f04de16948ac89fd258a2d2a8accf65148e4b145fc4bc5903e35c46ab82e926022f145a98b4513fa2d2c5a78b3d096a17ac320866920492f16174925d1ae2207c9809307178a2fec5588be7148e1554324866908aa17ac8ac4bc585d2355c6b8881f246e19e492e83f324da102c84b80250bfa080c8c5830b260a4c048e98bc517b212ac904526da60249b291bc2e91aae35c440f9237260b19043218bcea46f48dc98352398bd61e4291bd30908160db484b85fd004a080c00c925d083e01d405392370c16169432b87d70e6248e418586890c5e0c0291cd30123a648e45f78a39260a2a8a984d30124ba49b621d90f30d1609bc185926ca60f4c045fc928117d54c1633492fb8bd64aaa6b8cd571ae14af617492bd1aaf0ba440f8d569ae30ba46b892bd8a26207c98247f18fe2224a44bc387112e1fc63f8879ca3b7114c5df4d7185d235c48ed92a5903e4ae28edc63b122a13f417481671aad35c692e83f3103e35c432686850bda476a912c1ab035225028edc5091b12142433380cf23b617a43ee86730f561c342e7834b0ab62a9a8edc0cf1446114c9524d7185d2207c6ab928324ba0fcc84b85ed0a12362406792bd1ae217a4520509788160db401280670d161a1419783310c5e080c04992370c0e0bfc0538679083d207e1748067060a4bec81f91db1b76207c311832f244a425a6abc303063a1a2c8c5843b0bfa355c2055245a48a1952750cea111254c162a6928325a547ae2b191eaa6071c3473153018a0214145ec52ffa29a102c21d9294a5fb18e481f92fb89fa059a97cc513207d4b4e20592d320094bde3cc872a9abb011c1d74d5b8c8240926acc2930f7e174a6abc02504050e2e2f581ab0f86356c6ac8d571aba3b3c3b18427009a0e2c157861f05320a5c23f869109261cfc73d52f5896a2a7a96fd28325bd4bce0d59252a5e317a44fc52df8a26102c80292d30a994b6621d8602a5a700646e752cd8a26152295cd14d2506102a7abca1b175a2ec45438bb5035619247ab5275834a267a87fd0ff0905496e067850924ea42ba907c29d1aa60c6c32782d51d860b22376c017039513ae042828f0c110ba6033925b08020ff4287926b24ba13ac96085ed0bfa0ba490786ed25a64ae450d8b2717622a1c5af8b9505264b3496f8bb4a59b16b425891fd259306944d152b9a4ba0fcc95c92c913e62c945868b1d0bd2156c32483b10b9e1ebc3d2859d0b6225ea964d25d2572199c74d806701264b242f492cd25b24b7e2dd91a91162182c185819f04de3e1296ccb5d176619143fc8ba502f21532966c5e900ce0fcc2ad86490b9e1ebc76787a52536067c0d288b10b4a16744c483b113314b2631d867b14322844500855b0c920ec44978a1d0b7646a4458860b05da43046c38f450a9a33d46a4816d142924be1d885ad096224ba95cc3f313aa2a1453e8a6d0bd2156c32383b10b9e1ebc3d2859d0b62255a376c2e924ba496c3768a1b175a2ec454381ab25364b7c38446ed8a1e4b042f6925d07e6199c95c91a90fd20bb427a845125920a4c96c85e90dda2eac2ad92cca5df193477e52d98cce285c50c85e70aae4b3632492eea5930fcc4ea86ed15054ae61f988692192409a907c113066213d48d7c62d0d1143262f486ed175643245d746ed8bd2155c0d585cf20e61bb2864c6670ab6173c3d787b10f9e1f1473392630a0e12942a48ba2a04f285c50e8a190bce155c93190270b9d21a654489d515062a142d385e90aae06ac3208e7285d3143c92d82e925a621a492e90c9019e14249078ab1171646bc5e951ff8952114c8ff51af89524b62497c92f0cb1442e3d087ca90d3143c96085ed24ba0fcc86488690bd2033c28486670ce61f0c3e2870d0ec61ec41a585cf0c36156c23f8a9109562aba864c0cf0a1218ec33d85bb235244cc17684a509ea18c42c58589033e0dfc8d74869819e1424864834b0e161c343b387d72216114c434847f0952283a885ca292572280a864c0cf0a12278c4e984b7240524be3e987a70b390ba692d83f309d60ba406785090a1e4974885892f0ca646a43f482ed09ea114496492cd166617ac0d582b10e1649843b38387210a2c648648b44a59346a418580cf0a124b2497881ab25e60d2c7c2926104de09d41c391e313294bce54982b10e1649843b38387210a29e48648aa2a5e3033c28489e1144e0d2c38592610ece0e1c8428a0d219228e2964c66d0bd6290e52189e1258f1554961c64924154aee2aa8f558c823d52497c0cf0a12143c49785eb241e2ac41a5926106fe4b42497ca47125e4b22885c0cf0a1e49749638b4b15522fe41a591a90e0a0c2c394833f02d205b42a68bea85d3142428792c10bda497495d91a90fd20ba417684f508a24b0c88552efa38a173a885c6671b1227e45a4910b14c94b0e92e80cf0a12362496192a58cce4a9451e89dd0e06156c976c2930c921a726b8cbf71556156c6b8834aa57714246c492baa5831a2c342862d0c46407427a52bb8cce033c28492c114824aec55552eba182181a974cb590b722672970c7310dee1c341a192e1044922c62c8858b075622c2973c30b1e1d4b962d2860aa5c7487c30352e1825a0ac296fc79b22fa268a96ed29b150d487690e8ba2a5b733941584f7b9ef6182a969c50f25a547468e89084a5b3114c8ff834aa5af) (ReplayFast.packedGroup 6 0xe9c2c7848d090e067c06484a523d60e945a98a47156227348d5c16d04ea46aa91ec4af09722daa917c5eb1a5d41be2f5906ea3d748f45f941318262059c8f59096a41f116426e50978c7a145484b840b06f248ba8f5c13123bb059c31e84650a1a13d43268f16a12f245481f9282a0b706ac0d4894a9d13193c2648f088263059c772813087af18b423383419fda102a098c13107ae059c720863d0a2a19ec81f92b907e6497480e905b0bce199c16e8d890f2217b439490970d1643cc185860304de16949798e89147605b41a0505b8cce29045f68b4d17ee2aac2f4816d0ab61e443e1905b0e523b3c1a1820b253541be0d5906ea38f2f8427f8beca19306ac0d48952a18b11645e8501d8a0e140c5ed4f659d860be27a9c2ff05f6099410143d782ce0f5c720c63d0a2a24525ebc1ab12911fe625c8b6687af059c77281670a2a0f5c2ab85e7026218f492e903f0ff20fcc6c485ed23d51fe6281850714562a5c9568bd687af04c41eb43d982da3d921ebc1670c7a145481f87f887a30f641eb83d11c81355e31982f88ff3059c1f98d571dca4ae47a985150ff23eee1cf92d08ff3199c3e287b10f861f3c7dd901d0bda173c307855b0ff22e0280ec6730e621a2c342830b0c7e3be472d90249f772fa45bc86410b5a195a7a9c5e9219228b451a816d218a288a772c51520a1355e281850702ce145495c8bdd16722f543208ee50a9a10ec969413182ce18f428689150261207e7678799055e207c2be49ff9ce219521c5c0c9069504c60b384650a1a13d41fe84011ea604c49358067203a3eec1f9838b0a1a0e9c232848d019213d431e89ff16a217a42ad92c11e2e49742f6862b14d6173c82b82930f5e067c954438b8a1a0e9c232848d0716032420084f5021249ac333863d00ce0fcc6ab91a30d8e1b347678673069617a44f1829d083e00f401385631e47194431b4d578cce28ec2f48f231aad3eee232850d09ea0ff4200926b00ce40747dd51a18a0e2d1a7ddc5070a1a0e9c232848d071619c406483f3147646847dd8d5797e2156c6ab51a1834a270a80ec113060a46849254f57a04a1f0c30991c69ea7059c232850d09ea04c41d3848d0192121c252863d074a3c5e80e8688874b18ac31f90570cb2067c6a8438b8a9a3d4c745420f80d23a2a098c1670716083c28683a51eae141c8288a3b168e06ac78b87290a0e04c47b789c2826306ac283812f02620ac438486f310ae270a7abc50d0a0e41445f643a582ce3d5c0b3838b041e0fcc52085e90a1a199c3ee87ab25822fdc2f683a4a05317b441bc55b125d083e0b384650a1a0e2c10792270ce20b741f98507205220dc28691dca053083c283816708ca14341c592270ce20b741f9920f106f40a42a4838b041e059c232850d07e60b7433892272052121c1bf9069019248240d58837140e49b62588a20a05312942618837a05220dc0d58f170f9a196c93b85b316f53c5e28684651e2d20de2ab850d08ca20dc50385b30cb61f343cb87050f5a15e42bb90110b9e068c0d6837f0706094c2468f7101921ba415682990d25483e0b384650a1a0e2c107922724da15240b3838b041e11949138507146a2de490792a589622f02907c507241d49b626184a50a0e28d45bc920fa41e48de0d289bca41f141c8dc85070ce2196c3eb92e104ea26f2904d2db215d3c5e3cb8705215e207c1584d579aae173a107c38b02ce1194913820f21923c5c7abc50d07e63d5a78bc667162a143478b91dda0a22d0278bc7c30f9e12e478b8b48a193179c978420f8a1a0fcc8648f570a1a414433387c30f9e119428684f50212083c0648489094a4094733864124ba2a9a107c6670fbe1b2c3e18ecf0272468c15882ad146a1874107905aa19314342f385e914124b0451e85ed0ab619044978a2289d702442754f579b12355e2f692c0903f0dfc064848c871748a40b3437b8192129424442e9808612320b3cd5705d24a940b3434f895e2e520b3c38b069e0ba45cf8669175a207c2818167143606ac2f5837b241e47721bdcb9f0cd24a0c205837906f643248ee481f87160d3c5d6881f143617ac92e8f56a3bb41bc543434f85d20d3c8ee92ff1aae47741a7838b05d24b7c8ac83f323d617b48d4830b0cce36245918a17133e17a48f8c2751cf947ae9419096a3bb4bf41a751d3974628548be899ca19318e414e864f0c6d0d3e6ab834ea16347ac101502788b22842434c1ab24e90d3e1c582e910d22ca4952838b24ba2974592855b0c8a2c8c2f385a7103e0d3c4f9486985d24a941c582e9103e497443490270a261534969843b1fda43cc345863f04de0c2c7728f85175e06ac50e5027a4ba0fcc8138ba1175e2ea42f384ff2561409e92e886907e6191477285ed087617f4813840b0bd2009410190b1219145662818507173142c6333867909fa462c3c88d8906161ca477c8ba29dcb1a2c84b830b087643cc6b8c60304de169434fc69f0cad2f1614e8300968b179c8588892948711645cb438b85d2355c9528d711aae49741748eaf07e62f148d491f1257a0c2c2059301004a008c00c836106da207c8ee81bd01aa45641c58b45167a3b94599438ba602474c3348455019e0e2c52151d394622a6c4dc81ab04ea3e128accbdf17d63b945e54bc59ae2355c174881f178a144c2a6854902d24b4c252843b1fda))) (q (ReplayFast.packedGroup 6 0x181a10fc1e5043d4e8e9d184ab096e2c3a6b3c1e52772359c2e853eb84160cf29f4c39d08ce1232275c43b09d54f9e031806505fd4eee03393baa7cb059417d53e380fe022414753d781224f5a9f0c25b04c217829efc1e505c14f760238588a7b74c7c25a84b716f64f662d7898e9e6b023479a53d7810a0a3a9ead14d08154d06319818f26814f4e0f28ad4a01b008480653bb86da009a392c725159612dc56c4725896a4eea391c99d03862e9218bc3170be717cc3928722800f036c003874ca7a302c406d53cf8512090a97fd2ff152d4f0e261848ea34f469c25c93c2a79b09d44dd47078e0e0aaa1bec6350c660df29e5c1a51b914f2607a82d0a78f09a40e653b78abe24842f2818d276d4f162008414a3b707941114a439486476c5d053c394da29cc25a8a7aa783265c4d284b313854efe0d293bd84ea08720eec1a503b94eee25c8ac4a77306947ac53b78bca17e4100429f853e0a84013531b84d6073296ad31b151138867108b1b165212cc5a34e21a5aa12dc25a8b129c33388470c833b1b694ed6153836e817702ec05e8636a767134432f53b1852a0a4c52853af8e0e3d629d6c159201d4eae4e181c317e14ea623684f49f0b0c347c253a78cfe18da9ccd3991d254e969cc841aa42348445af84b117294e8e58684b116394e860d58a4486fb0df4985539f9b92377c2e68ddaa73b155c2e7539b84de182a99bd3370fb94d769ae8224a73310e4802536d8aae06ac149936ca72f133c78d504d8a2e41329cac32f272717f434353918a521a2a813c455204d290e22a8a42a5fb0cbc97e82f8a71b0a4c9c690aaa4f706ac93d90aea71f3b2c1af538d894a12240648ef2874b0e942bc538b873e10529c4c39909194d8e2f59362a70f169c8435385813e1a3a3c3c7870af14e0e25784b514214d8e0d587c30f323b3c15882ab019218749b1848c9ecb0cb43288f649a5b179c6965019895e40629c0c5eb0bce291a9bfc5a71e66421a9becee30f711e1e3cd8786a46348c49b0537b8142093479653798b4e16d44df4d598c8a35629bbc42f07ed39c62f585e7143534b632a8e711a59215e0348856a6eb1dac3e553739b3212029b8d3370e054dbe91b929a9ecb0a747b29182a1c70a4c871536d8d3a1e54696536ba3524d2c298536984ea26725ebc1a917ad4d9e149864b0f6d4b2e2e092caa6cb06ac13a821e898b131432f536386fe15f29b0c5570ba14d7e0d493569d43199c750535d8dee1e7a9adc4b3070e454a9acc70524461efa9abd29b19ca34b29aac6690cce28c29a9c1ab21bb437469653518cd2199c5ef534f8ab628f2878c7c50aae43c29a6c1c30b3d4d2e774844123514d2621c8530a68f10ec6d5840a837306ac0dc53458b52421a827c517209e46a2979d2f313e54d0e7718794a683162402381b4a67f13442df9132a033190c80c533d8bda145c959533b8122099c3f550d78bda435a99cc3f306fe105299bcee309bd4b2e26892caa66b0afc17c5333804200942374ed5863a3b52998c5fb0c054cbe1498ef2a65b061434986e91ee14c060c69300871f1a3439a838ea02b190c80a532b8a2e1a22994c62f0d0d4c9e1bf85908f7311543dc53258bf614c2825d04b0e1a0aac30c861320494c7e98f85ad0b5e2622991c61905554c861cd858ea63f2d742dc89a0a63b19a43338b9ea6372a942598a7aa6330a4c32282b6a5ab4b54590531584ea0cf296ac4b91619469e54084b714e5392696a91a71c924c5298bd30b05f14b5698c92d5262d4c665c78ba909622d6298bcb7f09522f1a98acb97095a2d82989c43908764aca988c2fb05fa0194985530f80c6019417e530d88823a42985c2a3054a009a76ac2fd05f601943178ed4a4cf499c96f5309863a0d62983c6690cce2f9a982c6690cce2cf2825c7d720954c0612d8202a5ff11645464ed5863a3b5417e92fd84ce1a1a97dc6430c8a2a32978c0910a614b8617c85db8bb618da96fc31d0d114b4e31d82a30ac618da965c2d90cc9465e8cb84dea58b1294247522388a2187c91152c18c8612c481252bd834a0aaa911d22309194ae674e81b4a5631c1c94d52af83522542956c29d065a0bea954c29d065a0be2941c1a5253548d63c891f78e520d0a8f0c16d1e2e04ea8eecd5306364b2a84bc21505613d5e24f876d0ef535467ab860d0c32349a5f7ce730f9a187488943a58c2643720b3c1671dca0e92513c7bb25350f5e6a8865a874b47740988167074a425c72085150c7a0fcc92e903f07ae289c5e98be7203a291c5fc8bfb1562116432586690bd64782513cbef246a47dc2838a27260a196481287cd0cd2186438292af14612fbe5ec8a3917d62fbc55186690a064bea8fbc4a5095e12e438a8b6a944f141c91a85eb13fa28c48fb8a26a46b141c91a8bdea3bb059c1d28e410a2a18f481f92b8874b059c286905123ba0e9292fc1a90561492e2529068a45f032426490689e2f1b1c3668ecf0ce6186415643a582ce143423284f5022604c431e806707fa390492e92c11e2e40fc2fe863f01260e94232850d244e492c1bf922f250648f492f528397f2291c5c58bfb156206ac2f585a9253649ae6729086a4bf48bc32c87d70e6249ac5a589fd0bd6497a935c16d068609bc8f551a38a0e468a917cbf317d62fbc9178a38a497107c05391eb8b86182a1d2c63f0c56) (q (ReplayFast.packedGroup 6 0x32dc62d4ea98cea189c754908f001e13e265bc5370a7632daa6ac14d27a1534e2aa8d78a9a3033c5b054cf82ce13ca750c5e71d41533631c863d019e2e5aa65c64520a953260678ba8a98f023c74b54c58c7218f406788eca98719d482e54c1a816180aa5ec0cf297952fe2d284a50cea18ec25a85b5178223d482ec60b20ba1542a5ec6390c7a2e5c31d863d172216d44cc54b782f215429c9c62302b205fca5b8325272552de0ac817f2972188c0498441296e1a1aa5dc74f07ed51260189448a97319d4313808b27fb4ff429854b7869a181aa5ac63d019e2e3a658c497092a32c2a59c29529630794173534d8c924d32a57c5f50c0552b6a36917b0c0952ae7028d73056a388aa54cf5f03b9529e0ac815324cd4c2618e934b23523ba41819308a81b0bdc76392e0a613503498454a58a123bcaa51c1a722450de61bc84ed0815528605d8026a93f03247ad84a5247545ae804916b09e5527618582e0a937431c101549983562fbaa4bc1a917dd525628a83a7090d502e220940aa7cb057c9f254938a1e13caa16c1c328593e86232829d022a3e82a2fd45f064637841ae817711c9524631e850d0cf5523e33c823e93db27b40d4893ea91701142434ed79d6e114c76b4d7b83f20bf417c8633018646442f24d01a91635ec680548d817202f427a548b825a3402674c12d024233a270ece1d0b2e37daa44c497282950760a1809f0d6d35fe13382069a9b19240e1941c8d4b398418686a49a9335246ee8e1b03aa38126a4cd4903b6075c6fa4d499b9a07646e04d47a8121a22682c515091d311e2848790980b130432f4c03980a311c0968c02980b049c0908c0499e733cc09381211a0933ce679812d1afd34d669a8cd69a5734ac6654d3b99ba34ec0918d4c9a6734cc0918d469a6b35240918d349a5734ac0918d3e9a0334040908cee9af7049c6bd5487835206944ee548580724ae205ac0b501b53c662888f18a907431c7625481868e19eaa3fc497097551f6322864314dd51ee0b494798a2251d2171c29b05c551de0af8116a8eb130c2a84ceb80ba016c67553b5804a008c9da47c997d22eac25a8bf6801f10dc1b983c2801300241dc800b001e1f227d3c3cd1f4d14f621a84290a7951ce024804b057551c62029008a8df142c29284f4a8db09ac0e850538a06414a5f7cbef074b183c1d24bef97de195aa35c0cf0a12480a835c51920d551a62118448a8cf011c0de54658dae4a6a477c50711dd46162889184a8c7145420f475d8eba1672a30d0f30bee177aa2fc17106420d72a2ec70d1eb1506e2ab879b0f62506c2bc4f83860e3e0a9ddc0472775516e77384dea8b344cc252879111de1ca48275457833e090aa2ac59b0b2a38b2a29c74700211c0679081ce84f7028413d84490eb61c02a28c14f092a4f42a27c4311cf5513621284971cf508162158369076d080610282010336177aa25c0bf232151261b183c9288f11e41c6543b8abe17822d1c5a328760aeaa22c5f50c0950e6a1c8728a88717d42f0516d8a1a45b2a20c4c91d0d50fe7ad943d9b324212995c30b265550ee24d869ca4f3141493c44a1861a50ba22ec0b108ba128236ec43303061b72a1cc719285d50de28784f4a86b043c7b95431a4ce04642879430a867033c1a554318c462452a17c29505c550b614d82b6a8570a4c8f487690e1a46eaa14c3a320c5509e2848482a84b067c1eb54238cd60a5434e54218e0a19ac14a869d0f2213f4911541f87d21232350c6a10ca9507614d830d056d506e9b0819f03c608eaa0cc2890c154e762fa8920a07b0c1481e474b8e96163a9c5c5e727394d862f39360a42714549c551598a1245628b0c5dd2425224e2f388929f9305947e44099860a4582015c0990055426e052909aa0ef143483b54178c9e0b5c10941918cce064234bc0490d2d449e02491268dbb166c36e81c6a82b05049e84dbf80b636fa84bc0391e09086e84b82198cda086410d91f6a12f1e443e187291d9e425c1a14281850e0a0404954058a165012a00c5130a994e9618e835b050e3b52975c64d0d0a09b48d45053821e137a437c0cf1eb5174e4378a9325d6144c2a685510a4a130c2678a9b150e2ac422c864320a6174a975ca9310de12942a88511150e50042548ab125de29e2829c86f0ec21de4289854d0a2e149454d850122a64ce426e4ed18a561532693cf1514af3b447ad486f94ae21bc69386850d123fb413690529a4f14a452b886f1a4e4bac3434d278a261494294852b0bfa403c9d24a578c9a2ac40bd8a690c7e05a452b94011ef209bc303886f02e62ab60bc88e494af05ec53485130c5a188c31f8aad0c9a2ac452b89e1152605a469387d70e623dbc4b04d278cb2498c25284b11552121c1d18a7894af2a4c81f8a57052a50547ad8d270e1a1294a0084b10fae121c53c926307462aa2a0ac0c9019e2a1ca09c4c322e1415682a865691cb17ec472541187fa13caa07c5291fd950361ab940b84c242f2a04c327064a024aa03c17d06b54a7e261929ea80b14942a6530986064c22a01c16d0a0e14faa00ca8709562a4a9ffc06100ce10729fec06300ce13e29fdc561073a16229fcc45509014b5628b854aa34f469c96a53f7861a1c1a9fac5630362162a9f9c2410486163c14185630abe081a9f8c24104860a0c10353ef83ca41129f6c5f927c2) (ReplayFast.packedGroup 6 0x18e431e8b8f135252fc5e34c4982ba031a0e2c28905060a2c301801b0042188c31481cd038a545c07082d1059a311416780f9020a33046188cbd137f12543ba41c5850600840e686030c7645e401189bf038a318c2cb8cb318d907164df82830042073414486230c523dd4a6181c501c2041416641c585120a0c01081cd137e0a2c7ba94c30c06006c311862918920b4416682cf01f230f42cb8c391902307c0e28774987b30f46578c2919621dd2a61c63905b632642cb8c749eeb3dd430149bf8c06008c4df8cb3887e0f0a4dfc63b22f226fc659810518d132ce31d9179137e31b400d86390c7a530c63887c9189230dc24b8cb2937f0a2c00d951b298626faa8dc01500aa18ec1f5810501e603eca8d8c97193e30ec64c8573093a2f224dfc2830042073414586390c7a3124a8f8caf137e31ea624c0e901e203ac05f8c4918a60484612551faa3e18e431e8cb3038a30e462089bf83ae26844df84b513950716301801b093a125c65d8c811d2e0b3c0af818303ae32940e28c4a99672f442da89ac991332242ca859719653226644859318f5547e31d86390c7a27143e481d7190154762558b66aa37006c31486271d2e058c0af80c6aa33038c16855178c720b6c650551380fa449ca7fc00d076d53e6756815d05f152960b9854ea8cb05cc2a553cb82be13a408d52e5a68206da408c4551022137295fc0c3022d49f691289809ca302ac409c03b00a90f561ea8e50901f133c32f4089a4fa204c04485b924fa203c69a88cea4fb02242d7880f0b5a34d43ff50f982da3c52871c5571ea3191487148f3819e4afa46cc8d9095612d447948d991b212bc46f4ee780ce01848a14ee188a612ac23f4e1d80ce019403182fd060219e431a84f89c1b033ca524d3b9cce3b847304cf999f234ea6cfc5090a0e172c46f48c789fe172c4634d75897e15426a4c515074e4ffa407c80f011134f628b888481130224045801f078534d6033806107421062694c2510d2d33ee18193e698cf3b9c27148098a0e49f23fac7f51a511fb667d8d75024e34f2378c5e9043e202437841e788b2137a0dac5070cd6052e0b692348113022400e85a529f234d40a581cd25ae24dc40d85b111a638346a480610026019400e81b529ea08fa0a5cd350b4a4b3c69a808900fe019403192e5051e052c44f829d1d59052e87c94f929b624ec40d826f25ca22dc0448c6703ce24dc2d887ed003a0734031814b1bf6367c0eb82df1ea23d620a5c06700c2015c03185930b2e345c6fe8d971c0e10ac16f8e1d1bfe1a0c04d8e0302961a3a87cc089126e00740e68e0d80c2018c07f80f919ea165c87c8d2b024233f60938cfc98cf24dc00e8089039a019470680ff01f2319a706cdf30b2e3832972d4f929b624ec69a8063250a35a444f884903ca0b4c424881b0026019400e81b5279534d6a7c92e52a2601fc00980551ad24cfc030806510e624dc40d82db0c92070c69a829329fe0c141858241056e067ca3255158e0a4a6aa89c08900fe0a3ca80831d06a134d60448087066e00740e98873116e227c49b830d1c3933d667a8d34aa230224043806b066d543e664857319a953e62d2950d29f224daa86d1332a170414880550980ca018ca83c32d1789541603380650bc9540e3a083b8aa030d44a7ec06500c653f2a7fc06500c60c1417e54fd86060bf2a7dc4d1226553e649685ab103553de89282aea9eb19e41d085bd083e16447a2860aa47f17d491f9442a9e73a6c20d54f1804a008c15354ef8a2a0e9c3a5535f8bce4d7a8ebc893168a1e7c30991d6a9db141c2848ad8a9d7008c2359477a01251dc27954e98a0e2c824ffc9ff1125466e182822b04be466c17f54e78ce2525e2da9496a9cb140c2848ad6a9c7141c2818b36a9bf009c08a9310a9b701940338fc4a3930eb48e454cd8ac606c482b54bd8532032c15653938a0e1e4282dc22b1e9d3e1e1ff85de994f18a433b806500c24f9c11f806a91ab03bc165477591aa1dd4a5e863d1f0e416c65380a908f2326c5c785352726327aa44c7972227444c30e857aa8a7055c344541589e23a4291bc0250785416e07f87749f0f235479b4189830606241554f378c7218f47244449884a112265ccbaf0352269246ac0cf0eea5334252817902e652f431d86250c7a2e4446c88d517de179c5ca92cd27da024c21c84410bbd32b63228f492535329e64b83ed194131be0238f87075d316e82d923714691afe35f89a898a31874155486990d218ec31e94db128921a631d863d10d11dd6067877511ab18ec31e899903522e423bad4df297a314446a8c6901e230dca0a86c10eea316c6cd8c61825a301a62dc3c5097614ec63748d5a97a315c1e288d5194203c462294150d821dd425d853b1971235662b863b007206ec0c68181036e538446a4c578c7600e40dd818d036e19dc6cd8e83047d23561e283ed11aa03c464b8c9b193214ec21284bb1cf630fe39e877091ab18f446a88d7171e14ec6538cad187e00c41b180b11e6e5222628c63b0c7218f46298c61189a03c40db8039186a316c0dd8049016206040c68c5100ba538462c8e4907da315c018944d06c6514aa70c67707ce3e5c6cd823ea9bf1294a6ec6750aa1536e0d48a16a9b318ec31e8ba303522672a4cc5eb29313cce7998576a9af033c5ac519580e2090a65bc4a5232a))))) (q (q (q (ReplayFast.packedGroup 6 0xda4026842300be3e9c3aa87530e9e1d341fc85f10c02338a614c09f084614e422387570e82081424e8493185130e661c81411897301c6614c39985e013402f8423013e1d343a98c11013e075c66e4c2f848a091c1248ccd21a2332a0c9c249084a013405084410876337c66c805f0326331c0a285390e9a1d4c6178c35879a304a617c425088d30a66618c1f81e633720c9c05f084a01346148c1f0e821ac40a78c2e803b064c0c5823d003a02ac9988f8a986710fc30146dd8326062c11e8f99186516360c580171992163436e80549867095c301458d832e064c666819f010a02ac667823d041630cc1f383e319c21634a8781db129930ce01283bc983f081460f8c2f81d6330a60fc497183d30ae050844c98530f3460fc10119b90b061608cd08ddb1bb402a4c1b88720de260ac3e3102530366638c0981fe33421ddc59b08660284668810501fe337466381d7079a1d5c3a083b907760da4604849319b2303466f4c1399ba30460828cd0981f3a6c66c4c0d828204fc662944b19853026005824d01421094026868e980f03c46684c019f1a50ba5ffc2cf0a9121061f08e0e8f834c5484592bc8dcf41f424446d391ca181a0e2c66703891afe680884087270c14a7c41eb819e2ca20e2c6690cd62bd206fc5c30c0500a60148639051207ac16d8c5301be04047ba40df851218e40f582db0052314c0758c3b01be30943ba8497092a326464f8159038907ae06f80290c4618a40f580ff020a03c460d8c5d186a30043ba8497092a0b4462c8c5f02ca07120f5c02918a607ac0808c9c83d7037c612802918a61dd4075802918a6188c3148c3b0596125c24a81571932327c0e2c43d21dd061e6388c3718da536460e40df805203e407b8c528053037c31e8393005106067de86d280530a2431c802905660b6c6128187051218e401482b305b630940b48675051608ac11a8d9b006a32346348f9b00ba06140e2802f1eea03cc1f283eb18762ffc64d8c99192e01240a080b1192a027c212836304a21e12014c1eb01f600a437381eb020a1afc33b8c071cbe072c61d8c69184a09046468181009202c43e0802f1b36017435d83e507d61a4464c8363192d301e01486e703d6041435f86750c4618a414582cb17fe00d4601c03b083d2ffe08281690cea01547cd83e507d60fbc3018c6917fe32846018c9b0a72327a601c63b1876326464b8c9f093a3ea25ffc2cf02ca52e2373c03917fd1afe07981eb82d219d42a881eb00521afc0748c9d1e6e01445ff8ca28d7f05a40f580df0c7a0e4c08341eb81f200a4144863905b60b040f58c2d02d21afa0f5c0f90c720a2401482db057e0b040b48209180231046018ca5028202c43e0822b046a366c35d86c1191e31c41e286e70eb606140f58c4b196a027c3e38d29296a32ea600c0f9051218e416d82c10d7f19d431c863d0aa239240288bff0d7e1b7636e8257887e095a5ffc63b1f45095e91b931a8053188c3148639051200a412b8c8118ea0b6c07c80f105a2307c61c8775025a125c24a8c0918f632146cd8fc90dbb0f9c3014257820a31d2014c02901d203c4612816900520a2407994dd01e20a0c64e81c518d23da40c3c12d181900a60c3802904ae04b407d81051849095e0828c0c805300a40c380df0512095c5ff86dd1802303c0968c289803027c0eb87570d7a300406ec141092e03725ffc63d072700dc06a42578c4618a47ba8c0301f20b320ebc4251f4d00a63148623051218e40c381d705b60b4407c810518061b74600853b02d219d42a8804b041205046038bff072618047cb8c330052095c8b4439382d219d42a8828b0c0630c421f808921de0b3c0ae8392980f18ec14581c5025a1dd4603849521da3e7c60a83e702ca3a5a601cc13025a30b236ecc11025a30aa1c9c169180630c461784951961075e33a828b181a04b4612803700aa0f8c20f4187830e18a431282350456067406f80610cea00d46cd83e3004e0dcc20a4187830e18a431282350456067406f828903ae018401a8d9b020a009c1c983f083af188c31482cd2a2e530c63481d712bd061e11a822b02d2180465f81870c0208d41158d9b07de3fe464883c50db9061e0c38c91806a53820c3cc9102d219d431d86390b863e6c07c83ef0d7e061a797c0b10d2d061e0258c8f195e32d4620805d030e109404f81411e5d32fe3008235045619d401a8d9b29c20fbc7fc83c51f3632fc36e80f90d7d32461278257192134a602e8d28a9b3125c3ba54bf807a03522e6d4690b9a1d543a783f8a96b10840af90eea327011406a4c178b2e318a600cc17025a3002877c63b0cee0a2c49a8f8f00c243ba7bac6392325328e6348c25038b31243ba40df8c7645e400a801b004219d41458283051201541e281c50c023e5c1f78ff9039a037c49a842119461b7407480eb1f36314c64d8c69193a309429d8c492969328e31d9179015e19d431c82db01f203fc07882b31f361afc65a8caf188232fc6408c5d0b36095c04f814104421a5a35fc6bf189230dc24b8c6c989318ec31c8c4929b212ac5f681a91385312631d86390c7a129c2578cb88d7f18ec3ba8c1d1856306c29d86be81bf18ec8bc86230c5218e431380df0dba0b6c07c8c4905a11b7631d8c69192e328c64e8c3b193231d41b184970b361b740d48bc89887125c2498c429963) (ReplayFast.packedGroup 6 0x80a0c9c5090a0e2ea20aac6330c560b2209ec26d217d03b605c811881bb027c7f440af8106430a025c5390a41007625784b51639002679081cc800f012c66b800719c202246048cc7003a332c2cb80dd0106021404a80ab027a333c66d80af049210941e783bb1a0e002206ec04b19ae001c670801d1996165c0c98ce30112302466380dd01da333c13087d119b6024c66c8425079e11041b483b919bd03b6665804b000e338404480dd03b2055404980ed19b505560038ce103b2012c66b85970326338c6048cc704ce09b46668cd3032a1bfa00ec19319c6001c67080891812331c06e826b28da434c98d90c3058a333400b8cc9038e024c02a83c5003a3024663819319c6336c2208cdf0a720554210805d0096335c026844d191e1d6412386d1199e05bc19c93d6838f01740258cd7009a001c67080950156333c66d82470416076c2128f2c8097064c671804b087e32341e0404b8326338c21f800719c2022406e804b0125065636c86fd04fd012e6048cc70326338c1368cd30286099c666805d0dba333c0038ce104d6332c0ec804b048a0b0466d827f0df21d342118cd906e632ca0c9c5ed000e180a057c249084a0f3c2cb8c2b0eae1d0436c8fcc800f001c67180af19ae0f9c0ca8e0e815f02bc6678c2f180e330c66d8c09198e05546098161884a05041e684970326002ca894007815e333c6178cdb02aa30246638c0719860504024842902c2335c6088cdd03ae125c0034193879a064a0b0c3e7038e0f9c1278cdb02aa10a46038cc3009202bc6678c2f1812331c0a091f8815f30246638c7b02c2338c0578cd082c3336c6048cc701ba1b743e88cd70be23362057cc09198e31ec0b08ff919aa336c6048cc707ce335c05785f119be303466c41619ff233546038cc3020a33740b08497092a335c127c24f19bd058666d8cdd07a63024663853b085205546038cc302822d942a7824f19ae17c41b182df19b210e40b047d1887625aa1ddcc09198e14ec60f41938282125c16f4183884a0f1c3e840ed99ae332c0768cc90326060c67140ed849201340aa8421010a0eec671843b0882336466f805f06d230d407680090d62165c3a08ce1076e124c7f98cdc9963157c2c7484186d62102651c439282932862ee8d7e993f02141de413d81ba076409e4c85a86e102a625c67d0c6d30e61038edb040530a676d8ec30601303e342862b0bbd03b60a78145198603b466347c7828a323a057ccd7078a303c2c9859b19c2332c1f790cf19ba332405787c6981f335c1b18425078a0ee61dc87410eae1f1a606ccd519ae0d8c212804d00ce0f140aa80dd087230346718c09198e02ac62f8f8b1f1e097c6658ccd19a6166c0a195031871303621c80dd12d7098462f46df8846111a36ec43f01ba098462f801301123e5c67041c780be303a0c1ccdb182605546658cd70306071c36f875b1812328a16fd127076d093e7e0819586e60dac20c416181ba0914126813d98be333a06ec0dd078a336c0408cd1020a337440983d319a9037666d813d0846336406e8cd702c233741f28e9a82c306546658cdb027a109c66f816519a6058c6618159198e057c84e81550a763fdc7de86c0827b336c09e8155813e303209ec0dd19ae336c6048cc702c20f9c1f183e519c2335466e853b02aa037466b800f19b60654665804b027a023466c8365088e1d5c3aa87530e6e1d3c3a6916507f2093c1248cc90b8a3334667818d044e080a0b0c0dd19ae023c1e0415580be30a206ec0dd198605840798154857f0f1c7e9415599b603746618155198e058c66f853919ba153c1e6849316c9058666d80dd1986056c662805b027a0654665804b02aa331c04f816119a609540b18cdf078a323a06ecc13181a336c04f8c9f032a332c06e82bf05bd1636863820685bf0ad466942c1813a303215fc13d02c205740b28cc3213a451466f4195857e0b040ca42bf98220afc2c68cb0857f30240838cdd1986331c36e8cd7092e0afc66f8537294a26a215fc195057a0afc36e90d302be331466982df1999065636e808d03a6397c0ca858d199a335c6258cc319a2041466e8497190a05940af8cd3198a0b7e18082df12d5321636e8e5f011a074c0ca858d19ae312c6618cd1020a337424b8c09198e337c29b854f1351312e666816102b6058c0798cd3198a0c0466f8cdd05be124c4b546dd989630246638081011a430c0e681d11992005c01282b300aa321467081db19a2333c08282d3051e337436e8cd71942336a642cc09198e0fbc7408c8519ba335466b8cdb01ba3a94a264cb1811a07321bcc5e106f1039e0b080e69947075c6634ca1813e037464fc1d70eb61b0235bc42306ca0fe2057c03306c6027c212804d0eae1d6c3a0944d1cf6330c2498cdf21a6058c666805d030a094c34986b7015e0b140734c91802e0732162c1410286330c1628cd2991f109c73f4c8d81560f9c30540078eae1d4c35e8006990b0f9c84983bc98f7004c033807f01123364670805519b60f9c2f88cd698bf02ac0494c598286092c3a64c3980ba094435840ed81da3342614c00f19b117c661a85f11872333a2f8c09f06d2108c0558c2919be17c40a18141027e334c6618cc501e6018c66e82cf1f4e338c3ab87410772166c84782c5199517c604f8369084617c41dc87410eae51a22f8cc13013e)) (q (ReplayFast.packedGroup 6 0x38fca2a8e048a47142c29184f6a8171a1ca058688aaaf3a9405a555592b6258c25a8956aaa706ac66c4f91a22e3e441024f5f9ebe0782aa8c5130c16106c053915aa8b716f4a2d93f5072d553e0fc943a9213468c2838908aa9b17ac13a81a7183d456e20d915b08294e069c08a410bd22fe2aa5cad31712265c935c1a9222216ac93542338cf219dc7368233083e161c30555498cf2133482e55479cda107aaa2d4950c62415aaa1c4ad08b214643b7419d83ee159c0ce5541898e09faa9fc5f50d093bfe77f833ea6fb043ca90886f0a6e4df43814d999b32440aa9ec16d021e1c5aa9dc4a11afa353237ec6790df943e60af811a8f731c6c38f87630d961dfc881908f0a6e1ee252bca5721f13bd61a58ef509411c5e1868717094154e63229136aa6f140c5b74f4384961bee01586fb1e8554d637f8606aa67431c11e55318d121e3ca97c517280554b60548f9eaa5719042d78656a87350e419f55298ab64d32a93c1570fb1516ea2d8588aa07078ca8155258046006406a55238fa244daa90c10f2973033ca5c545b88c206cc2c85371821e4dc47ad42e3a8b60b8a408c0cf1021547e0678a4caa37033c85151978a0604d436386c31d9e3b8c8cb52d582d24b52851d0a32205025e04b86a6aa2f14240678f17211d543e335830d06e1540e137823ca9f3025c03652bfa57e3b4c08b54eb852a06a486e54e982da23baa70c50929d1537698d82d0a9b3179c5af54c39746179c5d354c1870e0b12a5cca57211d479e0b680cf23cd46fe0678ade9b4746fc363425184aa09446f94d1d9b46048c68e41ed848e07b2a5acd99055d3cc60848f30a6eb2b6c57c93d11609039e31786290c6a1632060c0c101cd127e32184590a3219549ba849ea94b0344069802682c3027c0b041d7813e075a408c5011021513e20094ea9af70c146bd421f8bd2087a99dc08d267540d62849034a037141c80d51178856445a8b0c51122c10efe31283be857f109415f46ed81561bb29bdc51527113ece1448fb29b17124ca274ceb8a26362a172c50d05c9056e02c8cea823f056c08f536d8bd64db286ec5e721b910a6214937a8fe3179c3f854698c8624ba8a8c50922a1455e3209156a6a717a49a953578bce4d5a8c4c5eb23114cee192933aa78b143c9e253cf860e4f3aa1bc5131f3548c62f392309dab0c0c76a53d18a124a02098c5c5026149062d992408a3f147c9e85427836e06ec0c6948e8be313c42f84f0580863c1205ac147016950560b8835ca74b13c474c51738c5a45ca9aec511098215221dfc62b0c660efa134c26903a14d26316949291bb2374316902ca66f0c0c9d2529f8c9250b2943c5bb2209497e14692378b7a182a903c2d9261147e632085a70bd641027aecf5d22713fb62968feca363131c83c5169821213e28b2d17d25ee3dba8b0c4c109110e561ca8486a28b1944956829d065a481a893c503021e4cda877c555269943461859254a19f0c34171812123994336a00817302f22394342868b0c0e188c328825f066e5004289903f02ce1b6c20d80411b9d42fe288929ea17715542d4859ca15301c49cc4e0b8b62070c705509d8a4a4aca241c3070905424e0679426a11f033c28481349a5f34bc1bf92630f9a50843e5507d8af233947d350638a1e10041cd841c9fef14bc6074ff3812614b42ff8c0e9fc314b47f04fe9848608f41828d7e9fa30e848314fcda982182a7d4c515090d3e664a18f9913a60a4c7d487090e061e9c3878fcd0b4a16ec5048a0b0aaa070c324934d21ae0ada7e6cfa90e161d9c06491331406133c2648a07210a28027dec1ff03393ea67cc838b13a53e9e14a82ae862b0c548424f9981920b5ca0b8e87140e280c2648a01210a1da4386907f1286497c5044f8f88523e927bac2cb059a09a40044cd799ae1a2277fceff056d3da63228f629e970c7466b92de9e6f192415b4ec38dc2077a74fc1a918a139fe335829b0f7d31463e286730f361c346284e7b8bd606ac3cb870518a331442bc4d07838e18c4a384d01a92e259a671c4af227133867dc85e499bf37046eb82b51ad933762aa86470c41217e232840522d612320cac55f038e32c442f818d007e08bc0ca4cdb8742164266cc5a70c823d2a3d0c6470ed61e848664cd786b20d5ca05868699ab09a47ea4cd38042009445883ae99a314248d84ccf880a447475e91430c6633360208fce9997107c287840b083133262fa9180998f16f48234c3f886214dc24983b7187e12ea3ecc7d90d11331621690a899871f0c30a8576997f0c1ca4843bf86ea0efa647c5e5081e09023a6c1a90e9a0ac2646c64d0b8531ee2028fdc986b17d42028c0e985f12d48204c2b8ace071a277c2f509dd307e9ae8578982719ac8124c1183f20c141204c0d83520a547a54c098a2a1fa2603c31d269517e62fc8fd092d70ea48aa47d18c8619045dd474d99ca15ea37fc23d048619e4182916108351bf620f841b06da102a37cc06704d64a1a36ec067087242ea36cc30306b11b4633c83588be3057c9a445218c5a18d4165448385120d5a21fc303022d1086a0783bba96e024a1dcc2950bce06aca5981e52312049c15742c58a12033c8518482858308747da82aa84ff0e7c682424f8746122c318906284173a7c94141db83f217920ecc0270ace07fc0e3c4050bc9065603a80831d7a) (q (ReplayFast.packedGroup 6 0x119428682f327113ec60b582f308ca14341d4848c9ddb14348304ecd9df2500c18585171f5d3aee2af94429ae30bcc0b58465282641a426484a50a7a0c5c3338b1917162dac5be8ce30faa1e3ca018c778a2e0b92179c16b0a1a119418b80c918ee1934264865f090e0dfc17985a50cde199c30c866d055a1c24767879b198616ec5c142f38c9a14342328f770c7a559c202863705e613e2645c50d0982313a63fc66f0cce19b46a88b8a98ef05ac63b8c798a1a14948284c7798fe05ac7bb80c918ee559c2868465062e31e427c82ef0bc931e618b816b1eee032463b956718f10bce179903098ff52440b54c79881252940ff944298ef19bc333866d17162df45b584af1aa1313e292854891831494342471388fe3beca0144338a1e10142f182eb0cf5101e2038ff282d710cc389872b06aa05aa389c8c10b4a19a421983170c3218343e787130cae2ddc774830b065a26345b98eed14e105ae334816b16de14f458888c382da0d0a460c603086719a433385f516e905ae334866716ea17d46b8862b0cd2199c5ba831702d607f42f0416b9d7619a44628c770d1614ac04980951ae20f043338b750c562dcc3288a710a6614f458888c31182510c3038e5f217a26340e18c8b18fa313c63c8c7f086605ac12c8fb098ef19a46b8853d162219345bb860d18ed3aee334866716ea0c5c6b8862b207614f4042828f28c135c6334853d1622199c5ba83170c3218342fa9031131a0c2c1968b7314e2070c30382b704de3f8a63bc30b1ae2181a29ec3170cce19a418e853d18ee14945ba90310a7a31dc29286690cce2dd4294852b062e0c74a7e83030c5e557c0fe809302fa3b3263bc66918ee199c5ba853d062e3aec317862b0cfa3ac47f0c5f10bbd3aee3348c770cce2dd481c831698ef0c5c18e8c770bea568c8184c7798ee14f4297852d0a2e0c5c18e94fd060619bc333860d16fa3f845c5923d20463aea7f0c3171e370c74a7e920698ef0c5c18e94fd240e169429e852f0a5a0c5c18e94fd0cce31dc5c58c839d96511263bc5a50a7a14bc2968517062e0c74a7e83031d960d6c0b494450cde199c5be8b6b247a3d7229ec317063a14f418b926702260c5c18e868b29fa0c0c472828d02ee0d6a29ec6670cd23ebc5ba43178cd619a4564831715963f840b49404862f19ac63b8ad3159e0c5c2d78966862f19ac3338ad128ca2acc63b8ad3158e12bc5678cc914963f8433786190c1a185432a87d30f961f543d3870f0f1e259c0e1934d056e096429e8143062d31de33594651566199c5688cc9149617d432694af1dd23c6c4b38acf064a070c0e88c830cba31da78dc4a51e353f86334866b15925194559866715a25684569864d1fc221e42fa90312b4f5024ad2c28d0c0d5686335866715a219a456485f52b42568e315911cab4319ac3338ad128ca2acc3348ac9158e17d443c90311fda1a141938ecb2b421694a2255a18cd219ac564866f0c1a145c2928acb095e3aeaacec78b28055196335959d158a1864a32870523755196335946515a6199c56887290bea3ba41858f10ab3b19a43358ac928ca2b4c32684c90cc603e48345465a8ca19acace959fa7a22b2aacec66b0cce2b443348ac90a4a5674316953eab3b19ac3338ad10cd2245c564559b9b1e2b1aa32c6690cd62b24337866d158a1434232959b1aa2129456384af15961b9e292946f28ca1b9aacdc6690cd62b2456280c9109a41a45638acb094a338c3ea878f2a5e19a43358ac908ca199c48b8ad0ab33142c2929597899e1522acac061297e009c732959387323ea2ac8c2f50235563e06491368d43183430b86a0ab1b067c88a4e399c5238042cd8e38ab17145c907543782f650daac4c3f3083541962869064ab0f10941db53eb861a4fac73055858bea0d52ac1c4af1eb954e61499538832317a40c855818b8244026efcdd91b82166c6ef557f821251baabec0c9091d35d62888d74aaf71e543cf8f4d0dee1c341dc4f4b86060c749878f4aaaf3502466b5261a4c255e45fb85b7171155e62d885ab170949864cb89c70b52272a073c26501cd374e86991829b9b373432e8dd2a2830e9c28a9140a027498415686190c3e404a262c5bf098950b605481011026123a47bc62b11ed41c62dd84c920e1093e263824e8daf1b5c15d418b8ac6062c2c550e5861a50b4872952aa7074e0c51084ab1429544e4499073a0e64e2a6a5c03700a91fd66cd84188fdb1fb43fa4d099a12049c0918d4a9a13001c0908d08a383018c8e047ed8fda04b40908ce69f4719d42a44e579a3e04b46db4e4f80fe01521afc67706bd327e1f18f2887ab0dac1f18c9e815f00e47d180af00a90f2e1e583d485bf393c72a83c71cad002ea89800b05bd34a60588d289ed70c1417c406d8846111c7b5806caaef12fcabac511091d55ce732848c9f473e8c0c586089f4716f47d155718c6e457e236846b004d18268af931b0c1155be25584b5135134a60a68d289f4700e47d1556d8aa205642a4519381ee15426c3cd872326163a944c1a9251233720ddc03f03750dde1bb868aaad7159c0fb85e0aad30c140fc823ea31b1424067913a9f5b01948c6413d8cf23eb41af81770279559e2b28567294955962e094aeaac7306432a55618c7a1f8aaafc31d2abb0c0c17c42e582ce0b92a50c0372941556e0d590deaab3) (ReplayFast.packedGroup 6 0x2e0432383570fe256645bc85f52566139c2ef8553062942365b383570fe2101cacc8b79211a2e0c5c090bd8ab6191c18ac45302d645bc14a8314a11b0d5c203959916f2129c2298b150a12423428b94030f161d848b7847e9ab72d942298d5a880f101c5ad8357045a2d7c2f38b6123862d6428390bc9fef033ca1f440786ae08b48e1850902d639246c7840716da2e2c22985e729a23c0a203c50924ce179c9e8904c845b17d46a28405080e09947fb822c9b1f14246c751c38a4a20d4a00817902e6239406f42658bea101463d911d040218ac13290309567149441a8ab2a17b392485e4407812202140478406a11b17d47d786850c5a18ac32884f5211a510a86dc5f51f5e1a141858651239a29d26c7cb8516ce45bc6c748c1a2ee2d9a431c5eb02d61f0c86d906d0f3206ac43145d98bea149446085d91f5e18b43289443211a51ba89ad1e914054136284816b16ca3fd6067921a9aaf3fd427b4ceba9ce263a667d497131d0496250830d024a0cfa61ad0db0c224092617c2d922011fc65668acf19d62b346178357159e155431c864d158a1fc45658505186a179c56885f5199d30d60b587c50f3615e40d489668fe3143c3268fed0a4a313c97591a9186a50042528ad102ae2b1c80784530a123a2c1bf87f099d716ac4b345238a1e193429291a919d60c9c6a393131fea148a617cac5159a0d5c0b58ad31aae3e9c56587250a0a44d45258cc915a2179c56785a70c8230ba7d3c5252385355e5698ac52b3e21e4609c525156730d4866435782d6304c55983571f4e41345ab8b5b131229b45ae8d57200d41367d38c1315660d5c82693429f4f3e9c56243579992441416a8323110a46049a585fd0c020d5c1ae93ad0df941368268a71131a2dcc0d480cf0aaa16ac83e935f0bd62dd493b8a04a09b4cf482691d908aa05ac8038b7b019e4df485151d988aa263c4c985550c92476467f504d92aa29dc16c904ca6872dc48b7933d21464df45bc533d8c9a4e5a826ca7329ca29bc4e99435268645f27d3cc13156605ac43c8acd1592259c22a8acf10fe292c88282d523022d8e300945e90ff06a42aa829325da21fa559cc130c9a2acc5ab8ac516b62d740878295131206a42d590dd039240cc5af4ab398263e9c8ac8ab3209a2dbc067943f16c541360b58455209a2c544bc80cf052a2c5c9448b0ea09b4cf482684551ab54cf65bc904d821e41323f3c5550fcd41360b694b8956719345668ab3159605b40678acf12ce06a42d582b124a61c1456887292099476628c898aa00f155414d8649038616ac67f933d200d42a65bd953d14ed1f9e14d86490fce1282826d033067d3e9e609864d0c72144c33d940f06123e8c95992eb235250046ca85f5066a403c37e4fa38b9614ac49a86070bea42a44724d958c9a46a4a9394009ab70a540b58b7b131e2d94888870d19b934f68888ce599ca45f2609cc131a7a2b145ad959b16c134f66ad8d3d1c9212942898f669a7b304c69e8d9516e22ddc50281ab0a12033c7d3870b0ece3b845b14d959826546c69ecacd15a627942f58d009827356c93b91d91b2a2d7c5ab8ac516b62d842f385031a7a18446094d959ab6476493b816b1f46546c5b88b7716ea14242f387c30f9e413269ec16b1b2a34f48935277851243626cac16b0f861f3c93b8a77170e155c6ca54e59ad20a242419107064e49260bb86d29f47356c5648ad329ca3e8c55687249f472b341448fa30bce43645684fa388aa05ac9244d5b9f462b145ad8b611ab6566e5008295035633645ae4d5b9f46356c8eccaad1c9142f60b587c30f9e405693b8b5c9ab72d5c2818b6116b605ac8f38b5f0bce356c5ae45718aea15c48fe4fa39f4642f480a91d916ee4f445b751d99c9214048ec85e72b2f479c9335465840e35fc1328686a3b305ac14a8e0ca09b49dc5b95015970a4f445bc4fa3a17a47648f390150a260c248268e6f094a51947d15461a8c201d280ac16b16e22e145048b830a0217a480a8b66aacf144c96694658aa24e640528dcf22b6518600c8e98a71317ac2f38a0ca3b3144c85e91d9155a479c826c50902d6499c2f3904d16ee1f448125267a4fe2e2a8f3c5f501bd2ab62e58513094a4b34ab685510a5224d45568606a09b115408780cf22061d7c3b48ee30d9a137c8268f14a3b3144c85e8b71170a14048b79521240605a42528550a17b2b4c5648501019e566a830d499140940e63218b66a0470fcc8054fe38a2e449a7d8d40f0459365614d86450f6d355e22c8b548e2716d42d389928a7b16bc4c84317a8e2045448b840505ea33842f182cf00de450a179c1f91aae076a175c3ad1b2a12320b5c6670a7a05ac17982eb1f622c645af83172352145c2928b7d23b21c4a18bc6670a7a3ec458c830b1fc62df418b82f316be0cb48f38a789fc705ac2928fe29fe7143c81f4fe385d605ac28595969f630c5c175864d0c7205ac6b8c5f51f6131fe0b681a90e0d1c4e3378617019e1c4a175c2f30cce0bac5c592110cce0bac1798b5f019e31fa5fec5f522390bae17582f31c920bac17984d3062e17d45fe816b1ae218ac7d8c433206135c62fa911d02d50bae0b582eb0bb3142c29286310c5613cc2ec88c085d705ac18b850b0a4a17d4345944311820bac8ce42f382d611947bb83171ae23ec417981d9a8e204540ec42f382d6)))) (q (q (ReplayFast.packedGroup 6 0x2de40b68acd029218f45b384af20c2101c915851716e229d486d811722d93c560a48671159a14442618b670dce2dc40878459211e03247ad87030e163b8c36584df25aa3c52847c1490986504c316940f1f464b32822c16b208a23065bc8507118141165668295029205ac2618b670dce190c5b88503021e11648228b811cf2078c2a9855b28862e0a846c10f20313f8e0b58689159e3f8c5b9506196f23d745b3491b9236138a08bc651022e1a22310d1b70c41414e0f29360918f3ddc46388c4a09b479c9c450398a4a231280ac109021e304c5bb4ff586fe03249624e858ca20b4c66b47ab8f2a1eac9b04d8f8292141c2818b7919162dc26adc50309fa18f463c8b77207e4182675c16b20723d8a66ec45920a5334e0a486e70a222b345b38a7516e2152422c830d0a06043c28b82e28dcf144423286e6999f141ca2c4c918a0e333a609c46528dd2d7e2838aca818f031c4b580269627020c7424aad86465444a044a5b8a561a224cac689261a1a1a484cad3062a0722479c37f1197488c6ac457f8912121c0648f9906fe15fa45eccdd1e661c341bf957d1eb522ee0b58a7719ba29ba45cd499140d0b3614f82cc8fe32dec2578b68862b06ac507414982920c5418e94fd240e1fc2431c0471995215e2958473280e23923f8c31502920c7418185c30fe205c47c181b710ae4f940af862f20623b5242bc081011a0c74a7e83031f5e462c0b38203002e334c03a84188fe30c0c18e94fd0fe20a341448ecb11ca1a1c345862f0c5614b421c955d1d62046401090b68fe30d6c0bb87df91ca1812239c28d08e5148e5bc8b6720322dc2239cecb11ca4e42219c31d1ab64b7a20bcec702320a949704149862a05245ad8b0d082e129423991330b4a2d744c4843316b206a4283816d24a645945af906d140110ce219847382922d6c20b8e4916c2129445e8513155a4b342a88a011f9a1694a4c441782922c345ad8315082e18e42398b5916ba141c0b685230b4a26240d4916524a628045af83051de22322291c16b295e5364a2c4473882e10ce31c8149161a2d6c18a89890a26265481f8b550a2e14945ae8a0116ae15548be85ab0a061e54aa68ee300d25624907441782922c345ad88b911762d8480a87d50fae1e3c398841716b2141c0b694031df20d0c2a1842702a2092c7d2441782922d6c5b090150f9a22f40b58c1316ae140c3c885e723ce2d7a0a4c4170c9a18e43ef81491626141458a831502d62c5c4bc81a90b56494c58c85f5206210cc1968b1114b6115443f44178fbe052458993d1163505263ef87f102920c5425291330b4a3a1c20b8523094e05ac4c58b6905ae033c2aa8a6f0e9a11cc43f45238a1205ac5bd898f0aaa3a7c06783570bce1d345038b7d08e60c140fc92c3255229ca20bc50916f22e044c8916f02da0b5c20b8a750d8e1cac14991bd038604ec7b7826f00d22824a7b830528ad05263f88639062a1f7c32681490a46143c81f88571ae24e2242bc50f0a1205ac3e186730ec61bdc826913510c60dfc20f88571211148e46485230bce2dac5be8b75019e05b477d90848a4714240b587c30ec6232c067852291972dbca6b9102919319342fa8d4520da40c4959833111e5052646488cb16f22d9c8b7915102da42143b487610e621b343c58343067e423ca0180a10496052428d868e91e723cc29849099922262a479c08527ae1b4a291c16d0a0a05ac3e189091d9e04241a585228fe31f7c18a8d8f0fe214146758b7e8fe31fc45b693d116c91fc672484530fe22dfca68908511e61d8428b959c8fe3190c7fa85eb0bce499c3f8906d8bea40ec0fc86330c563f7475685f10d093fd60b590249df73bec8354f0382da41aa6add3250d0d1f7e18a87df0c9a4e5426785130b962d8eab68420932b1934a079395256646a4a0083310bea403c0b38e928fbf0c546c787df0a1253445b6845311e6145c292852916ee3e8c50781ab132a0dfc240925b0eca2e2c3cd85f524e6443a4cac5130a121b6c74583f300d213744088781094a1b342a88169027523ce0b5925d106b2e249638a7a8fbf14246c787df0bd6179c3f88aad2b2d1fc67f88a028fbf05ac3c887c30f9a3b3c3b188f286af17ac1ab452382d61f7c365813b00d21d9c477906d1e06440c28b837f08a2497420c8a71080a0ff42008c84882f1d8c8428b66880f14647ae43578356463218ac3570a1e101c18a841716b61fc429185eb24662802291c98924d62d72236c555035215e4a2e879e882f0d5c287846d080e0c543f883570a4642349198835082e3fdc5378b6b13162da42d5935e882f441416a8f072302105c5b1483596fa263c5bd8a072af645f2291c8350a4511b65b388cd062a0d5c203864d0fe211b45c1852316f20b6485e929088db101c3f883570bea42745bc916f287d0c561ab850f062a2d6c3f8840706ae05ac1168b5f08da179c5ac850713121f0c7679110862b0d5c28783150fe20d5c203908d08da14246ad899516d6262c5b485ab1b2b06a492949959922114c0b585e7170e265414a80cf251132460b584a71fe911b63268fed0c72149441a8c4f0d124bac08b946f08d650046ca80ef2182055c305900f0cba107c8b98c91075d045e0ae811708da4afa846c22d06ad0c565b3840717020d5c3f8959916f2191c8468b830ab60c52846c407211a) (q (ReplayFast.packedGroup 6 0x3fb43ee89350a1a119431e822d289e4afc27c84c920ee41a420780d1294a3c14a9947dd8a5e46a40ae916c8a473a243ee852311760a6c3f38b1116de26341868c7e8fcf043c41488270fcd22ee4aa8a7114de0a5488884590e1a22ea291c523149521e629887d8905342a458b4827821e05aca9d900708b22c3a3f3c16b12f225544c5899308b21f9a3eecc8b1f464d72310c5f51f464aca291c16b158e2b24567896708b221fa18ac149022e2c545668b81062a2de40b68b670a463a2453a45238c8e0a541868eff0386264218ac149022e13047448cd285c70c741818651110a148c8c041e98bea40c47d7862f0c563f8417d4117822e052472081e9170a045c56987dd16fe306450785eb062a0b8c5c585572af649842bc42e38a0e2b4c664822d14f62ddc0878b6d0a321164310830b05c51f760f48ad3170a234c08b81490c7a14445b88ea716da29ec507829b0bd6405418a87dd171215543108b7708ca149440f8faf0e3652cc5c546219712155414d864b02d6116467f86210a2e3ebc5c547dd8c7a1444753830b1211148ea068d528773069c95d41e9822e07a418188c083d3148c0f48c19209907a62918117029205ac45e81e9104e332468088c70a0e1f743e287c31e9a1bcc767887910520ee47bb8cea87730ee45ba4829905233ac502487990f233ac56448c79596281c5bd8b7d0aaa169c0d5957b0af1209e0f488bd0a46045c0a4816b118e282c53b850716be41bc4134b8787e645a2413ca050a1a209a5afc16b14e2274c232850d26c529de53b8a72941705ac5648a4b16be1194286938c918f052465f8ac91a5e2dca413c16b140a11949c641e98a46045c0b588c71906332444291810a2e17b4680810f0a061f743e291271dc63d343cd861b0c3e1384173805f03d243d45c381ab270d07a630d8827141a282c0f485a72242117c01985789a030c8c4428d691f06170c7e64c83918e148c0b58c190a06320c955816b20de282a53bc29b14ed320e0b5955b13a529de503955316f5231e6808522917b148c08b88c7117a29dc442903916e129de0a48c8314ee356c14d81ab055633643818f4d170e2dcca5984652afd356e14d81ab19b22dcc232852528de3ebc084830b039129dea3e8a7103561b9c2528a770b4e558a641c63d0a223a9c50289e58a4a42fa45ec117117a172c5b848bd8a46231c0a4863d022e1444753947d117a2794641810f1ab611645b581ab27a5356e087829b02d61884aa98b869907045c1a881490a22045c85f84c32ada14a42e18c8293cb51f40b58a6f052a06ac22c8a770aaa4dfa45ed47d02d6280c4e98459141615542d388bd25da12944f246218aae079431049e58f961952467c1e523dd231e0a4863d022e1444753852313ca06ac4638ac90a4a22144674ad185263362463c14910f218f408b85111d4e148c26a8ad1118e2dc63288885281e14ac76591ea95a327940d58cc9119f292c1498cd9159d231e0b58ac713ca2b245688a4b08b206ac8714523959a231c4678c19141217a45c1822d16e2043c2914c1982922c6408b48cf822e052431e85111d4e233a463cacd119a045c0a4816b118e2de428387dd1dc630645b8846519d614349c68a7499d7194444282d31fda14bc765945e983350d45b34b19860e5582463c117029220d6288817b28e9045e08b8b85118e20d446085eb060a283a41ac8c7022e2e140a4816b106a2dfc28386730f8a1c343cd9229141e0c5494e8a7b0ca20cb46f090310bda2e2c6c490f1215e0fcc0f1837f20164aa241ac8d302d6144463c84c316322db45bb88b90192116432888349633144426194130c5a22e2463c117170a05ac56988c716fe0a5458c85e7171608b45bb8b6d08b250d45c4877b0aaa47b258ccad302d62dfc28386730e1a44444cb48c78292045c5c284c30dce552c60c904c917355b44634117822e22e44608305209a045c45c88c1060a233e50485e923ce2e0a460d561029122e608b88cf1182052458c906102d6169c32088b91923141c7b14b198c7a05ac81f84fd0f221f349318fe29183233c0b588c0919f045c0a48b1918f23244467850316e5233e28884c32ada18f481f816b1416233c9b1862d118d32460b585a70c82356c7b14b19829231e45b8850319d614f629e8b80918f4e542104117822e2c5446385e723ce2c62463d49712f122f632182950aaa169c45e41178292045c46385eb19223d749c489e5140e099414a8a05140612bc22c8a0b0ae2455a7aec5e70ce24114846822d16d62df491e8ce302da1f5c9158f5d0e6229e428b90d11df142362f390b716ea2dac8468b7ca16f558485b8b7b16e642345b450b7a4c61f343eb87190e6248fc315903106163be4a17810f16dd427628b9582a08b2b2c568816d045a2b245638407895e101a648c117118e052482684c30dce30662e59044918f045c0a488c719223064680508f861219ea60ccd2f16f6282c5b481ab1832338a697c5550c8234ba648c8c7029218f41848e6e918f045c4638c9102d61e443e6926320c3525c4c94fe396f645dc5b448c78292045c26186e71fc6231c822d1e7219a3e8e2948fa29fc705ac3c887cd0ce61c349318d011fc603247ad4fe38292130c373851102d6504c228862d281e3f8c185837102d23e8c2a541178292411408b8f158612558208bc6711e2a) (ReplayFast.packedGroup 6 0x35da028c5a5096e01445aed33114f3336c1d08fd10c163d144b9c5611995257e87a8a8290af4a3c90e428fa8d639c2028c28f00a111f63418856851f02242d28513051e182c998828d1d96149c62740518b4a182c1378f7b01c21c4c28387c90ca601444c182db1dbe11f41a18f7918aa1ca432291570f2111f60b6898280a3257c2d284b72662182c38985070f9203840448ed5051a3b2c0af811302ce2c04028865900ea1f3420c876106fe11f48498e7088fb19643e68761204a11f498e495f92e61c4c28387c901c22d74322864122ae29e44af4b5d8cd6196481287cd0e0a21bc7384b018c822d724b9cb0112e2169c4b94b018b6a16bc5804d2f8a2a3eea4c1cd2f0b4e16d44c14d5b954212d454247c99ab6194c3e48713a6f21c4a8b7c5090a0e2a02293c1750a4d455e8ab89dd0bce27828abc5e90bd62aa2802c043004d313eaa88175200a313ca004e719ce2285c2f48baca2a3141c2848ba2a11b1424283899ca0970e7c90990792119234646889bc94f30384a43904a919f0a6c467428f8c0617f43058edf051e5004a028a7493a729e42f489d297eb19ac3338b0696bb190c3228a90896f12dc7f1853c896f4c7c25b8bf528d512de25b8b5ca283142406790fea27311540c844b78b5a44e425284b70972282c5d25139a8d64c7a89ac1a513152d7698f88bb25024f645ae50e783ca043c56a4f2da1ce4c6220bc15f082d110e25c8e670fae1cc43ea878f0c8a3be40b68507061e0c447bc8543088a110c7964c358c7639ba23ecc350c2e11f2890c5e927dd443e25884b7172134ee0f28d3aa1eb140454c50f182ee4e3a871c08d25e1436e1d38590a17f42a4328851114b6130c21050bd99663f2c34250b78736162283dd0d320f54056038841a93030eec294854892cb2594087897e81c3260480a83a1216e038280ac981202a038285bc5a51d06182a80acd8f0b4a16242b09331216d03864c085a50b1640540708089130216942b186090c66194416883350c16180c05588e489d73f441d0856109d542de2d2860b1e8a332a854c3330bfa378284ec3a70b11423675783f0872f00940118019072d41ee0e6825d04752dc6ab78b70a0df157c7e850619cca5294a0945278a4e1532826c20304b646b21cbc0890b4a0e5c230858886430b4c19080e381c60b1a00ec01d165a12ac59044eb883213ac6654b7b9966180a5aecb7b25022d72803c633200d41161d3907b292940e696c8418a02b02242d288b18b220e6c4585007a682162a7f8c5a528313f8e04485a51f3b4fec1d391410b123e662b194a49ebb0214047817e94b7194419a8a5a9a83180c6a095509e0b16cc8dc4d418bda3502742c5ed1bc1363e2d294ae999b44e43ea87d70f1e1cc466649c982da2722669c4b517253336a01932b1df1320e5a184af16612fd62528a0a9303260429e8089065a194492e8de120621f7402988e49303260429e84cd141527269cd8f78930349cc2fa85fb13921c4c4c085af17ea320c2d78b490ca202242d2860b04de333433885e9147a24d419a816d0d1242745e44ccd836a2c024c0c9c50c82320c4c085a50c1609bc0b68ccd095e3de24e4d2731906169c2da85f51392179c2d2860b04de169c2da937912e606d44c147c9896a334c3e44d5b8b4e16d49bc84b5134134be5a485af1301340686990c30475334e2d7899e991705ec7cd48cd8cd62332389c7131379320e6698321191649cc29e8d0119051486290800899a749cc2d28c8b0a7a182c0448cd31d96340621d921299a70b4c29e84c701c6148438a4ccd935616bc5e44c8b864614f493980890b4a322c305828d11c9322e1698483011a02040b880e306b20b1c33c81cd002e008403a80d52366107a389c5af17d114f69208713248214f2100c2010bc5320e04485a51d96182a5bed23d16f931fe232850d22d5313ea3095509833141c62d4b858c7a119431b4b83873e0fc25c0c0890b4a2de649a860a96eb51ac5c742c99f3a0b225b8c999095e26725afc33301250ca6194832b01252d6e28a8b170912121c1cc94a4962f14542338e65294a0ea424741bb847606ec11f4acd882a333420d4a7780523cd253ac60b014e4e62539d48b0911282e04485a51415292e76f855094174b347e69148941322142209180880f13fc2034a078a064dc21ddc4cd2ada0eea4c8c50b189d1b6618d86d8928714247f8490986463a12468c4af135523363338b0291930c8404948c788a6033ca5a847e91834f445d548bd8a0211549b98f5a917714242838b5890a354745ad482982d24522413c5e728351ffe0f18fb2862b033c89b4149863a40c496f84331d22057c7c18ed4822f052408b8f1f06291f9e81883270bea18f428a95a529021b4a18ac11702923a2418a47dd853a058c0af8c2905a115fe90282d0862b045c0a487dd0c7a0c54286903f19161194264913320d216940648f990afe2c544c88a7523562de23eec1170292132489985a5062a1f743ff88c9104e4e243f3850702d619cc3868e9f12aa4a744a148278fba0c543ff8117119205ac58a8a091322363c5bc8b8304ea05b42f492348fff045c0a484c92266169418a864d0a2222e46a288cd10a223449af87fe8fcf263c539935f16f91f7618a92290291148e28c88ee862b0c540a481170612302218ac149022e0c542918f770c9a))) (q (ReplayFast.packedGroup 6 0x1c1424c84c31c6e0e2c28884c3091e0fb401944998342191400e80510cae1f543c787cd0aba12646568c5b035e500c51185170a320b94516455d8cce19142f38d2d18323da224cc6450cae1f2c38787cd0e0a32b424c8d3b061a4aec4a6449993da4a0c4b841a18c8a007402886570fae1cc43e687050342129424c838b0a22123c019855107da05a490f860a893301440d084a506822c520d0c1a104f3130c7d192cc834300742b7863d0c8a014432b87cb0e1e1f34382834b019255040d089ab25761454186903f15cd068631e864500a2195c3e5870f0f9a1c1408b8515034226f495d830d207e2be20d0c6450cae1f34382834b195a00bc3e5870f052651cc10487d70e621f543c786c50cce52f41ec873b1df2500c80f827304f207540d083110a360aec3c284990aba1a722b7c0510c8a195c3e687050cce179c2b789fe96830c34250812129952c5600887f9962a1fe45e04b158962045a39dd01f08851b566a494cd162e525234cc7a70b41172679a93e327ae317a019c511098650b42a8401d80a2007401986450cae1f3438285c928661f4c3d387cd0e0a191458e929b033e49cc36a45c98c8a195c3e684c30e0a1cec94d40338b92014401944759f464332019c6450cae1f34382847500664e8c34c4475a8662c8a019c3c50c8a195c3e691290c8a2d1432b87cd0f2e448c01987ad20ce155c2f387cb0e1e199c14981a31ed251cc3df91ab08ea02cc22d8ebe91e70c1498b45c98b9200723fec5110986464a2e4c0510ffa191432b87cd0ef2144426186672a7203244269171091e11441bf8b45165e2c5459c91b7096242ac6ac85c92b164b323fec64500a2195c3e687050716550236acb0d164a4a3c4bd41af8cce499a00ec01d00a2396c3fe86d529c215ac32286550f961f4c3d387cd0e0a199c1a5929b0f2200bc2f4943301962c3458e88a3164a156c1d881af25d91b563fe80510c8a396c32a92890f9906be2d0845b038639340c486d5035d1ff602886451cb619543e68b4100a2396c28a88f3165e2c5432286550cce2d2491e83b106fe0f6a00ec64500a24d0c2de87fd003a19543e68cdb033e54523fec5bd098e093c67e942901a603e406891751c6e11847028c8303861ff29a1c64500a24d0400e86550f9a2d06a708b4124b3199c92c5341898e0d068d88715242618b42338e9906812d065a093d116454c7e2f38f62a62f0a8c0fa82ff072603b253aca751d2d33c61cf8cf12ac14c361bf8ea092af539c4ab5261a0d241dc064837f23ad1cee0cf954488c7140c5db40118c8a195c3e68705069632b401787cb0e1e0a4ca3987ad0cce179c2ab9067168a068c6238f690f7e52f428183670d2a0044231873b09620e32910ce650c6a49840fa81c124423daa978c1b10b1d4b5694189a293df4a6c02892d525764a0c4f752d592a24fac4ba52c7975a4b0c4d152c587364f12961c1a92535256e4ae949912791e1e3338dbd1dbe1e1c375895a8f0f155c2f381a90f0d4aee322929b0d3e075498c52ab9d32059a947c55b251d4a8e94d9291833e53ba947c1c307621682944c70525034a6c92d834aa4e716f466d4e6798b61bae2838dbc8d33191432a87cd0f2e448c2f387cb0cce0a4c0d490ab08ea25ea26cc5e71cce1f2c3338645052611d481244d78066419c2ab86670c8a0a4c1a581a31ab251cc1b380b30d321a54375846309ae13649c590110942094c7b8523da47a2d22678ccf12016306c8c2523d8ab648f2933c5e9272515be7b484fd0add0ed62ad85ef076a1672930ce6503ea422292dc19f019253ba91ec7cd0e0a1f2c91192eca46b0ec424f48cb876238b22b7d11506fe15bc46547dd85a6517a293c50b0a4d0cae19587dc955b0c745564fa38a4a3e8a29ec53d24c1439632090e4893f12bc24f404b884e012a1bcc43906f133f62de8cfc91ef0574ac842f3860a0bca2dfc5bf11ed42de287944e8117021404542c38ac242da073c2f101cd030616180c0a24f119c9bd50eb8cd6449a60fc66721d5173621185cc981b17ac60f45b58b6a30327c7c24d1f1d466e030919a98b3199c9b6485f8a1e217a04ec09d18b103760a280dc80970514025522b9c3a537a86fc66b21bd48762f593648117022ca63521ba61e4c5a2acc3830ab215da4f7c30d13dd47be149935291e7196c3e687050f2e199c2ab88f3112547b68b68a9a88eb155c5a284750d3947662838ba6971b140c5c651cd8a12140c53f51c38a0e2faa8dcc503153146de2818b38a3672a0c2828a9ea35b141c4ed51ab988e2c72856c331065e42b2373c6e7038945de3e18f630f32183c32186450aee2a3a8b9c50715f143d638692828e2743d43898a80a1eb12d42578a7ca097042409b4ff18192419277bcef714693eee284850717493b7e2838a9e9aef4a8c54144b785264502028c051096e1694695c4c7209533f61d1859099d305c47c14395898e1224263839529492e063228641154d0d3e25a834e8e2712ac546405180a21c4c040808517011c4e38985a52661272608989c909ee315631a93e49393044c27c4713896e169453c80510f9212dc7f887130a5605cc7fd4983805239ba460c935044e0e4a3efc16709ed1f2604485a5126a1f7a389c5a50f921c4c4c188c10c822722460c7130f9223042da946b1341014625b8d2f00a1313e6958ce919fa) (q (ReplayFast.packedGroup 6 0x34c23044999eb2293a1b3c2530ce20044028865306ce12648d984d7a92e555224cc4a50a0e3b7c2819261152d0d9e338878684a7094c008805106ce2a044a18a8c876b27544a189d686cf0d9c9e88a7c86cf0d9c389865b0fae1cc43ea878f12860ed2240c50f1b190ed6321871310a621540b68ef928060f642a1830b0496054428b8427150a028434590290d1d0d9e9e88a5c84a700442408253094a39642de904484a700442408d49074e145433380511b7a17a41b3825313b50d9e02880110cb61f543c787cb0ed61f4c3d387cd0e0a199c2408dbd0bd20e9c28a849913ae274440e92230c860d9c4ef83d913a605b4a5e94030ab60ed449783b1049a150c28e84a3088a1a5a24cc0511a920e9c28a8253a99a094c06480d101a61184a12905684a7094c3a544818022199c028848109322a7c2f392fb1ec5126625784b90932179c54744998cce045caa080c922591206008866700a236f42f38a65153e2a3c329864302da0f64203826f153211de8d891ea8887196c3e686c507ae00ac09d439186fe45da094d2f5150502cea43895a802304a40598010862b033c4d1402f8a124762008c011005e04a432280510cae0a4c89b80c90f9a1c1494d819f062a4a0c1c88429a866268a1c8c29300a2191489b80c90252195c3e6870525450c5651c93d129de286a094c64500a2195c3e68705005e00441498cad226e0324094831528662eb4261884d2acd0c5614980510c8a44dc06486570f9a1c14a4c94331436130c288884d2826123c518935508a20dfc28187bf0ada45da094c011005e04a418a829300a2191489b80c9195a195c3e68705072228fc8e18beb02da50cc1ec8bad042e3da45e5935118ee560a1c8c64500a2195c3e5870f052651cc3e6870529324b0c4218a3927a2286caa0844314190c5632280510cae1f3438287190f961c3c3eb873113dd04a60088129169507b632b87cd0f9e1e5c6614129802200bc4fe8051293100be10480110c8a014414981290ad618ec1c88315226e10a4289802f207e46fa017c6450cae1f5c39887cb0e1e1f3438c8705195a0a4c89b802f061a398419e92bb03d910a6322801100a20c5432b87d70e621f343628cad033e0a4c89b81290722033c5d38ef907b20c2c186826f15be0c14121806900e6406c0848edb262218cc9904315802204a41c882930c8a014418a43918526191402886d5094a44dc92d911482530044149864500a211dc32b91370f9a1c1409480cf258d04a632280510cae1f2c38787cd0e321e5c149913701921f3c656819f2a821204261884d28263414228837f075210a43df8499022e04a41c8856d17962c0c25890ce8253140c09484a115e9126631a830527ce4882240c2930c8a014432b87cb0e1e51cc3e687190e0a1b1489b82092452045c91690cf16062bf4961873a88ef11dc5a54315862a2c9a23bc64500a2195c3e6870525862612214c6690dce2434910439180a20e448bb43dd9b36090a1c8ccc326a10a3e30d848084f753bc1d394cd04a706ccab94249833e32b20e8d06727164044129932c81cf18bc6bf80e70d0d00ce2818bd4803b144c36a83a725a1004601980110c8a007402886570fae1cc40e884a52292172c0b48173051d0746656819f094a551432992731c91062625c84b1178500ce00880330167172c0288cad033e49cc86685251b364e62019c0330022191400e80510cae1f2c38787cd0e0a1b14333865304f60d9c2698293195a0d2ca39819f005e0b6c0e880b31e5238a412486670c8a40942f4818886cf16f47e892730ac63cfc275427b8066004400e80510cce082432286570f961c3c3e687050d8a194c1498cad069651cc0cf802f24e6134c16d80b31e5238a40e88189049322ec7dd83b10a0e2dd20e8c6451e5a3804185917b03a22c4c70c4189a8d6191432b87cb0e1e0a4ca398cad0faa1e3c3e686c50e46500c1ec816d0862075412485430e7609ea059c34b0c7615ac2c783dd1c4a18c42a9862b1ab21c0405983671c020e440c487230e6a407c34643dd8b1e38942a984771ab10e2e6cd8ff904850c46a018f3123450c3e8b686a72095035e22c92ec8067014400886450cae1f34382834b01924a446564011803a014401980d7094a191432b87cd0e0a004442b94330c8a195c3eb87310a26238c2a8956d02d20a3e0bc88e525c50496887885081af00cc00e80d7024a0a3c098c5cb08e9049602881250c8a199c812850902610ae629290cc8263367c28190cd0a4a2e6a092c6450cae1f34382834b195a00bc3e5870f052651cc3eb87310f5a1c6433385e70aae27fc83391ef034613648128d59297a140c09784d708b604946c88693061e1ba43a88f7126c24ddc80840d78066191400e80510cae1f5c39887d50f1e035ca35865317462e4477c9403061a145c28c8ccd26ea04c49a48b9a81af32b432286570f9a1c141a5802f0f961c3c14994730fae1cc43e987490f5a1c64333855713fe419c6a791ef0346136492c8d590a0e52f4281812f09ae116c50a81251b223de406b868d0d2653b4187826f0e6a1ba43a88305104e0e347b8842907ba445c80841a1860a4f9c98b94a481af0c4406b82b88067191402886570f9a1c140d084990aba0e2caa080328abb191402886570f9a1c140088ef72506234224cc65305b6191402886570f9a) (ReplayFast.packedGroup 6 0x35e2aa80d69f7b2bbc8328ad89b6b44b43068619226d1d262d590ee8d4f159c7de440988ca10221dac51307691a861d386a681cf066407345bf8cde1a82072c2a101c90de631883788acb15943a4446788ce564a262c5bf0989347668e8db4818f449c06350cd8b96433248dc503123542be01e9594a15719a4aa147c7813e1f1a2e6c3650b990866338821885c70b8c94247e79a8a1f9a463c509118d1ee606787b8a13f029c8cd508382ee0d72094c1291b7935ee0fc8d7b231541ce18e81f11f06529c80790458bf640da820d0e9253d40a65a287cd0f960dfca10502785a60c6c241501ba06e209e2f688269fe30b4c36c468f8c7a1a3a7d0d0f50f3d2b460d48ad09b5753c46d544f780c6019c27b4f999d563eb2036c09b00d93de62bf8e3f2289118631d86371f3212221d6c6510c760a74a84832d24ba378419584410a6211947d08b8525a611842b083ad1e7d2df69168b7c9e7f52948324dd38ca20c141968dd325513cc6335866715bd3cb622994229e271164a114f039c7e0b4277cc5f51bc1361e6a9928521a63be205dc0bb1b0d3be690282c69def16f47244cd78646194466b4889819e22248cc86549ddb033c8964ebf819e4f448968667154539de06793732865396e181831d03d1394e9418f132a551f6e2ad87da8c3705d430d4e4d8c0e1544ab6817d0bf1323e91d943298970c140fc8c8e83ef101488e81c703ee009c8af9009122e030c6254e4b9b363fe411e4e478cf2090a722c17302f217e2721c1a51959292e9f08a4a8aff15fc76d4e3fa1a64cd2717c5a5208e0142714c50b09e9147e0a7851e81cb1944072446188c255c2712d3cd1465386649a90d892cb25944bf4d7f846a01c4369494b866a2d7a072c33501ca0b424a3c0ff0aa125064a5894712823c0c4a447ab8f56448a6bbc39302312b8657f8ae1094e2bb214dc29b296134c60f28d31105a307a5a5cb4b17f1238e50b8a131432409c4714d599ab236f26add0c728c935664768f629a9f0fcc7e24d3b834e493a248c0c907210aee24882ba881b10345d74d3382da1c5a524ca5f286a29224b2c965203225f2696cd2d152a191c5574d2d8c92192c5e84cf399ae0c9c7f690f12af10e46776839099b748345d34ccd97a62fcc2538bb499872fb40b68b4c990b140c284899a9907129c5444197839e397c0cb944298ef2dc44e189b1094e2692467c5e9119d3066834916d094a54ba5bac3b11c15148e0b685229077429441d4b5d8b7a2d725a5cbfb0b56273258ac5a51fbe0142019c50700652aa62838bf2953714245da4a938a0e28ea546c52f02224ea2534c50717d9293e5df908517b52836137926493ff005c03a43cb87620f2a4fecb9717660ec45b0495b8bea256c81849ef979a2ebc8428bec930313344c043cf879e2fe24f6c6690cd62ae24e9cbd11766129c5f849b399e634cc003426b8afa42bc2aa8bfa83a7074c84f826a932319ac3338b0a837f39dc0df868692bf046c0ae815f0d11256e7ea868492af0dbc8a5494d80ce01fc8ad49438c8619045e4492f8aaa167a48fc5090a06284a26ec4dd241e11545c848ed8c8219146ad48e38aaa39fa46ccf5310d603b2468c2ff10a203b2436c39f28c521ae046820310a1214e022803d1d15214617c815d05fd20de85c860287a3133433c94b6879f2c140f28a40879715542ce90830af104a67b4812885bf0b7c1e888371c960f3472242df85be0f2c72383cf1c8520de1e983c91ca51e1e2848503174113ee27d92d919091026011850d081251da3c2c6690cd62bda3a5c8d911da247c25388fe8e93100c2f2473b80460eba373c5630b1d1b8672f946d28751a9e7d48d491cc91a5e28a841c8d1f144475345938b2616542cb8e2e8b2737ec2c98e068d1b17842f180671f71186e0be88e48adf48445e98bb509522e2a2aecb01208113ae113930088eb41cc89144439f8e42e495944219c5e381c2cb8e3e880f1b840f043d7a216195a1c8c39129dd0ed67d1854c872335241d3851527d2107c01f9573299a01d4042840b1d810d9e2898a5b0ca2172c854842085731e5c3d6889326724e2a129c5090a062e6a0a8c503136504c614e90b7053d02ce32086431661007632188368023004400e85d30166004400e8a69154605b402893d1150e0e9c26c8a93033e12bc20383d71fe22a6a059c011003a2aa4008801d154629a40289499016612bc54940b3a7a22a1c0b6850710d621b4028865b1b221f343ea87d70d8a1e3c398854328060d0c21380a10a2e054412586af0d52110c06686a71526406c203810923d90076129801d002202cc55991cc816701440088667003a11d42f483b50262094a00ec25309860074275801106ce094c059895f10ce0ae2059c4eb06ce01440088a8f0c86195c3e6870504a646e442680c9056202cc275839104a513ae2758367002214244ab44eb86ce094c26184eb1322140c3e844eb80a2094c2618b4506fe420483b8467259a3a6436d426b84d61a1a1b3c05100220d9c33384750bce2a0c6bb927e88eb3d8c32186131c1a29f21b3c01100a2094c261866706ce179c8ab83918022219c23a4367a25a03241c88d0484a70d9c129801109d645bc25283a70a0e41dc2818a9689d70d9c129801122de014400883a709b2067c28383d70a0603248328a9689b33524a77905701a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x336e0e6933300110e6e1cd83ab053d335e66b8679191532460848c11860a4ab2601c1a913952e1e2fc8602962f12941884aefa94607943ca87ab1e9a17b48bf8fbe9547033c5da4a63819e2eca525d1fb20d5292628389c29473033c4d24a2b819e28721a9c5110c7a0d4a4e8c9d11ae90d4e25f8d7506a63932510c51721d527ee1838cd693db141c2848a1493cf06a40d589508a43193c31c8521058d276e50485311109275e04283ff22b50f2e0d583ca8ecb0e1c3b243cb8b520f2a4e8cfcd2309273e0d5910a91ab140444bc4530952225a36cc29d0636235436c47f1a01e08fa3b2c3b10c8e3adc76b87650a2e1e9c3f886848f73043c3dc942e8ba319442e84965853a0cb481e4941895a53a2476c515082920fe0908f7290770ffc10047f18bda42ea3a8cd9b18060152374cd9b083d06260c487f08d270fcc1bf9512803f004c00f83af27fd189628a85650732100c117841c81c70cd407145d1865a460a1a7c34f19b5135e232847d8a5a5042239d49716e1115e8b185e103fe009a217c02523e90e562fc8f86862f0c1c31240d78a2a131c58b839480f7035c2d2807b295e004218ac1ab22890bce18281f9182201cc038856500c24c2c90d8851215a17e41ff85e281af01ec00882f31a8a035c18281f91af63f7419883ff1c31035e03d801105e60c5418b807b002208b458085f501ae56141ec431780f600441168315160217d406b86570f9a1de438283172586259218bca4914c1035e580807b00224ec418b8657226e1f343e58719085e2d045778ae515f619a406b442f94a22a8497f855528450c5e4f694e31576298c59b8b43165a043c2aa84590f7a33fc3bf851709c60fcc6074315876a3e8c7d790b321b10266608809900e64c2a088c55528d101062e58513080a189475e841b008201c411b82310c0e341c67081110bf10bce03d801105e608b418b949908ae10bc18a865688af17d4909886d0c0e0ffc0538f35107510be2b58117085e12e4936442f80f6004411684570cd210ba22bc7d70e621f543c78a2b1d9a27da217c7d70e621f543c787cb00f6004411684731d9a27444fb89fb13ea0a4c2aa90aa862f0bcc476807b05e60044116949922b21f343ea87050f1e4e0c4a092c3225908b66a285f5045a4474318862b062e40c2179c07b002217d43038d450ad60d3426693d70a260bca1a6c5f5050a180a179d149149643043158686850b194c2e1407b80f607b66c7805080f701ec31e85151d4e01ec72082f300f6145414285e70cce52641a68645235a07b21a6c28505e6526403d85e70cce0d3464889ea874b2e1c80842f380f6145431e8ea705e50e161bf9230869b155c2f390290cad0c563218645074a275a179c07b1c8201ec28a82850aae199c17986450526195c5a287cd06fe4d62179c07b050a145403594990b8a33c44eb86430b8a194c2b582f32ace129432a87cd0572068e2f680de80f70a1418a847d069a01ec2ab85e70cce068c322883f211a3da20d1c5e70cce194c26b407b84120b742ab85e70cce273c32282930cae39cc5a287cd0f9606b40d183850f5a1efc387906708aa115ca39869303a21ba43a883f700f610bc7b885d0939f179c333916f1dd920a67d99073279d0d3623e82850bce199c1a6447d862a11ee181831d261e39bc31192df08fa1a1a214c5ed05710c5614285e70cce0c5423d864519224d7c214899c88f70c5414285e70cce194c8b7847b09af2a0426b86ea88f7179c2e28ebe862b278418a44298c8a179c3338f69225e11ec5a24315850a179c3338315069b52641a68645052632447068a14869b276c9e889d4862b144c035828505e60c54149935f26a6247c4a2834d11110c5618a935303560a54891951f25b50c568e689d9139e44b44ea9521094a20a2142c28516320a1493b831511da10a43e648ed8cb623b432b4429850a49dc18a870515464b0c2144315862a174a4f0c51321ee0ed430d9036862b1914656912f03520c52471d437022d1c4ea738c848c4b143c2028ef10c4e18942799009223a057c80a85f8850b0a14389949913c24abc65647138ca615ac3f385f50c5a489c06f4473946e276c51080d714550e960d585eb074905f618185130cf6188c314831d1d62557c97e92df0d0e40042ee817d1d2610548ae835a850b0a143898e5b08e51c4e47185d30e26286c284929711111c4e32285131cf61f3438948e38b9605d2389c655069b12947b34285850a0d34239d49914364f4451c434d8ad60d34322822d22b252649c188890caa279c47187cc869b45bc11691290cd21c4c444912d23f22a12142c5131ece129414285d30c8a19543e687051cf650cc50d428580d605d614290d902ea0d342394285a802144c2fa90d91da214a4ad2828485e70bcc30d9404a0370c1c144901a95470c1c55193d12ac22a1a8a5c7331f25149e2f3939285e7149c2e585132b4a181c8ad83fd1d95076e20281db05e618c418b41518a0e05428a2c5030a0e28aa896c88913a944a653f93d1152d443e0118118a21755ec89146a78a2e4342151c2a30d4d43d62578ecca1e30a7404c4ff587e607425afca5b0ca217e43428de10a522d7a0f6cdbd03da3fd46da4fb18ca2296c2fa8d451f61026681e92e7013143be06782b10aea4932307c1a7044518361968ef883db07b4307860d1af1) (ReplayFast.packedGroup 6 0x1d9c1474317874a2c2440f8be5062e2fec5e8850316cd0c5e40f8be502562abc52283a51612043c14d83170e35207e4f28a4517a204ac5578293176650dc67f853784c6231a1d2c30318690c5e76792831395071e52281e5052611942ab93a1103e1c6c3d783a5053504ae1638b09038e0c1c0958be52ac22ecc53184552a42428c50384a50a6e145c9668bf08257071c0958937062d071e1638b09052a29e45fb812b148a4e842f58f590e063d340e381e31cea2b541708109021e0c2c5f294710c5a18d490b41c782560b1c5848b6917ca30ac68381c7080a04247ff86330c56178c0e4830b29b92da61638b090a06437a53cc12b058e2c2431d8a79060e0c6c5e88b6796ce0dfc1d083a7176633fc1624b67996206540cf8be51eb2043c22c870315aa3b8c0f18d4f09c529e6163812b148a272c5848937034a4ee43818f4d14f2078c8698ad51f7e04240878be5032a51c41cd862d0616485a53cc9cb148a4ee43818ee30abe3f140e383f317ca140c08790c509c504ae191812a8637141c2818bf112462f92095cbfb02564854522412b858e2c242f481e50256098e0d289ca8257437c56a8f5902563eda073c2632152039c504888528ca06fc1688163031a3e0c80793ce858f0b4c7f88d5321a60c6c07582c6812f16f41d08a7919c240e2016c02d012d2d9683991328bef033c5ab45f3819e2a2221ac5530b1105560918d1e82274a146a981fd022617740aa8607051a47047f8431984b210d42f9831882ab0ffc089c3031aa607fc14e8ebf0636044c169815482270c0c6a9829d03fa33ec942831b0bbe17dc58781131d960d6c8079142961f0c6c1698d86808f011c20c4ac7836e31cc537d0c91407271c0d28a409317008c0128f52917f412481a48538992262237cc67326063d8a36cc64f05aa1b6478346d78abe312c65844bf8526070c36b928288c3070c1bcd28304ea52a20b5c7610e0a311c28490ee8207040c587816b14de46042f683230ca22da46648b6b0ab6262c1bc84831e96280c1248ac686f3040c587816b05a629ba124c5e91acd05ae4c5824916da05ac5018e5316d109261bc8b6702062c3c0eec5bb185d05ae0818b0f24ee040c58781dd16da262c0b58ac716d201441248f8302f62d949e884bf16a90926324830b208107760818b0f06f22d9c14485bb0c1505ae1bc8b6702d616942dd898b16da07747218a0283bb0de45b3816b0b762db42d28103161e0924414416b82062c3ca0c837916ce040c587831d16d222fc501898b03864a0c38486e30c1609bc14681dd0b5e2db494a91a9295e23940af8ed482070de45b388bf08c205ac501810316aa12fc5b685bb1f3912fe1bc8b6713162da4a9587cd0e0a55841c88305019212fa081c16b1406118419c837916ce22fc067850902062d9437c865114b6503c49a860b0b762db4901880f894a0d9a37cc37916ce00445b6864d0b76203a081c16b14060de45b3898b019e2da40b693d116da193494a85bb0bfa198489993f5039a4b3c07e81031a7e070c537416b88c22dac0b58ac713160eb613a821e82d71be42308b6b0bd205ac1d68b55226a46321d6c46106f22d9c45f90bf07591be62308b6b0bd20de45b3833902d629bc008829316da19342dd8e0d16aa30145b2816d199d12fe7ad8ac688c317d41bc8b672876078c5b4929516da11845638295131654ac87287cd14de1c64a4e8de088c30de45b3929516da50ec5b4954f03fe280c2308a6f1ca6262a1bcc56b022d087e0d2821f1f6a4ee20cec4bf0a2218f41cf8715229233c413f867b1d1618d42a4956d10a6402c18480a51cda08c473283790df206728c9c0a91d01036605880d8a3074c2c180517f86124b9418050b5a16a18128bbc5bd22b6163c7fc8606a2b73a0c303512d8cba182a4fcd22524fa06944fc4cd5a8da335250bd275142d44a65f28a9d038626ea885c4af248918960d885150c4a529413d4e158cf243dc4b18aaf14f616c454a83b1060e0b6c71685c30cf238542c386e89c2b53d453d8a95060e0b6c33c8963155e16c41d88e1521ef3a6c79484149c2b37647168e151f1237ea70ac1d51c2a3fe43744393860a18ec0ed855f2a9e07e48e5856524364c2c7b683931cd64e9a875c1a712c510a6289860b0c0e169421450ad80a2195a84bc08301020cda839c5bb022d40a6051841888930f1c22444318d721cf424e843129fe451a80ad3331d3940462688d9aa013055c0ac91a886eb0dd485e4cd59dd23354959473b802a1cea800c08301020cdc9b54f5390d604647a94fdd84be3ba27c3c26928da3ba2769cfc721721a12150c2a11da53dc67a482b09b0b507c2444d3987e611d2684c3a709b214546bf841e99ef34246c28d0919ee34e2776d3c726363ba276bc9b319f20f2467a4ec5a01e090a75fd0d3278e0be2758d3f5004e06cc45845638ac64bc2749c63123923992726c50f246538669a3868499ff2e242548bb283ef18ec2af91cb03ed338603a8015007e22c2539c5bd0c7649cc7e882c3201a18c431590968a4719a429144ed8c7619442fa90311d761a144908335065a520c21c84ed0a61118632890311d760cb476244098c8619045e143bf8abe44721cec46520ee29cc1ce829f08c10bae1df8f290b110ba6232850d0abe2e1420482eb053d0b3601c80f3059906f60de946705d1)) (q (ReplayFast.packedGroup 6 0x7567dd831b13da0ddc323830529da45641bf83a522a253d40ca908d117600bc1d8855b03aa3d64384870d0f4e1f5c2ce952b0bda4a540c941d59f760dfc8ac83a522a20654017855b06ee53d445d83b1211a0c4c32381d525ae16840c987a70fa654aa1d2cfbb063627b418294ed0ce211b484643778a120dda189c31321190dde2838b8e86270c6c4f6830529da0c4c1d68f5b06ee1cc4097834286ef0e940d4915106ee3eea1d6c3a5035245447dd870d06ed0e9618d89ed060a53b41898fbb22b219c47ac87090e1a1c143cd87d70e521944843952b067a45440c9830b26961a242978d9f0b762de218dc3131f76423413a81a5063645442aa85ab22fa30343cf870d062f0c5c158431b9f7642341d287cd06350e967dd908d0626069413a86710dde1c1411282b1062e0dde3eb831baa564b5c0c943178e6204b47b74313a9c20c1c18194ed211a0a544f68fbb257a1c24386879b0fae45f4a959151250e064a136c4a92211098e844915e828b2e5c1628aec825700445a98ab1061a2c2a08ec455019e482a016c11d028a04ac584802d03cb07e475d402d84c6298c0168b5103ca2fc40b68145023a2ecc0958b09060a09b40cf81b305621c2c38286cb0e52468c19f810906163c9476d931105b618cca928d431fa254b2136c26314c600b45a881e517e205b40a2811d176614240958b09060a49cc5c484b304da1da43c9910308fe44345f284510a2e143ca67426d82da1cc43668343141a475208ec145023a2fdc5f88263176614240a2802d16a204ac5848a6304da2fec4b28aaf286646f4385826f0d9655a403491d484db098c531802d16a22fc40b68bb30a1205140958b090cce179c404932f2a2e0c2c55781091e49098e0a2812b24522c220f2c11d028b0794283814517e10796522802d16a20794531826d04c6086c09d86c70d963c5c767872f0562085c1a14263948a07945d9826d06262fec2f4826323190c4e0168b5102da2fc40b48a4503ca2ecc136835717ee500418991490a2e2f94252881107e64e72189c02d16a205b42ec8bf084db19a4333853717c907964e5802d16a229140f28f6f02da51ec5f841e5948a06943948705257a4a0c1588619155e032428a923917ee0e9c1c893c309d9071e31981e905e2510a095c02d16a204ac557830d038e2fc40b68d33067e042408787290e5e2f94382878f1eb6032460c8a62838f04740e341458a0614245f28c79176504ae0e3812b0a0e0512095c1e517f6071c49b811d21522fc413685e717ee04ac36a83911a12136407e90c301c504ae5d98a63025509b601681c7023a2fc414a8b510cd63bcc40480c914c60c2c92a95410a2e2f444a08b8883cb3be41858651038e00b45a8811d0bea2fc4342816d0a2e0cfca1c87290e5e043c382878f17ca3d6ca0180c92496298a0e3c9cb038e2fdc9d08f590e121bcc3cd8a450bd600b45a883ad243a2fec0f194430aa6363c2bc41c7948a0a540168b5113960eb495e8bfb0e0617d475d8f4d03c63efc730830b1bc22aba0a2cbf1023b0514182811d0616144c7d18dba828b0474185802d16a22c241868aaf1f46495208ec1c703ca2ecc284826d060a04742fa868324ba2fec55780cf0cce4cbc2f3814484db04740f28bb3161224dc189886f0e063d34a17810f17ca142c7cd84cd02f22ffa0f2c11d126e18f4288903f1612071c136831b0e063d6c06484c3282618b45b1411d838e079418b8bb30c7a144481f8b0906361c0c7ad80c917a242e4261884d28262f9422884690a06043c08e942f1b4e36a438f849312610c6e7a6942f0212043c6098be4862f0794067831316124be464a80f9184d0c4e067850908e221bc385876717a233fc94c41e583ca0c4c5d941e583ca2fdc4e5863d1aea14440b4903f161200b45a881a9275d0c4e0f28bf71396071c18985a50352033c15887090f36448c2fa8bfa8627182c0148e6f126e55220f2c9370b7a552461a41c78c0e0a0c0e38b09005a2d4449b81e5126a296c2958aaf0d161a140ae862d1c522f940878ef50192504c53141e5811e14a41bb41c7860a260c3034145986a2fda016c02d16120c740e38f83051224dc0b89248805b071c183802d2ac22eca016c1c703ca18ec18380cf005a2f944918bf1025750fc5e8402d82562abc0e381e528661c2c36587031e9a3b8c067863b060e0c6c1048933021e548422a88bd0e8a137ca178139028a10b4189802c83cb071c93b8bf717f6079460181c70512179c2ab860b14c6169483e41e59632071e52283a51c822c240e3806910da07945fb831717f614f44e74317874a07940e3806910da479a0f2c1c700d20e9428a83a7083d071e1d28e4116120c5c5f88507148a04ac55781c717ee13645e8819f13964a0c5b3870917f61bcc2f491da838f0e947208b09062e2fc4522812b155e071c5f2810f03ca2fec3f385f517a218ac2f08f7303c61df4379918883cb079414d90432311071e52285eb0a2a071c29bc22d17f50e965d98317148a04ac557829317a2274c29b4317948a04ac5578293062e2fdc2f593a1103e2fec33383a5103e2fec18b8bf7148a17ac0958aaf0a222f4441a8be5038e390458448358aae199c2f5864b08b24d9c62c87af0b4a350240fc83502fa2c24335831717ee4e8452285eb02562abc14983a59766298c2848fe6851f) (q (ReplayFast.packedGroup 6 0x436e816f00ee002c68b8067006a3d3c0f8840126163ab20b7c0771b2e002c68b8e01000a357c000840f1bf204846d786dd02de3abc6fd8dff28921cd439e944d01d635ba0b7c0770016345c033840302de00d4985416f83fa0cbc18040778016345c033800100ee380c21c809b89e2057c04991910236008400a8023018601d49d2903d03e20c14167825f10b606ea03ec73700f31d5c0eb40778016345c6ff8e010a6a109c0028d5f081e37e4018847907a601dc22387570e821cdc6c5838d1bf60d8421b83c280ef37fc700800b1a2e0fcc2078df907a600146af80311e9e14d4213810900f201dc04f80a11b5e37d4075822b1e8a35bc6f98dc1092a061428f845f1235002e0028d5f02de002c0c0843700d238040028d5f1bfe049c6cb80eb1ade01f470184f11d163a4203ec09b084e125403e418180023052005ce011bf637fc1e6800a829b51447528d8a801737ec70080051abe37fc04d81271b2e03ac6b7800b1946380c29a81808017125c212800118ea14cc0c08e0309e21b742a290f9048a002c0a6867b05da37da0c0c42508623e4a0a7c005025a357a03ec059000a357c00080b1029e01f412291c102df04b46d740d5892612742348e00816f182c741858a808b000460a804507ca3a6c36d4045a29202dc0228d6f1bf237fc70083d3000a357c23c8e9b16aa12547018545082902de1f38a0b1c090116075854f1b5e00146af81211b2e144ca258414800b02dc00280fb004601146fd80f71f96153a05bc00501ee00dca3c80d4808b01146fc80fb1c02001429983c9016e11c42888487017a03a46b7849728fe1dc439e86b90862081405a8e03074a37f205bc16f1a2e060405b8d6e8303001428980fb1c0201146fc83c9092e040c6ff841507aa365c07b80b923223fea0b7c005041e01166ff80451bf603ec7008425079a05bc3a980e901ee35bc6d78497028200320b7c0451bf603ec70080f703ae36ba022c0fb1c020dac1f180e91ade09346ff80450205048e63a8e6c8057103c01540dd966216ac59740db8d9e09cc0b740b7816e52fa036c3e31bf5012e1b58fca800b03dc0028df901f638046ff806d078a36bc1f180e91bf635bc24b8425028200343a981d6801b1cf435c83b7001a036a015c6df1bf9001607d8e011bfe01b41e280dd1c0603dc6d7802b084e14d424a804b013e001206ec20d005637fc07d8e010a76027c03683c50246365c05c815f2322037408c41239bfe03ec700853b013e01b41e281230eae113a091c001030237fc07d8e010a76048c68b8f3d0212027c898806d0e821af4a268f3b1bf610f41f38e0507b605943e443db9c0a0dfc6fb830d067637d47a2905b1fde37042c882fd0ae62be20c0cdff00da03ec700853b013e0f140c043d5aaae0afa036c0fb00da38047438e48875b16ec880424d892a3f04701406d80da00046a5404580020f4c6fc804500a901b607d8e01049a0f9c6fd806d049a0eb41f38dfa875b0e7c6fc83c501f638046ff8471057e1d0c3b984bb0a760832126c0fb1706003c90942478a7614d46d78eb31c05083607b8dae823f431c61c40058f061d64226400187b6380400084df1bfe025404080a30152345c6d7853b000a37e409681231abe365c1d680ed01bb37f426a84232296459a002c00507aa37ea002cdff015236bc1ed8e010002075c3aa874f000901b624b802b81d235ba002c0a31a2e02a46d7812d1abe0204002812309aa03b46cb4005810204b488b846c800337fc70180010a720012000ce03000237ec0518d17000a01640268dff09be1f1c0368dff084e137c0558df50496091c6fb8df301ba1d5c3aa87410e9e1aa40158dfd06d2081466283f7093a365c26a8d6f05ea047a015c02b1b82063465082f509d901b670384db00b201346ff84df049a1f1c002400180da380c6ff842700021aac3ad80dc8003380c000820d1bfa0dcc03f80ab015237d46d7824d048e381c6f985dd1d5e00ac096850f1b82357ca46818d200913b60918d96841b37fc21380dd0eaa1d3c10684db815637d2106cdff0496091c6fb8df3041a0f546fc420da2ce135426d88f71b2d037626f8dff012a111a000c00100db028c68b4001800200160548dae800301646ff8e03084e137c04184ed0e6603740008005015637d429b8dfd00da0fe41048215041a17146e0902b1be514de0298e9a89db137c6ff80951f25137e6ff8085078a0f6c70083d3079a37e43f08dfa88db357c1d68dfc88d303cc6b743db8146345c0548daf025a03ec6af43ad8246365c05c914e874b46446cb43798c9a4acc7ea868686ef30c433d431b9e4e40342374317a5ee45f2189c275034a19c43e687d70dde1c1418b822483ab0384a4c41938ce22fba017d08d09fa064c8a88d8d1f7653d445d81d522de070c2d8802f060a0c0c4f6837929c100be0c991511f7613f48ac8d8d29ea22ec2d881d522de070c116802f0ab61924a768377076216843d187a90e0a1a8c9418d4d13da0c1ca70419383aa01ec0c98fbb09fa1fa4338831313da0c14a76926b21190c4e0ea916f05263eec8ac822d005e4d4c2d5908c83ab0c6c8a884fd03aa1fa41898192863713f40ea8d8c8627539c84641d583aa169407092cf0325075684681d51f760c6c4f683770c8e0c14a76867108da4544a7a88bb07624b5c0c98e4907b5) (ReplayFast.packedGroup 6 0x2e6408787ff205d041e2d280511fbe0e8497440e79752012c03d40d580962a045d480d5033e32b44ce85af174903560258ba900da285436b8829002102d67c1817702e2239481b409ba1f62e62025c04b01362c845d480e11bc22e94185864106aa1a7a025c0b5174e199c5d480e1005e17b40258ba729862e945ae8b59003a2e3a05ac5f5175202d456c80d517462e9432085b513390356328892107e650ec0f1855f0c7601b450a88df005e0efc8b191cb17320a7c0878637205e114463340b580da259450a409b81362b6403690271429026e0368a1505ba01e61448307064628244428651215233247c1815901ce1fc203bc2d9000101b60368b210412237c03b8e5b0bea2b644ce8079252a2e945d486410b5e0694ab18a731c9101e60368b2100ee33244ce8a8104122e947d091d280ef2e9c4ce8077175201440d28079052a087c86e826f17462e94320855b2ac609242f68ef70c0901e64ce8077175201445d3866700da2c8446f8ad906062e942ad807912122a0203ccba9174a19044ce81a525061c8c25f8f510e122e3c3d3849b0b4101de5d3806d1642082432681a500ee16942dd8ba326be2a0416a91dd15de2b6203bc06d185e2c82036c07900da2a0403b8ad9061a19ac01791f1133901f62dd94ae80f317a45d385eb174601dc036936915022b6435281e31d7501de4ce8077175201b45408e53174901de03b80790bd252bc5d34077933a01dc0368a81005e082a03cc99d04ea01b454082090b4a16ec5d18ba50e46069c37291d280ef18e4334866717322e9c3268d7080db01dc56c806d0c1a2e9a03bc06d174e082403b899d052a4af4384879b295e16ec8e98ba480ef2ea40708ba50c82195c3e6870527722672036c5c50cce17a4036899d0c9e00bc16b907f0cc22e945d185a50ab634ea036c02f17520144025cf630c822e92022c953139a25dc53793d2806b29bc0d4885680570a4c4e18a491c1a4cbca74837b13490016a2a8420800300040c0802b1c0237fc000800b1bfa00146af8df900620d941e98479071a384439a873909aa1ccc3b986b70b8a00d41f38e0500a212f42998246806b002c3fa402b805601da000c02b1b5e03ac6fd802b1b5e35bc000849702023802000cd6f001637f46fd8001040a00ac6d781011bfe0f347004001800a357c058800b1bfa0da4215800118ea1cfc3a1874f1d460fe48a380b529aa17147018d971bee018c167882309de0bd43408d5a8057026c0158dff0a72027c0058dfd085a00146af83c5006a37ec0228df900620d94223875707ca1cdca238e00808b01b401ac3c5001637f41b4802b1bfe14e404f842d088e1d5c01a87412b0d00d606a802b801637f401584231bfd00ae0228e0300fa00ac70380791bee01147018169000a00040b7804b006a09447d68163020d012e0228e011c0600146af8049009a35bc6fd804b1bf211e409140359c0600ac703844100f237dc0a1800b1bfa017c0028d5f00021ad434d814f1a2e018401a812100ea365c104815f0126098413e8df4805700ac0a78d1680570114701802b00fb04fc6ff402b80fa37e403c8df704b201147008e03009637ec0268dff001637f402f809f0a7650743ad802a80fb011470080051abe11e403e80491ade04b468b81830247002c6fe8365000a357c018838d0e6a1ccc1fb84d5024248146cb407d800a357c03e812303070f146cd407d808a380403c8df700fa05be04f8dfe80fb002c6fe805f028609641b280051abe11e401886b10e6e0e3203cc14f1a2e01147008dff013e380c0028d5f027e05bc6fd80791bf201f4a244079808a38046ff80011c06053c68b8061059e381c09f809f02de37ec0058dfd06d201e470283ed013501e684a874100f105be0008061059e381c0b2800b1bfa10f48508df30b9a1f946fc413f9c020f141e983cd1bf23f0c6fd40459c06011404dc14f1b36345a022c3eb008a0fac00586da808b01141f78df9001637f46ff809f1bf6381404d8d9702be11243ab87550e821d3c0c191670b261354992409b800a04846af404587ca10f41de800507be002c20c9127008a4044269400b800a357c0058daf0136048e0968d16813705bc0058daf1bfe048c6fc809b1b2e016c09f81d7030a06ec0338001048a024c0b28df704b209441258e071bea177411589ff0405075e1e38425009a4e1204dc1bb0002019c04d81859bfe048c6fc83c7084a002c6d7809f1c0614e422387570e8206120ddcdff024637e41e38425001636bc04f80051abe10e41fe8e030a72111c09087531b2e10c49028d6e830b035415f416f801e37ea005c1010015051e1e38425228e127436087471fa5048e00580051abe103c68b812d00ef04046d7400b8016345c0918e0300ee365c70080051abe103c6ff8df907a614d423c816f097612540a3416f800a357c3b886b928a2051e09081468247002c68b840f1bf237fc70080051abe048c6fd94490e6a1cdc39e8757289a075c0a3cd6f01d636ba091c00b1a2e0614039840f02de01dc6cb8373024637e47008dff07a6016c0028d5f024236bc0758d6f0092051c0dd83e71f2e383c6fa8f8f1c0d06ee0028d5f1b8238046fc84791a0a38142c886650ae62ebc56d8051021e3af45cd41238016345c0c28411024506160058d1700023d020b7c0051abe01dc6cb81211b5e)))) (q (q (ReplayFast.packedGroup 6 0x101e5658af907ca2bfc5728afb0b66190c8f944018f9a0ff61ef8d8087cb2b2c57c83e515f6193c16b8e890cc62b94025802f094a1d921fcc1a904ea39ec20343d787ae2bfc2d78a5103860b6c0088cad000206a43708af887af2bfc2d78a5107ae390c4f543d795fe29440e186450b5e43a498c830b111e02d2175c2eb15f22bec264896f226617041eb42eb95f629442dd84c515960bac57283b112de52b470543eb95f62b2c7138ae51e52232a1f2c96f07ca16ac57d43e592de29449af8afd00f62bfc57d956507ad0f7e0d4896e87b7132489943d7959616c4528864903864ec40d48cd915fe041c38887a3056e435c49743d593c639dc50e43c39f4e2aca1dfcbe1035226ea1decc1b1c310ede14a8a58833306644f143abab1a415a1d2c00525550e8e2af9428871b0e8c58a437b8bf623942978d4686e7044c03d411d8c9604721b5d51f05610da692e801121aa0c74300868a86c32e2c1d88bd28653033c8094301802204ac0e48b0a85f74f742c541559b4a05546db4251853a15fa0f8c5290a563b2a0b9c25103e205cca00940527320bb62de8d9a857f453474c427d950a26849418a1884b7247c6428e432399096653e899925062842128c173280a144c76894010b9607c453a42498ab609220fec005061105ce0b9817904a2180c0fe86870c5645da0fec17902e607f4128860702f63e8c85242518b9623920fec17b219a07c686c855f0c76144c33d81f1046e3d14053858f075601d20f8ce8b21b2157c7e88e50833707f4184411f8a8e15149664035a16a50ea015c3a7073e170a005c5932ab100160f8850f000a06dc6c6822d0016059c3ef84f305da46ba005c50f000a07c40db8d8d0016402c2c386b30c15002e28b819b0a1e00140f881b71b1a18ec48a822d1e4e4e9460d80350b0616ec005829d1e45002e008917500560b6c016811f0386002a01ac035223245fa0cdc1f1000a06dc1168f27033609449d2816684a3143c11685250fbd066eaa885870db500d60c6904c800b08b428780350c7624546c681f10336001408a82ed04a2059c8d784f284a3004403188b10b7600b416d850f0a2e3b1c292802b023e08160e18f890001047e0088a6b1562278c552827502da06bc8fb402b8022258c4e68953130e199c2f4802a800b00d428787df000a39a41289294800b143c3ef8205006a418c287863b122a066c16d80050b16163c1d591770d0617f433e8f952286460c9858c1b023d0016939850f29e618ec48a8011005a18c431582510e0200040028581083d0946341913e8337143c0f8819b006a09441d592c50a1e3e5431d81f102ce4e9460d829d065a194434385db2305094601a92c50a1e3e546c681f12016163c37383fd02ce4e94315832b04a2020c101950684a30ca4049913f0d5a2f12123d487127a06ac4ae420b875e107a01ac2050a1e00d463d820b02ce10049d281f1048e107c12886830076460a128c50f040a107c3038ff90c0509369948300848f143c4a6424594de31a2107cc5b02da27e20cdcf4f083506668758aaa80cb19dc31482fe806b082c20281670a5e00d433b820b080a059c60d81f107fa019412d8d6480cb019410190c70cfa317c303403584161014287819b02ce306c0cc85a503e21fa4ab0867b233a51bc76a92ad05b600d4634420d8a1222220cdc4f102cd06660f8820b080a41340cd819902ce306c30186830cfa0bec33b8636806b29bc62d89f9029e00d45b8420ba28608167a781f18a1e0c1410281f1139219ec014820b048608ec0388fad0c0d082e0f8850f060a19ec6c68205041608bc8a1420b805218a41828d1b047e3dac03882cf0c0d07c610283050a1e13c41fe820b0cf60c14314802927ca3b6c17f90a100e207c2105c20508020ff42788067060a008400a82a524564f9417f90a1126a01c4121850f1b1a45e2102c50f09ee076c0b3850f060a4a2c27941f1860a08fc121841f03ea4eea0ebc19f0f5506ee1168a9c834f01445a2418587220e9c28a84c301a6119c36a8181883e01d492188ec82df190c1d38b1522160fcc760414f82da364432d830b2a621f520a1c1c3000104fe3278efc82470ec478680d90945026e092943710ad01de32083d70b3d01b61a78ccc809701b45d1804b25ae01da036c06d25de012a036c99d16b216dc0d4856b00ee012c31c806d142a00bc0918b21174a04fc5d394c321ba448c935861f0f2a2b64771903f1822497408484e9013504fe03b899d0352012c327806d142a25948188ad906163d6438287291e1e4362091c04b00ee3c1c0368a1505aa040488340d5a95a371203bca810e4601b450a80d5060e012c03b82d90002039e72f917b0475035606a8ba3150226740738711020f1c1496140e781aa2e8c5908a8100da28544ce8ba51a9a2b6418285ab052606a49ab8107174e0c2c0e3903c81ab2c84540806d142a2674073819f25361c0c3878ba501aa35341828ad8820f2e943918f3681cf012c2dd8a81133a39a42c88ba5295a18ac9d98b591e522dd45c740d596422e944ce804b00da285454086490e460a4c94d87090e061e9c3878d4d056e2b641858ee90bda1d245d1933f1af62d645d385b12a5101de540872322ea01dc025cba900962a04322806d142a039c5d1863b01aa2b640838cad225e195c0cf87cd0e322d045908ea70a1e) (q (ReplayFast.packedGroup 6 0xbf22dacf7f0485167e40d814310e5164e4c3816d13850e061c08686839b073486186e68aff0f3467c456f851a4362255cc250cf5063e0ac8e94831b063c0c68d771d6911ce4728ee888c737ac6f383c71bdd0e761c384de869f00e4a13431589524a620c2d0c1281505ee167835a817b129413f80bd074205ec25883150d1e061218ad54511c505ee13f84a5017a0e840bd830307860e7403d8307062a55145e58bb913562b9c51181a521cd0c561d0817b060e09fc0c2c173036d05ee05e8f1904fd05e60bc9478817b0e8418a809b04fe05ec25583410c8602f4028931f04fe194c0c2417b84fe194c1d0817b030b50dc2b7417b862a0e84231827f074205ec0c28315017a1294028834f00f60b4c19186d11ecd0d3e09288f5069e3da454744638bce026a1d0c011073b203c13f434f85a6335a0c2c27f0cd2199c1e1818486830f0c98e431582e609fe0f0827f10ae194c72484a507423f442de83f10ac22dea13fc1e1069e179c23941818a2a119c1c883a701a641dc0c041e183c212941a041e184fe032405e805116fa36d42f384a50ff255140cf81e1031109fe13f84b9095e5504081427f817a1294028827f1a0a0e445be837f1d4215fa0d0c651060a4ab419692a924ba057c7cc8686830b2ef42558b9e817b0c540c28713030a15ac05e81a10962164a0d0c185062a02f433884a500a20e742ab85030fa2119c0d3865706fe1f343e590812aea18d4a4c9421143e06845714185862a02f4231859f0a0606145dc459f8a122e32231c315017a12c423181850b2733c408b446382e6094a1cec50317790c561e180bd8a0e00bc27e84a500a20e742318643096254dc38a839f04fe02f40648657226e1f3414a870501b20ac40cf841f2a8a42bc01988f306290e7601784fd094a01447bb906920ee03241bf859316fa54e472c91d70afe55141ce819f0c7e3dc22c9d079005d15fe95281168ae734d453944f988ca419420784f88ae352bc86c83e9014e3a2a2a7c52b28a63b422a3c8e501261a1c12f86068a8b26140b689c08a7309847ee45378c9a21e229acf5901b10486a1781211eb50b0e161842e8037008400d8b5b0e7514a611c8f3c8a4b39041d38fdf00210f2e2f583ca8a3f20fc83545018c2613c6070865689df155496181a90b5633b2276d0cb284200ba18bc3172629137e067828f83520ac43a6828f0e15136e3cb81a92225135e2548764898b157c84e44bd8b76542a247ce81091e122c33c8c54897740240bf449d82da033c84287690e621b343868343067e47547a182b0892736641a5447d8a26275a236c7fd2aed0e5e1cb842e88d30f0c3104265800a09921d6d5810759117e2808fea889f14049fc427b9a9209ea226cd491f39112628784d6888f143c23e443d960234b220bc41721f110de0308d7e8863199c467438b87da0e2a215c3ed1c95109e0288b4a857b0af471f4421819e11540878a072656300210bc507042a085c8f044078842045c203816f05ae25541498b650b761294429859106fe4502203c19f0842045c203842712aa4a6c385878f052605bc215816d0e0e0c2c8d48517280612945b2442b85b225e2213c2d702dd10860b783ad875a045a203c173131d05be0b7898f02e6045a0b7c533131e265c21084270a2a045c1d389930c82195c3e687cb0e0a488c2038967000a26340b78102884f265c4c793d1131110860708955022e2c5471783a7033e4f6c88a44079eb2508c0cf905888031cac78743fda2f2046201ac035208d0fae9d58aa487cb558402542d585aa27ea1efc02f0f850396a2d80e516f10f5e3038de1066a24d21c4d03125ce43621c1c63d0a2a0e9caa384d887030cb414e92e11ffa4ab2175c63b1d4d077e829882d27bd04fe1618eb082473d7c7ac40d992de048c57d83d725de0362091c0d9024604fc57f412395f6190406c8123033e49cc1ef8af88247038432b87cd0e0a048c02580cf0561048e06c812315fe077c1758af90802498c57d42eb81b2048c57f80e119fa2bec0cf81e18c823dc20efc0d90192131c13f80d88247193c81640d992de0bac57f81230e4a2b2c57d85ad0c8219543e5876b0fa61b8c3e6876103c200bc0258ae51dc20ec41368eb91a160e041c481df0162222c44680d90d761a4414b91fc83bf070c0ef42eb95f62b2c17580cb0b76048c0258acb15ca20dc25483b11caa041471641e18246012c56581e109522b920f0c1e115962bec175c5b112dd0786091804b019e067c0f08aff019616ec0659327024600bc02583eb21fe0b5c9d841e1824600bc02580cb0e4a38bc44441238196048c0cf84d882470bac57f8acb12de16e40918afb0c8219543e68705019607848c394ee83c307841758aff159625bc2dc812315f6190432a87cd0e0a0ac406480cb111e18941c841e185d62bfc565896f02462bec4f581e104de09d455d8383111e1f720f0c5b90c8219543e986e303c109ee28a827a87072bec1c182eb81964b5c17541238196048c57f92d702460bac57f412382462b2a1c1c3d712dd032e56583e515fe032c091c4b115c9032e57c83e515fe2b2c2d9865b0f9a032c1fe8af881972b2c57c83e515fe16cc03d80cf009614540648ae50c8619543e5876b0f9a1c1406580cd0566222c446840706fe0e0c9118fbd0cd2140c9608571052e1a54751812315f5) (ReplayFast.packedGroup 6 0x4b0c0cf882b20e220f209bc133022a01040b9883d282e20743f78221258606a42d581c3224904ce02c805d058204cc0b4816d101604dc36486f302e64624406413780b60164a3c9035100104ce160804100b601641f2901f026e04cc40585030a120324403907510010f9616083e50fe61b1c767926f0d8e3b3c16083e50fe60104a19929d100241c440642c1834a09d41f2805b00b2017410e86f50d96407c2478169206a0b04430947910a9123e379872d1edd0f9602092d707ca06ac0d2880c87cb04541f281b70082045402c82d71e9e343a1f2d2d700810b06149805900ba09d40d282c0825f146472e84590c8e0ec42568f56822b01041f2812f022a019427089011152407c0b686c70d861b2c7678f4d0e5e463c44381a110ba0d2c19f80c9061613248d4936b22663aac24744e180ca04bc02083e500be138445588a71cba1dec76784c91d1244cc42787fb258616ec45644e18a0604bc02083e500b6017c27088f108b2138c3bd8ecf09923a24899886110164b0c2dd891289c3140c02d805f203e05b436186cb1dc61cbc82784e087cb04bc08a806507ca068427380cf062a1a5444343e5825e045403283e509cf236c02588a30d021ddc80f43e580b6016481a83150d8e21747679432862b016c02f80590d3504be08a8315025e140c28488da825f010418a84fd0982152428b81150c7204bc81f8503110d04be020806500b6017c8c786950e3e03243bf916108a21394454812f0e2e139a18ac041022a18e402d805f00b20c5428884c1207e152428b850b0f021384443918f0e3e1b2c1f2450b862a1b3402d805907cb51ec09b431580b6017c18a86c70d863b3c77183e50082045446d80cf0696139ea0b885c862b045402d8059062a40d446d44d180ca016c02c903511450c5602d805f062a0f963a284e308b2235a18ac041282e1dec76782d510022154961860e85ab016c02c9034822b0454032805b00b20b5418a8875060a52444519035019e368a18ac31500820b5408a863900ca016c02f901f02da1b1c36686cb1d9e1e4c397834b253650cc1a1833f0192067c137830b2352145ca0184a520d221f4182903f048613a4273909b1b050c5602083c305aa045402d805901b20c1418a870b0d9640d41f2431587860d2ca19922f00950b5608a80410c720f0c18a80d910c20c1416a43158082045431c83150a1a40fc744884a862b0454032831510ea21f480f80cf0d8e1d8c8428882862b010431c8065060a40fc0fe884f10aa407c06786c70ec6421442c42d5a07e07f695684e924b904560208115245e1a5208ac11500b601641e186910095045608a901f0d863d348c7411589aa0104032805b00b2176c283918f0e3e1b2c81a8139245e228a020c065116a016c020891d203e1b0c77181150d4a243a08ac065116a010448e8315203d01060b9892b09a2243c285862111d618f40208939022a419c42387b5207e1c8416a40418c4223ac31e806509a2243c49181fd09a20104487462189a2188448744d180b6016428184d10f021b3409b816928f240d447544d18a06016c02f84d08d4b3dcc47e433b9c3e36cc19d8e168d3f3b3c94187fa8d1f462483f88ac8ccb015c04980a302b5132e26585c120b909b60d2880080cb09b499e80648c1f05cc470406584da019433244d18d3e138a032c065127209b483387b3022a211c268868f11d5045683387b50dee179c40c805900ba183a032c065108e09b402c805d022a0c0c44e918f0e3a1bcc8c48664822b0194423811504da016c02f80590cf6248c288890f0d3623aa08ac05900ba18f431d88eb1256134437a918880cb09b402c805d060e1a3c47584d10e3e463c44e81f90d4a248c0328c0b022a52fc0678c208d4b016c02f8059121e1a6e3a287810d9a40d2268c05b00b21342332c17312550b568c7889c84db0b54332826d121e016c02f80590d36246c34fc45911f91a6e33282d504da243c02f81690d36397447e469b85aa1994136877b0f023b3c390918f113a0c747f8887110324a0c7c188468d2b3e348c7426da1fa015c02d805905b2132413688db2612221c348c8bf231d1346365903484db015c16c90fd09a2132434087810e42463c98486810ef61db443e888310ee146413682208d03016c02f87451cba235a332c2d500b6017c48e890121fa23c422c8665099200bc27192930f020364390918e8ccb23c422c805700b6017c27e84e30f021c848c7920701b1188602d8059206a0c563618f4d231e001444e42d580b6016431082d5062a22748c7871d0e3e1bcc3658507206a04e447580c920ca199431e850d1d4e211a332c05900ba46241d3892a862b0c0c47e805b00b2524447580cf248e40d216ac2d50a0e193402d80591e3a3c6c18a918f052a1c6c38f8ecf0d9640d495e8800862b193478e805b00b221f406790351dd60c5216acf1f0a0e016c02c866502720b5436346658c9a015c067882b05b20c1c67942d58ec63b3c87e84a500ae0d2c156861f08fe215416a882a862b193487e82d909a23d2c43b887d062a220a310c91d0c42393441c4621a1fa1294310866500b60164017804b019e40d490086c68ccb016c02e850d25262b5406c4621834a202a2edc8a9078622aa13fccc904fd07560ea807a826b04d43bb81e6863f0c7c46445d98a1e3a9a2e6d21b221e))) (q (ReplayFast.packedGroup 6 0x17c02c805d010500f628a87050752488c3bc86ef00b6017c02c805d0d2e00f483280838106462403b88328107016c02f890500ef140c27140758266025c03a8403073223b203ac0570266010428a80990e32463c3bc8797012e171402d805f00b202fc30e861f052601d40ff8e6500ee53bcab981c106fe03840ec8083000e0aa42bd8d1319ce24142ee82f509ca345418c8d108107145402b809700ea07fcab9805b00be03d42078d370552364a03bc07500ae025c0ff94a480eb0a4c30e809700ae031c041807502b602e47dc802720ae01dc0e04083812e015c02d805f00ba36742f280b91f7101d604b805707fe103c65881c100ee009c05c80751e56020c33241c1843a0102063c2930c3a1454020805729de031c0e0840f2ae601dc10ec07b10c9070602f805d1b960aa46b040c780b2017468682a9000d01de02080e1012e015c01082a30ace115c0e082210bda01da05fc133012e015c05f86311cca07fca218096817f04cc38282ad019253bc02b821d0a2a026404b8fab091a0b040ff80bf081e0bbc07a80c685df019402d805f1b42373c17a915d067502fe02d8059017e33bc07ac2ef2ac102fe02b809703fe1c1415680c91f56087405f80c781ea031a05fc057012e07fc0138705043a1b1417782f5017e0c543288f02862b0194020805700f6418417bd01f12250b0609980991e9e1c1415680c91f56017402c81051a31087631a8291055a0324893896b2615026603281330fae1cc4382809700ae07e42b28099012e0c1402b81db043a07e40cf82ab05223db442883fc843b1b5c0cf82b1019209ea099c719012e015c09982d5231e21f40ed821d0726238210ec04105aa01ec07081330fae1cc446d87790e0a010402d805f043a067c1558bef0c3e19c4271421d812e010403283e521e201ea09bc6ef00ca016402e882b043a09d440041338d8a016c02c83150dde019402c805d02664efc40041338ef2016c02f81158e8a1c14362809704ca201c1f292830c1a176a04bc09700820144099811520cd04ce020806500a204cc48c81372042196a09bc0bd008104ce09b87cd026504de3bc87190a26025c020805100b6017c1609499000a210c485903f0e8a18f447341158f5e1f3c08a40978082019419c801102661f343eb87190f5a1cc4110809706160cb416081370bda3c4204bc097044204cc3e687ad0082019419c80110ca201440b98de10bda02f409b814f123104de02f805d09cd025e11081330f9a1eb438c804100ca0ce4008805f00ba2494268855b065a3a142eb4065812e019402085f100f6219432281372159025e03280410be201ec4328645026e363c32b4065826e0104163817300ca010402d88071016406440140658be2019409b809702e60bdc02084070fe6202c322905e812f010403d8065026e045c432864506e616e44064065826e0194020805700b6017400280970be201ec432880d1122191456a8373034a1694a0c883c8be30104070813700ca332405e88fb0441025e92f85bd1fa250642af809686e7195c02042f7826e0104163d52b044104de03287cd058e0bdc38c8373197e17c43d687190dde016402e9067231204da1b9c7ad0e321b14307906706e6010403d87190f5a419c66482c085ab1b1416a43738082016c02c8373206a239a307c00509a117c672084d085ef0bdc3e644e1a536219217bc7ad0ef21c6402082f709a2419c1608cc900f513468c7889087cb1de438c805b00be0f948c784d087cb1c648c7887c85ef010402d805f06060bdc833837312161d14ab088e685ef0c0c02d805f120a1d14ab088e0858f138416383032ac21f3417b87050d8a176c93780410c7624543e987a70f9a1eb402f805d0dae38bc9e78221082640dc2c785ed0aa6175c1f245db80b6016481a88548a1745341d242f78082194c0b9830300be017418e8e5b1daa02f4ab08b5d09a60bdc8c585f11c250bde181863b122a05cc72d8ed5000a017c02c82f72676262c85883a50826348a111c8210ef21c14377805b00be016402e819f04460aac33885e90c3e226427193b7080a221a270c7cd0e3213843d6805f00ba460466485ed05820884273c55b0bad138638c870509c2463c410884b25061fda270c63b0f5a1c6402d805f00ba0bac24786310aa618ac2af8d5b0582175c2f686852796056c2088d9c89a31d14443448f8e32463c38286c500b60164425929b206a067c82b887c87cb4d3440a43ab84f621f218ad03510550b068c78898826f01044218373231e2082099c04100a2045605e865a80cb016c02e8065022a2b5443a81330c1a22ca099c133104a017402d811515aa21d400288a90a0619a4020806501c217a437c413380ba016c08a8ad510ea001445483152452228a08ac115115605cc0994115833e0454099c8ad03521fea08ac04127a213644514065808201ec008884f115a157c0b98fd1115622849e884b90756228a020c13300ca1fec09982c109a2019409b884f022a2094020805900ba4a0c38486f3231222b42dd844c858301940998137109e0454412869f0d8d04de099813709a23a24020413780820b5c36486f300ca045409988250082016402e868e8267045409987ef022a04cc09b8839203e1b1c3b1804105822074744882b23d220ba160c115026604dc41c901f0d8e3b3c020929b2866) (q (ReplayFast.packedGroup 6 0x26ec2f3802f1d3d0bbe3168651090e122454e837f01920a4c93d42d580be078408b92ef17c234ac16a42e3a94e43520a5cbdb02962cfa16acbe7260e0b543018a430bda00b45df86470bce24444dd81a90b5621fc3d58f47153a078c14a8af72a924aa216ac02d17ce179c983802f0f8a09463cd8250856f21fc4dd425180b226ea0f0c17305ea2ddc5b284c916de0eb45ab82d714e2040c2fb91d0833b17a414a8d30832700b44dd82db02862a72072c5bd27ea4cc430480e482ab00b45df8af71742290c32380cf28461d7c527405f8ca6017c0ce88c516e619040aa816f2a561f2c387815914e20a4c0e182b7061602d20acd02700f105564628b730c82194c50281550b4a195c0b787cd034a1c146568f5914e201d45644155832605645b781e121b605520f0c19316e619040ac8b6f0c76067c9e88b5703c229c40708cc905c60b020f0cfe31959067602f82f50327056408b81ed032601ec3288323215233240ce8307051201e46808250833b07548a289491b2a28c20c9cbd527a22e6cab0886d060e3d3a0acc17311c504b61c68656806b17d401a405f83260b5408b81ed025a05645788943052a017c89b41598a2a3e540ce9561242621b40f681d502b22ae44fb823703c1056603d90a90a2a3e540ce9561242621b40f681592236078686c90f303c2102c41880c9224d056603d865115c60364257814e825b07b41778af115e619040ac812c85ef06a44bf42ef852a07b417782e9133606a466c8b9c85df2e6c174c0cf2a450b560c982ef02e6194c17a816f15922dbc14a93d116e62d5c32085af2b1e09ea0c9c193060a0b5461a82f52ac205545b742d583260ba416a801083270bbc0f682e905ee2f5c0c94315865a37842fd90a92a120c4e28983ba8327064ca4c925314610bde5168b3917ba2f7c9a889b50c8217a4a9583131ec50ba6329860d032e01ec16d82e885df0bbc17ad06f16b90bbe0b98a0516222dbc9e88b7316ae19041d38b1507b209d420342e995322f740a189b485ab0c14328832d2552434c12842c7a5361262160c6570f9a1c140968491056104b632b87cd0e0a3d640968ad682b306a44b6415596ae17dc93c414d9f0e050a096c0cf05621f447a44127838616c408381a91d85036e2ee8418806f1dd4612400d84ce1774a4d40039b36347c01b8081012a02ac0548e331c36003402780db01f6049c6db8e370a76347c0aa80ed1d361354718842300061d5474640038e9e1aa41fb800329f1036e01b80a91b360b52006ce2d006e38cc21280a91b6e02ac70d80951b3604b471b853b079a101c16a80e91ae6125c0b08141001a036a096c037015204b46db4127841208541a28f7d1bb900de6cd8055102600dc7138d6302b238ec0938e2d029a0b0471b414d86c611e41e4814d187e35cc0758db6824f056471d8055006e00544098d9b058e389c6b18e371a3e0b540758d7328a21aec3a781271b4a054c08c8e9b09aa38c41b2842d07ed0b5672b8d62858f015401b8d631b360b060808e5682b3366c4098055002a006401b8d631c4e347c72b8127020203ac0ac8da51c6e35cc08c919109aa38c47e08e2d0792125c7c8412d9b3603ec68f812d1ac50a8e0d48bf884db046421f815a84472f9c5858cdd17a50886067943f210a29648e78768843b4a6c384870d0f3619cc843866717f107669d882aa838314b42978eca82b7188c7784137805a2aac4b1926b14b104ce016912907d6146408a411ba87a0ac208aca95028626c207acbbb1516050c4d340c79c76165c71540bf8172505436940b9851a420a04cc6890d0e1104300941506ba05dc2a3409786f61a1a041c64f065a4974306832b26d501de5d78be109262aaa03ac3031211019608d8119002a173202fc0c92a8101760388d6a80b719cc366913b23aa06a437d40598b5649a2020c66b052a508c4228e790e0615d47ac403d808200f43e6805909e21904110405980b21fcc020803d0f9a191432b85a5295e025a02cc041007a1f34163405782e6036201ec057033e016401e82f3012d00f602d8057033e00f438c8041231e212c32286571c5e01ec268405b807a1c6402084f10c86463c441405780b6017402c8705012e010402b839300f6138202ec05912ca025a02dc03d0082016c38c8705231e019202dc05d09e101663bc805b00be016403b8075022a04da03bc05905aa09b44154075807a1c14020929b0556140440e4065a536212a02ec7051cc5016601e87190d8a025c020805700b6017403b805903aa01942af8083091e13c4308863f0c2601d417482e7110d020e362803d00ee010402c81d500ca088432084f10cae1694292406585ee019203bc22102e6010402b86410cae16942d689d1022d0166032901f107100f609987190dde025c02c805d231e00f403b8821231213442af822320ad01de01e81330e32025c041819f00ee13441d38cb080ef04cc01e80830e32463c03b40838e32463c02084710ef21c143cb809700b6017c15882ab2536032430e861f0c26212c1d580e109a215ec739837f0ce2217c271888680ef06a43fb403d813204cc01e8077074e06da03bc1330e0a019401e819f05620324155861f01321bbc02c805d20ca01d441993bd100d01d63bc805b00be01da01ec1330a2a025c04c870500ea0ea46589223007a10143bc86ef00b6) (ReplayFast.packedGroup 6 0xcd492a852f02c6336c168863307973e7c409858e831719440c5900707960f9619a9518879715cc1d49331077742a462f860a87570c2477843a98026393a1d3c1730ca20c94a84925d065a0cac6f088e5000a3aaa0c5c18b0c110e8e0b9835b0ae6134a1d0c18b1dd90e660d28969033a4b221c7ce831ca216421adc0fd064a0e9cab088ed0a160c22005c64d005a194416d91750016000433e83478266031a07ec3a701f90afe3438995068d03f631d82bf1eee143483b846520ca24548b5914d1e7e136407e8e9d083e3cf4ad2867f0171010e02192b8857f0c9415f85fb27aa3b021a3c60106b50afe30382bf0d160d1cab042bf864a0afc476432582e617d41928e5b006a157c8bb43258abe0c949f085c8864b17d42af9177288902460258a111432280491a8a12811b023404883250bfa1faa1c6c20d14350dcea4b89ac86c727d44b28ab684ff09fc070865b06ca332405e427f86c6038413f865a86c713c4320864301c2196c1b18cd308110d8e070865b09e219040c484f10c7e038432d83a120620c2c3208643074626b44a180b321b206a41b1840086cb1944a0784a5074217d46a290310c0e43048a441d592ee25c40ea893e86c73b3c3e78501055502ee31d80ba807b00f4797435d807a0e3a1a9c03d1f49027601e809c868b00f43574037806e327219dc1730b850c660b983051b1a07f40d04115822a00b2127c63b0fc5039e5148173049e2bb47478005005a0cec0d082db022a45d4073424f82e62f1c514802d06322efc19d824f14ae2cd218cc63b028a176459a4145852a05cc5e3816d028a0cfc3838729033e1c1426c886f172d0516185830d152a0514016424f819e2e5c0648353145213541a28bcd049e00b4081833b06322cd21a2c0cf068a2e5a1a9c3c3177e28a47d183b50a2615240b484a506a62e5c067952109262bb492e8a9486a705cc5e68345945214541a28bc71f4641421a2d56114520c1c59a8e8f068a05b41a981a913610d4e14a90df0e0e179c185830d17a63be454a43458a0e140c5e383c3177d051632889b11bc2495481885ed17a605145e681a90b56179c86e87ab24d60a440f18f6b15d905162fd88ff02e60d1429788e5126a48dc002850f0c1601c420f837f005639240a2434582e6194447f8bbf03422bb4072842102060c645cb433b977e26c419d830b06460c7454a8aed021e4a7c6be942e867723fc05a4327834a4f4a18ccbc709fe26c42d8816d13620824ab08e8f1a4e043c0648717287209ec54a830b179a19446ca903117a50c560678d99055d0bbe1f9845e856f31fc83241278bd6314207ad0a918bd018609380f500c24f8c79a93d70c9a02ac2a34213820a197a093c21300c22f5c15b80410b52049c2f590870f3e1c342b581b701ea0f14221929d14c225641778a8a84270c5410942ef84ea0ec46e8421380820f1403082ef17ae0adc09384430ad606dc07a8dcd0632084c6f5431980c215ac17781b717ae373402083c5056e049c22180f50cba3764109c3b1134e09d4595412785de0adc03080410c9a049c785865d042651040178a1309ae287a18ac4a51e15049e0308949056e010409389d885df52bc02082b70b5203d40308bd7062a1e7c38682ef12fe27dc94192cf14c10bbe0308bd700820adc2d4856b036e37541e284431bda0ec44d38275143d0ade15b80f500c22cec51783f9136d0ade17780408327191c1e541838bd606ac676929a81eb43f407a9009064e3ba40c1810506b9060e300950a81eb0104177806117ae18e499e89db1f0e0c6415b80910bf64c4c9a58c07032603d40c183472902080427e83150f3a1e7c3b3870d23ca558413e899b028629fa18cc28d0307060c86a864d12be01040308bd70ad606dc87e83c51b3603ec3f64315a2462f8c518917d13710b5687e912d06b90ade556950108e5060e08090fc80c315ac03082891ad249dc30385fb0bfa0adc80483271f050186103864d00c2060c16a85f52062059495942d580820f146cd82d485df16dc2d489b685ab081c0308183058e4024047804105aa0bbc017831513660e1c5cf8b9d0b5236544cd431585de549466542ef8dfa302216ac20700c2060c0408041078a204a163c15d02be46a2030c56b00c2019c0448d451206346c48686790a0e4c3420e41838ad6010416385fb0c06021498981831d021062163c935058e436415b42c7840e19349ca90a90a6d0ade49a80930c0e01c437f86fd00723e02103c64d281e0ed47d1846900ba172c80492eb012507862c69333040d064e87e865d0692182a0bad433019e47fa02fc5b108c1010602f81e1022e0b54ab28be1058e0adc020860d03250106ab28175005e2f6c0168af7174215545df8a430c8e129c02042b782ea55940168cc91cb62a743c28a43056d05d66a2956502ea26ec01681931f6218345198d3d15ed0b1e0f081171a8a55945f082c71aea0d4c86c80ad16be064a163d565137606a41638b3f032619443068af71eb21c1439483888327065c0c942c7aaca26ec0d4802d24ee332472d8a3319ca0b1a16ac05f03c2045c16a85a50b822f9c5f0802d1376179c02c879f0e1a0c54177901d1b290bbe5f384c70c7a26ec0d48f5915ee2444288903f14660bbc45c4315937606a45f385e7005a01643cf870d1eb22bdc9838319148621fc18a8a9c8633))))) (q (q (q (ReplayFast.packedGroup 6 0x392471a43759afe10621b9c005074a059c1fd82eda7ca14c215ec0a9060a1b5c2de85bb016a05cc31d83730ac6163c83d86330c560c641ef83752ac20b6c17680111c920af471c802c859b0b342c9437381520c141c5431185164652054c2ed0b760f7caa285bd02e60dcc72480b505b60c4414580a921b208f48cf8d1c862316f4188867907710f7e2de85bb02e60f7a1b9c5bd0b7605cc1b983df89b2134a1b9c1730ca216f42dd95451c920dcc33c8d9b083e16047409193085602ec91f919f19f10f6e297925486e716f4188c38b1b364fca166c02d07d6070c0b68a6a857b18047f441dd897212cc5d04189860e120205ac63b0bb22c640b9863b24ee02341448d690c0e17ec05a9409063a19fc0f0909881cb1944070814e80fb1b2c3c7831080af067c089917500ae295414a8f590e1a1f5c0b98aa119c600b42dd83db074e231c5424057852645d40cf811300ae2afc7ac870d0fae05cc5a18ce3005a16ec1ed83a701c9015e089819f25361c0c7a680571f0a39840f18ebb002200b42dd939a80af067c94d870b0ece1c0c325829300ae00b403e8bf502e616ec1ed94fb005e2b745678eb908a60dfc21a869c80fb067c02b807d0059015e94d870d0fae338c02b411383ba2f2415e8b9302260b340ee8bc927a212cc016933f0205044e0ee8bc903120af45c980cf0226143c5dd90a309262ba418c8a90822707745e48189057a2e4c067850902262cc431d903f15d23d6c851870b17761b2c3b3878f08fe114418882cc857b0af438687d703ba2f240c488f9299a3a4ca4a84a506e6169432d84c900590dce0ee844d17910af60c481dd179209ec06485150c763d6c81f8ae883bb077415e802d04fe1f343828189135a525c88885e715d225945e742bd857a0774a0b83df17850af674481dd83ba01ec016863902262cc45e18a91052606240b683df0a2a40fc574830d08021c1a0eec189078601ec103802c831306245e481dd11f226b415e8373282e133c548935f179e4524326940f030a43621b9c113166226b4512818917920af473d872904ea230c5e142bd83ba06245e485a50b6e53ec08141dd83122f24512802d0bd60dca0c4ca2507ee0af4016411383ba044a096c0cf0925044e0968113179104b6166802d0a66044c5e48403080a2a4421e92810e1a1f5c32c812d031110160898bc902b305640624403805a4f445c94113805a01ec13f87cd0e0a1e5c07089ad03523d648918ae902262f3a0eec1dd1e3e2e4a0eed33d17864b2c08181dd179214141c38c2f0b4a137c4d64401835226b21efcb9307be14cc017864d08020ca41c38efd020510061ef864d0a6617ac2f38a25179e08b4818906d17760c2c3dc8ae887bf4f4401643a1a506422c7b742cd82e62f0a15ec2bd04120d6a15ecb9302e62f0c25a8209057a44540628a90857b06944d641278cd23f6a072c08b118e2cc206ac1ab024d022e592897b01aa2c8c045933f0741022e0458a5d12f603545918b2516520b6c00886e10285022e4bd80d516462c9445280c501ca0b34328808b00962ca4070897b01aa2c8c58e8b0d164a0ec424f8b1f1c423b4c2698e550c763bc428782bd051608dc1dcce81083d0af65948b2521b2181c59385ed003908162f390ca81ab06a459280d50b5625ea06ac0d514ba01ec5948205164e2c94ab28b0d020e25ea102d1230f32179c333808b07bd0356592855501aa2c9c2f382051eaa2ca2102c0d5164e179c592897b00b21e7c3868f59156a0814182829d0c9e2c941668dd3065a3b7415e93c8840b2c9406a8b2712f616ac045802f25e50356592897b01aa27cc8be879f0e1a4ee43068ab481ab0354594864f0c720814182829d03f23db40029257240a39ac16b8f74840b25ec0458b250b5615540258ab51eb21c24381879b1dc615ec1bf8b1d286a3af458f40d584fe1f34382860d1eb22ad2045c97b02e62c8c0d4808b1652035452e827f0f9a1e5c0b98b23164a169c1dc91231f622c9a06ac08b165205cc5918ad11649022e1dc817316462c94452897b0b56505c2678a5d038606a41028401161a1704953860b09964b34a5680d50c5e3f3404580f91e8a23049e58c4e880305cc591897b282e2c940838a5c840b25eca0b8b25040a29721dcc173164627cc1dc8b29164a25ec8be879f0e1a4a0ca0b8a5c87732c8c4f985eb164a0ee44bd41078aaa16c432481070e221e8c77790d726990b364bd83a1164606a4586864d114a42a416b8663163a3b4c1d88dd9218610bc16643a192f62c342dd929507424b3c85c8a5d16ea2c721fbc5bb03150646149855b0322067422a8af6875712f489943a985261f0208ac2db02290e9e252913305b631dc000802d07d6070c1d1cc8315290e6e998809311ca181412f868686df070c323829325361c2438187a70e1e168a0c5c36f0b1218ac0c5436f8c1615cc728418b8c7616442c486312909031696b83a30ae60ea406285731b360fdc1928401010a25cc1fb8401010a03142b98d9b064a163c7938cca818b0e6c0c58651074e0d6c31d85811d023fe431b807f0fba03141d59332818b062c2c0857302e6366c1ad8e490ca23a0403f863b073618dc01d919306de528401380c519f10e6e2b986510c7618d431994850796163c03f839a880342a404986d314124f5a1fbc6510ae60d6c854863b0102) (ReplayFast.packedGroup 6 0xc1e28041170207b42fa856f011a080441d83f303122ab43168faf0a2e489c04d86550f9a1de426e4127a4ee021e0438b191a5e000a043c06700a2019404b8003078a0104334802f010e09fc03c87cd0e0a049c3c88e71096a0832093cc5b0a69021e033805100ca025c00183c5008219a403d8b8106a2049c05e808702a605dc7334153860e40dc18885fb11ca5024674412780ca01ec5c0819f010f014405e86550f9a1c140ad4067a86e000a032c067063a0c0c0018097010e3b5409380650232008410194372675049e04b8067010e02f476a80510606000c1e280410cd2054c0af88852802558403d803302ee1572043c17d1cb5019e18e8097051240dc4148f8308f60b8c2fd8e91086645e4a18400380060a14a0c4003800611ec0018067050a01ac04381f10c15021e033806b00060a14043861b0c0a42cc3454087a802000e033807b0ff22e0408b80870cb21f3438287cf2482000c04b807b1532049c8ab8e5b048e056a001c06700f6045c0d882850ff2021c65693d1142e21a428a8fe50005021e03d8b811e0a28d454f86550f9a1c149b7406780ce1f740438017051a0152043d18100ce2824765931b0641019e0338097010e276a033c2850366019caa841b3910a07c40d8c2850c1504a66d5840a812f194c04b812903623ddc0e08476836304a42878097000a14b4297822d0362253402880bd03b20f0c0178ceb00f62e040bb902483630c1c68d919d031223942fe90991e720c420c4d5a70d0d056e7ac911514a504a6094953f025218b448b4129800a04a42878ea709ee189c311844709ea1a24a04919f213104a6287812902b617b434586852b4a18b42238aac82530014442807b012e233402883c322da13d405e812902ef01448ab8c8f1ce1056e442800500f6025c1e18109017a2e0428780510caa1f3438c815b22ae32b41069539052639c40649541022e05dc2f4821105ce2c0a0bbca3f1446007451e415b80a202f45c086550f9a1eb438c88cd025215742798edf238645cc1f9829b269e173a094c465005e04a204bc1b30b7a073c0d9863b03120c0c18e8e1d122a056c34484e9012e05dc99b4189817a16941e181b1005e07640c480c51602157432a87cd0fa61c143d3820d04b209f4113822f8bd24b545434227871a28044a2928f13a907de106804a83b319ac3338f31237e16fa0e7c189064906ce0c4818a8363143417580fc82bb05cc4b1815d137606c41ad8057018e41b401a41b1934a4f0451c849282bb05cc4e18a49103605744d2849d136105761ad8057018e4fec0fb40e787ee015c1d5407f8c8e3cb2009c01300fe34d402a40c780ae4fd40e780b505b600040738011016e015c0b9802d02ba04cc71d80c70b2a20dc71e83971965057600580b5002200b40b980e7033e18ec166819505ea385477840e7816a002c16d8011016e015c9fa81730b1600b40e786310c56158400086890fb242f40ae84fb068d02de05b805702e606c40738480816f015c00580e71b1a023c29792190366076405b8585083102de02b82f5016d076602b82350c1506ce9fa859108264fc2073c0570466162c31581730cf218c4998860b051608dc073852f0df9039e99893fd0735002e182805701ce002c319862b27ce4cc40d9868906622de20d9c30502e60bb20d8d3310a61002e02b80b506320044073800b26620cc430589351a6a0e3a005c0570b12162c05a817303621a2c34485fb0fca002a0d8c305261e015c17d858b02e63aac0a282c3262105160af8e9681cf18ec7f940db895a3c3202bc0e700ae0af42c38145044e08bc06d8606828b015c15e85830c7617847e286010cf6104411f40e7857a161c33c8239083d015e02b82bd0b0e160c31d80e7028a194485481cd0362143c85b8fed1cda332a0d8c27f0f9a1c140cf81b105220aaa0d8c6510c6e06c421b83bd083106c632883e4828b0c6402b40e780ae0c6405a85bb057a00b402b85870b0606c40d985bd0b4a05cc31d8209028a227c06c8ad316162b0c2ad816d0ca2039c0ec83b1049e0a44ab88af720d6146409785230f12171c3d0424f95a60364855831515ed05162dd8057016a0af42c38583036206cc0cf82091eb21c0c771814502e62d1c31d80e7286a0c5459f41458b760af40cf8f590e0600b402b85870b0606c40d981730c76093c5f9855b028a191c18a942308b22f6a127c5bb057a067c7ac870b0f1e0a5402b85870b0606c40d985bd0c7605b4383830b049e0c5628790b727fe0a7c3289570849f05cc80e817303b214fc28b925483b312943508e4880af16ec05a82bd033e16f40b9863b22ea0b6c000824f00ae004401682cd032a385452c82951de2558418a9128832b070c149898727ee25da02bc24f032a02d402b82bc832b02d42de82bd036606c4127819502e6067c2d286410cae1f3438281d906e6536c65686250e0a3d641068a4c86e7129425a84b90d42022c2038a6d21ca2b120cac2bd0b0e065405a824f22ea16ec16d8001033e16f40b9802d22520dcc18a8293076d0dce15e94db0c49093e0f283730522001418282bd22ea16ec05a82db0002067c2de8173002200b4894824f062b0dd40a191a7062a2a221bad3c1062a26921b9c305057a16ec05a82db0b0e16f40b993e7072600441278373060a4f9c002917500020dd49f284d30266)) (q (ReplayFast.packedGroup 6 0x6a48b28db11bb2286c25d8f5d085e35740388cca80db0034543805d176a15ac0438efd022e268c0838bb0801b01b4006856b084d04ee002930680db003401780870ad63bf408b85b702750036006866d00ba021c0ad8bf316a605b40b587290f160cfc18586890a2e01b4a01415b819e15ac01780871dfa045c1c3828f027727044c2849d135d0036017805d02b61ca40b78bf316a62a8c0b6809700ba021c19490e11e2e545c19f837f161604ec084830b00d24ab46088bc50cee19e420e925d0d0e306c006416f805e05bc0bb817d03524c8c74f417da376151430c829506ae545c4ba8c9112a105de31c817682df18e4017816f02ef1c24386879b0ce619a430a866b00c215e40d489e71fe625d20b7c0cf06960ac40d4896082b71c143c88619237504961828f788027026c0628057016e004c9989255066a2de202ec05d024a014405e820c80bb000c092805100ba021c025808b017a053a092c05d0006021c093812502b6012c045899f175605b42d78641206641520adc12700ba04940ad93d1019e2a7c4de927117d1056e02e860d02b64f4406c415b84fe1f34382886e824b017403d827f0f9a1c143068125009621bc06c412580064f44045812500f504b632982ab195a1c348d3913c824b09fc3eb8731010e0e2208ec5ff107501761e18003010e017408e80e104fe1f343eb873102e604940458389025a39c41a08790825b247ca4c8252824b000c08e836501c2083208ec0870ca6026c2e5805d08fa024628985f50c06181c2a78547030a45242b8833a80bb172c04890a9010e503c7d88a5b078601740494091810e026c2fa8fa30d09021e3268087008618ac2fa85df0c060ffc9f6833b1a8a0c4a043c64d0ca2026c016809102a6010c1e193071486021c31f86230a26049481f8787019e047490585d314b2179c87041258c9a194402180870786026c5218091005a054c983863f2702049408b811d070e16a479982930ba62a5446a8a9c823b2aac5e6811d17c1049602183c3099a559a04dc003002102460b98042810f010c0b98043078619343288087005a290c5448baf01222692043c0030ca20044021862b0c46144c2e5807b1cde021c25281252ada0f441ca85f9012617840f9819a810f1944001807b00222a0c045863f0cb2445489587cd0e32433c56d8129142d010e328863f0086021c001801100f6056c02586590f9a1f5438287790f1e026c5418b91069604b428f8b9a82b71944043807b008600bc31f815b08aa405a04dc0870ca2000c04d801082b71944001801102b6026e192809b0069056e3288003002204b49e88bd4825318ac317812882a715542ad8bf8825b18ac316911d0cfa245a094d03d0cfe40ea04bcab117a62a8c8e8408d83762ac2043c08d010e025c093c5f5064a553c01a40978c9a00b43288a89134a070c31f80c7176a28740c5855b250616942de870913fa1a62043c08d0c9a00b402186510c7e18b40438035018e26440c585a50b7a025c1498127138626c44a989cd02de25dc229855b086242ac3b783f31376145ca494127824e2bb45148bd3097e087c193824904e209dc2f78dbe824f0a4c4c88453024e27c458587db2505049e22981c3024e283c52383b10ab639fc3d185a0824f0a4c0d288c6812f258c54a809714b100d619280570069025e55880c70ab6278c03f87032771021e04686510c9a026c04b89e312c62a9454a81a5010d026e328864d20da031a04bc64d0086001404b942b025a2efa04bc12d17b502363268651011a2aac5f68bcd28562eba046c08d012e19344d289b1138628e48e840978c9a00b40488a430c2e16ac0d485550c56025c229935f06de2ed42f6911c812f193401685ab0c564d7c5fe8bd2812321fc33684ee811b19343288963154a2a540d48087951217cc08d40438c9a39243288043017a01ec83788568087193463b8651010e0e8c016862b0c5a02340369443032e078c0a182db0086396c2068ae1035219ac56a887f021251c4521408d8c9a392432885c5011a16f4063818a811b199c3268c77005a00bc20681a90b564942043c64d1c92021c5f685bd0ca252b40c580b5074d021e025864d178e114c3288aa5005a15ac0468087092a125c43f81c303523e246328c7d190e10bc7e5408d8ad619343288aa5005a39241e2874b005e18fc043887f097e06a42d586690cda19ac51d821d0082076c06c40878c9a270a033c1fb0d19010e05a83248007000c05a804280cb10ec0944043810e02f404b808d038a000c028804309b201948ef858f06fe031412d8173160219546de87cd0e0a1d84849822f0121019600180c50006019404b8087008613640468b0100a2096c2a980bd038a05cc2b981f70caa36f43e6870527a202442f4839925b9010e043800300ca18ec0338391008612140c04067811a000c032863b012e026c03385830315026e0ac8002811b021c00180650c76025c181831d25be3b5420b8686810f0c94001406b9ec209fa033d00d202a0c6c40b4065800605cc0018325012e0234317800300ca0c0c76a955f0316080c010826d294e4f941b440658c7e014405e86550f9a1de4382800306b600bc328862b012e07146ac8fd103ee4f4404882590bd22e7ca1a8ade80671a2422086868007000c664808680070194093806b012e01ec0338033010e) (q (ReplayFast.packedGroup 6 0x27e051809f00f2023a051c09f204e023a04fc08f161e023c57b809f02b22f8204fc02d146617ac0d58f5904a21c22047c09f011e028c0578a9d17c22e8414980b117b601040ee8387228102c60478ba1019e2a7414980b101d628cc2f581ab055e1c243cd9087005903ae0478a9d060e0a24a19870924ee181c4138be6816350dc04c85b7137502be051809f00f62a645cd85090526033c90193d105d212945058bd48147000c04f808f17c22c640478a33153a17ac4dd80a189de00b204fc003016a0d6c04780b502e6049c5f38177005a156c0aa408fa1fa133c073808f00c202745dc942b1531027678f80e71735023e78f802f2596026454b804b02ea2eda033c0e71531014e0738bb8807b017401e86510c1a0cb492a832b2a1237842fd8005217e14c201ec05d006e01ec008886714ca00f41798d8f13ba257413a8039153e2e041ec403d800e017428a903f036d00ee2b38021002e55ac22b83088073130c5ad85670042005c289956d02f20e542fc8067012500de1598011295e017415980110ca6363ca9c80c90b86001c28a867b295e21b46c290d90c624f8488d402982424152003c0eb006e001c078810501f200a401c83e707da30f401e803b188232d46548cbb0162051a01ec037020a03e40788029000e00e41f38c3d01fe19d42a5819b0c7232dc6218bc68073023c01480370cee03e408280f10cea0ddc65e8c45137e3302014c0370cee00f431d81b70072400c07c80290b6a03c405190ed01fe02bc00386230c520b3c1688052807b001c014803d07de182a01ec09d000e066c31d86390c7a023c01e809f07ce0f8c6398cab08f232e204fc09d007a027c3ba403d811e066c04e94c50192001c01b80290c7619dc31c8c71197a0f9c1f68cb5195e32a453782430476028c07f80f104ce317462081410162051c65d82cf1a0200f204fc0c9000e00dc33a80ff01e2061c7cd8c48811f1694047409d806e027401dc1050075027625280370cea03e460e8947022d001e014867718ae0f746cd803701f2041404e819b0142001c04f8c611899001e0148c1d1846085400340a1813218e431e8a1d145630b42548a28813b03fc01b405380a600dc0788105005219dc31c91a5194e05ea01dc0f9185900de014809d0076182c1f68c9707de32741f38c99193600a464986750cee18e431e803718a60d7c29d804b08f212ac0748c3b18ee058424b8273165900ee01d90b9193100ee64d809900760f1c64b403b8cea18ec31e803b075e0db46cd841a813b00a433a860b026e0fbc04e8c991f8e04042a6409d8052182c09b83ef0132324c64d80a10a6619d431d863d009a10941e38c97020200ec1d7854d18a60db4225841b0ea63f2404e8c94826f326c014860b0cea154464e814d026e32620a6c84107ce325c1e98098826f00a464d860b079a00dc04c40eb8052181a04fc63b0c7218f40a6408f8c1600a601480ab030100a601486751f2900a6075808f0cea18ec1f78c8b005206dc04f813701d6023c300862306921a1a09bc63b0c7a064464e807b10ad027e1698c9d022e31a201ecc4118ba32d46408ca5195e30b415a809f04aa109401e40f790ae1032075c0eb04ba03da075c0eb01ef00a42e440eb8c4618a412f8029059205f201bc0eb07ce0fbc07b8c3b1932327424b8036822f18ec31c863d18ee31240d488571799023e055819b022e06c40cd81370c7618e401481b714de31b40d9808f02e218e401694ad182d06ce311839a8363066c09b863914ee045c01493d71fb23e2c644802c822f00a408b419b8c7a01720b8c67705a606441438281063e05c41ac4137826e066c33a800f0fca105209bc63d00ba19d431d86230c5219dc31c81b100520a3464581b7270229bc998890907362ab430186891d5231ac12b93e5186e318c15a8136836306c4053800f0cea106a0d8cc3314ee188c049825f04c21a1a0cdc08f010a2e1a0c8c63b0c7206dc12241818cea1d420bec63905b618ec31e81b718d2053602e8a6e815b02b40bf41178c7618e4563410381f604046cd86be8133026407381168133053408b80c50206026404d414d822e015c226805d020504fe196925d14b619441c04103827e045c0a68319020504fe09f81038206045a0bbc30302e60d6c18e8087057e062a081c14d02b6283c0818b7702e62dfc27f8a7b024e0d6c0168b8b16c20a4c89c415b83ca031a0a6c14d141e056c08b816f824e031a0adc14d141e2b4c0818b77022e05cc05a8b7f1636043c0b694390616049c05b9254829b08240818b77029a29ec08b817316fe13fc093835b005a2e2c043819116c10536104813f818a045a081c005029a29ec08b81030e060d2ca19929b01924a445b0410395a6045c09f826506b62e2c0168b610206156c03f414d822e031409fc8d30132143c08b8057018e04fc3288a8d1fda2de204cc127022d01b6006806d0ad6026408b814d21fa12941c3802f02b616942db9105096e25820add0fd094a0e1c1628cd109be25d40cf882913cd05362b58117070e01745f991b5139a0a8c668409980ba02645f9806d00ba2a8c5e987bb02350266965800c80db003402e8bb505b230bc0368a87134605345d8406d80ba2ed416c88e9010e0c8c04c400d8ad60174043800d0096022c5da816d00da0b5c1d69581172a3b4c4d18bb10762) (ReplayFast.packedGroup 6 0x21c0198148820f154c5c24083899e020a06eccf70afe33d2041ce8701fe4522032c46300ca37941e48de880cb0f341e98de2802b005c00a801900820a9c237805a802300440328b2f12fa041c52f80dd0242044c59994eb156e00140414113820e297c032897d01ba2cbc0d4860d21b22adc1378122820f25f40328b2f002219340898107025901960738011966a050400880e104fe1f343828147165e39ec09b836300ca3d6209bc147165e2cd40a0801104fe1f3459985e7026d051e0a38b350282004413f87cd0e0a13640cf82b1019209ec1ad4137826e25f20a3c05d1669050659a813f806e017209bc79700b2044a09ac037013104b677e809882432cbc0d4811301ba048459a8cd9052a0a4c55b8a5f04fe1f3473d809d13e904860908113165e04b409a808b098204dc064917108a221fc7448a5e826f2cbc09a808b035200dc09b85e70bd62ccc23489f4826f0264597811325b64d1209ac113025a115443f941714bd04b63348121878600a2032c1a912f9001e00380648237001c09f4117800e3bc2080c00703c103c600382a08013001c00440eb800e336a074c0071ab50396003895681b3001c56640d7800e105a069c007257d034600393b48167001c7e740b1800e3f92057c0071e4102a600390c68147001c737408f800e3a9a033c0071d39016e0038636806f237469780070a2a0e7c9ff80d72a8203240338053236200a402d85631d4e00dc80e808f014629643258aec8147043c0518a95154a29ac28c816d0269028e3258ef51669023e00391b10052014c0339541019214541cf93ff01ae158c753805b006e023c263848708a219a40548a590146482a054d1b10052014c03395410192035c1cf856300b600dc0478515098e121c2288295055a1c0ca1180a38aaa00b2047ccc31a4e2c1201bc07b006e2e045298a9f151e12bc6924067873e11b2029c4c708ce014c28a839f098e121c318954101a60344a8285f508ad0186003867a80bf001c847405b90da3d3c9a09541073e145420a83ff10da131c24386312a0a18b431a807101f203a44a582ca80a70e949094041802e00642b4401180ba00441ad80110ca6031c02b84c4802301ec0018011006e2992008c00300ba0044020886700720264001801100822a7c25c8b810cb21f5c39887d50f1e2a7c25c8ecc8083000c01b40358bd606e2014c02902e6016c054803517c226d4a0b84cf00ce0a4c5ee81c30c9201043268f87281e0f142d8805f078228b4029846907624d445ef8e090ab616843d187a90f7e1a8c15d4035815200d403089ba806b00d40548061005a13bc54e804100c202a44888029217e16dc0548787073a2e8202dc035015200a40478b3f282e29840b98b39167613bc4bf40358052023c01a805b282e133c05180af0bd62ce454c9149136a05a41d040af806a028c02d80611459028e01a80e700b702a40148a330bd6028a01ac029013a02a401480af12222bdc14a803517c2179c5f38bbf00b600b432385550cda026406f85a9076217b4722875d28f2290a057c207005102a602e80a900f600a42618366815300a40b9802901d6241c85f403b800e40fc73795672292391401d40a382e62f8204fc007207d00d60b98029806a00a4073809f17aa05b40518a990526039c3268041136a0e845168bdd0c9216c40e18eff06160c347749031016217b45ef83052a521e8c38294332ac22e6a051c0e717aa3a244da8b9b00a6033c08d943f034a02c40d08a2c813f018401440358052039c0478061167100a60478029166e2cfc01a8127167203ac13f87cd0e0a027c55c82f71eb100d604793d10116004459e930500a209fc3e69393035e179c4fb8b3900ae039486d80b3033e0b02014c03517b600a4009808f002209fc3e587cd17b21f445ea803d0bce069c2ab80a301b100a601a8bdb0fa2023c02d8099024e17d45ea80eb007a16cc13f8de101b21f3418587050e3200a202dc3c5008100d602d812700b602a401a8af7203a023c9838be7001628cc2f480f080b702a480e808f17c202bc9838be70bce052c404824b02022e84067805a820302a404780af260e2f845f385e7203a052c01a8af724523892057c0a917c200d457b80af20da28ca057c0a9203a023c2f580af01e34f340a540af835617ac30c804105561c24016879b268902a601a80a9015e027c075827f0fae1cc43ea878f21ea2b8a057c127015300d40478011015202bc00580c481cb002c2858ec0815f023c008827f0f9a2bd49e881af15ae0e0c4f440a9811e004413f87cd006a027c0e28af50a4e2bc204fc08f007900d614a809f033e3d64385878f006a40740b690df0e0e0104185830d153a194492a90310a2e2f9c29f85e70bd212940ee8be10daa28ca01acf590e1a1f5c16e808f04fe004401a80ea813f0a5404780e51eb21c343eb809f04fe00440758cc71c5e02bc096409f81ca0a5480e80a902da437c5f087070bce0c2c1868be7013e40c2072c0e5077e02a616e802d024e2f9c2ad815506b602a486d40e581ca02bc02e40e581d6039425c804081d7023c01b807b153102be7179545293e53ba051c37f09d9027e3288a9c813b001c97c408f811e000c04f408f80c2023c36c90fd094a028c78f92cb013202bc04e80531fee02c60738af0815f012c06c80e729822f52051d417011d)))) (q (q (ReplayFast.packedGroup 6 0x43c014844922da1a0c1eb4039800619445e992550d0e00b428b85ed007212b409a403980062f4c3238507006214fc3c680370f4a02641b090ba8007000c329805d024e036a009d29b1eb20daa008d55107d21b6a001c0130136194402e8003007a00442888a5b003b503c1e180610b961bf418480710a8d00460098011007201743298beb178200dc04c801d17d100e6009805d007202f404d827f0f9a1de400180510022194c854803d009a22bc55e8b2f286a00a401b8449009201ae4a583db01250136328814e803b170c44a801c80930a2c8f5403980ba0d6c02e80030a2a00e2008c05d002248a403e401181ee04fc04c807b04fe1f2c3b587cd0f5a1c143cb80e100fa0824035850f002219c42ac8bef035a023c449837f019602a483282b7244602f406483f3055a184c14c81d10092013425188808153032c047807b04fe1f343d680110ce201f40708bef0f2e224c1bf813f01324adc0d685590e0a0824017887b297a02a2065c08f00f609fc3e680e10f2e224c1bf806b0e0a3d6c064906500b9023e008807b04fe1f34a73866f01ee037c03d827f0f9a1c140478f5b019203843cb80110ce201ac32880ce811f03dc09f80990ad6194c5758b0703460442008c0cb011e01ac07b807b04fe1f3438280e100fa02f4575820d1eb23d6c5ca81a9019232fc008884d01b1032e03d827f24b21f32047c08f00f609fc3e68761027e02648f284b100d603dc3cb80e10cda3cc46a886510192033a047c13f013212c403580f700f609fc3e680e10ad6042c3c885e7011e2b0432883c3029e032a085c07b04fe1f34102807b04fe1f343828f59035204fc04c84b100d603dc04789850786036632880e1029e2702047c50f011e01f2035c0f7027e026403d827f0f9a1c143e58029038a01ac7ac8113021603642b692c0821701ac07b81c500ba01ec13f87cd0e0a03dc05e8f59035203844d788050bce42fc37589a880d700a4281810b0bce03dc0e2806a821701ec13f87cd021603246c081a901ee25d2085c10b035203dc0e2811312ea179c03541138a0600a2035c06b00f5042e03d80e104fe1f3407b805d017a1c143cb91232912226c1bf91550c5a42fc0018535029e2b02083cd9b020e107c6cd86791c8e4fc40559090820f1ba46cd8e83069d03de09f856b0699037e0b589a281b717d401b80de80fb000c03e40d98c863c4a067c4651eee4194893896b06fe0a7c083857680fb017403e8f1481533fd436d407d8ad600f203bc15721823b1201dc0991c1e0b7a01cc03d00bd00c603e83c3005200c406d8b05175e033c0438513125a22e425284cd220601dc3af925d053a3b8c28b82ef01b100c603e83c3005224b45e68459007200ec58283c30052043c5fc850300622d348908a41076a05a438b8d2728722aac054830b1442495201dc07d0786144c261892d16b600c401d407d80622fb407b8cc314d2042c01b809900fa12b45e6407d88ca143c0188b4d00c200141168309160a233403e80a92a1e23bc1b886a7155501f67ad807d0e15042e5f68baf019e00145e6943f160903de014803117da330c0858baf019e2f3407b8efb13dd0436090821b23c1042e0858029179a014c04c866900622fb45a68519095a048ca74410b805200c45f68b05198654845d7803701322f342568a4b2869036e5d7807f810e1082018c07f19922aac0188a41138e280c0db8bcd05264af4381870f0bea192c016819703863bbc25f8c651b8e0c2c818862b0bbe003c6e1849b0b324bb203fc03117f24e045e68113160a0f3c01686470ab60a545208929138e4af410f8249064e1c24381827104ee17bc085810f0f62508c1a285d508b652ea018c08f051200c418e809d21aa143c7208087132900c693b807915562c14047892d17f22f34016855b00622ebc043807f01b61c0c9374031979a1434288802917da146401840db9f66078c9e782950cd6519407481ef08a24d9c38d82e106163e0c3438689014a063a018c4d5179a1164086812d17da2f343b680db013200c41d9911f006e03da096c4d5179a04348e38bed0cd21dec7b9810905260a545558b0518224e043e14031979a191c8e38bed12521d8c3b680db013200dc5d780f713de3adc22e8031052e0d72086cbcd0c8e11640a98bed0cd21edc3de90ab0ef61e343b38099006e03dc28f89ee819b19a422c81e70c8e3b62054c671125a03240678baf01522fb4261884d0a222f34014809f160a043c2a4851703ce1e0439084a1217e2aaa054c0cf175e033406482090ce224a40b680a90e061c2c3828ee30d961e3c394833f0686092c0968029179a146472e8f73026e1504211810d06a504de256851e825b19c44949069094a131c5e6853f0a86026428b851d0a36111418740a9825a00140678baf019241a4252816d0ce22c1414a8f59033e02a43c9853f0a2e45b40848d332872434455540a9960a143423287310d9a1c8419f834306160c341378aab0ca204dc11e81e3015237841738ca122d104de286867100d2412c27c412d82da00a40968b05021e3d640cf8bcd286a146422c8781124e1cc439080690686540c817412d860a033cab08bae82472fb43388e41006e330c04c8bcd0a321164256853f0f1a1db4786802c824319c410c91d50d8e1b2c767872f0562085c1a1411386060c740028e410146) (q (ReplayFast.packedGroup 6 0x153c2a340698786012c266803e80570f0c025803f0122020c0b98031001a155c21486070f4617b401686470b3a0ec404c83e90db6046c69c4011810605cc018804b001a00440d585e724124a341bf87091d161e6c3798069224608942d2939a802300440418173006206ac05185cb0a26012c00683c30056021ca07854f0dfa151c053860b026e16949ab402b8786012c261803e8023020c0b980310356028c2e583c3009600fc048800d0ca242a452d940f01261bf403780a70c16181c2d285ed21ba11d414883f30db6004401580b2813b035c343409181060ed47d1801d1dca022e04386888097022c2fa8173006e180c6468d450106012a045cd450106021c025d40f0121011e0db811b05b6377a01fd2cd1f46559a001d2290096000c013c3050016346c0029179085e06341d2802700e6011a001c04b001a002c01885e7060a346c0018013000a00a4334809d007e007411d824104de01a404582db01420a94a5f8305062202b40608fd681430c1417f88d1213e48147eb9330811700bc185829d05fe19cc73e81090d9a037c09c404b85e60c14001803f013a071c182906f000a21441fe82fe800700fc00180311d76002a001c099000a00a404e830b00260294006802d0b521554050804b05e6067c2bd879d0ece4d6c001844e8097004c025808b02da0cfc39484db0069028618585a90aaa02841c385750096022c0b6870705260cb405e40a18ad619a401787c31af21d8c1c380a10095029604e830b0b8a029201fc1f9001a002c01885e7007d02b61988043073500fe00981f9001600c401f84eb001a199c0fa809d003a0c2c19682db039600040a081251b5a20240d48048814b001401480db00260034333800b245200c42f387c31d9e1d8c050804b00060e1c92640a180624d6c404808a807f07e400681e3013a002c01885e70aae001406d92a1183d00760ab801d007e004c04e80ac807f007414581570026429c328803f02e63ec4a078031001a24d43e4807b00ef53ac050403f8026055c056801d8c16015c018801302ae00fc03b860b0b4a007486c83330c0e00340bf8f5d0bda1a0c052811f047a391c0f18385083d047e0cf8f3908ea08fca4783f31aae1bf200cc0170032218c7f44077866e17f4303403f803a055c00983051a062c4c0bf8f5d014a01dc11f9569033e078c006800b0062155c2f38667007e493c60f85a51e0100fe914802e803b004c0ab803f0c0e436433f811f003900fe08f809e8027004c14480b523d5004e00992770019004e05a8031060e0a2430586070b4a17b4009909902960c42009d0450512181c01b8d6928123e0c0098267031e021c6a34013816a00c418382890c1616946b494090906406c38480371f6608fc0cf803f085e486c16980128297078c0eb400380065322018c003006105260018194828f000c0a9408d800602320a0c003059904560018114827f000c0ae413b8006088209bc0030be504ce0018132826b000c2c9412d8006167a095c0030331049600183ea8247000c1ea4121800628aa022c003008900b6001802c8237000c537411380063852088c00313f904360018a488217000c54940fd8006290a07bc00304d503c600191a081c3000c9c040df800607aa06dc003203903660018872819f000c47f40cb800622da064c003152902f60018a888153000c4e140a18006206a04dc0031439025e0018a3a811f000c424407f80062a9203ec00314b101ee001889e80eb000c4f1405d800625da02cc0031451014600189b0809b000c4a940498006261a01cc00312c500d600189a4801b000c01a800d16a600e405a80fc8073000c024803917e6025c5da4049800600d4006815916a500e60b98035800600c40068b53139a0a8c01a8bf3007227849c04039800600345a9893b00722c2c03a80a1156100e60018048806b000c4e682a3006200345a9853300da00d401c8b0b00933d64384879b00b200b201cc003001a39045a9403580062c649c0400d800600d45f9816d00720034016803d148e03140189165139900f6328832d24aa0cac14e83051db6002c04f8ec703fa03c408c403580720034196829d0ca20f0c092800300720034196802d02e600c432893951bc217b45e9893b148e046c0c9867913020262006c00300722ac401a8bb5154650cc3858767001a2fcc1e18029220612941e1809d2acd0036001803515462a6c01c816d001a291c09d810c801b000c01a83390a660034018815b007100d60018ab1007200f45f98aa92452000c1498a4706b600c402480350a1a4c1a024c003052600c49c0803503564a7430a93070e121c2c232879b0d961e3c2be837f20ca41dc0648b16807b000c288803902e600f404f9380807b000c558817300620f0c0148503260e19cc3868a268073000c01c803d02e62fca01ec003161600f45da8aa3287e2f4a01ec003132200e401e8383148d00f6001816d0a0e0824086835b154500e60018b0b052a264419c80310072291c0d5803d155200d201ec00316163d643818ee3078600a4087822306021a9c0e4403980062c2c01c8bf304f2000c1e1802900fe2ed201cc00317a600e40018031067214cc006816d16162ac40958d33067e0424087872f005200dc3c7916d0132145c25694028073000c01883390a6600340b68b0b127600e418594390212) (ReplayFast.packedGroup 6 0x2c2d2803b07ae01c42f6841f0d26106a00cc0450016015c00a80310bce00b433385a50022036c00c837f29a500660058057002200f42d280150062011406d9253033e006430085ed2152170c01b81011b12408c11d40198022005402280db0052002c02b8031007a01e42d280110c0e09bc0264015809e00f4744800b0b82015c00f80551fda005401d90b707ae01c400c8ccb026202ca02ac00b1d12170402b801f0fd20b5c85480eb01c6015403882370da5015620d93130df9013e01e8e890016170485480570cf2045c0808107009319e42098c6f0481011601e800b00ae004400680451d1201b2022c00d16062fac7448bad1fee2f2a012c0110a61002e30594af004a00a4005800704de011407380c5016e02d4998802d001a0a2c92a855b0616252c065807b019e0cf422c864728461c9a022d4af008a002c0038651002201e41378025256a00a40168031001a036c2f3804d0b560122026c5e70cd23a7c024c049015206d402e4045aa1a00c4005802500520044006811b01b6494c018802d0b5607540878044807719447f690a900d500be0068031011e00bc03d402b811201ec00680770061009600580070ca2182c7738fed004a14bc07a40258c16002c00390a90ca23fb47739255066a317a00ac28b0ca23fb44a583db1269002e00a809f002e180c30585fb126a0cc4005850d0a5e022a005c011002a005c30185fb0c1624d40d08331051617b4a57800b060a5064012808700de01a40338291028a198417e800d03c6013a012d229002b52bc008805500ea18b4021864d06b600b40068031002a00ec2638025013216a408280f301f6123401586030c1619fc37694aa8077004403a8043295e0b9433e8602804b01d4326801106fe00b4021835b006202642d494af001a199c07080db29a50056a57805500ea1934008804306b600547bd86030c1617ec62f802506063cd2012c0750cfe17b402694af0022010c1ad864d01c200c4006862f10d60be401281e326c21ebc3cc803b06fe046c07b403b87e200ea026c01100ea010c317862d295e327c0269077091619e446c8603004a32ca03ad3952662182c03a93e31e6a317a03ac60b295e0c7476a92df051a53f40a2406f80d24f9447240698d0a1a2419888e480cf084c16d40558ca20cb401994af24ba0caca8483ba80a30034027c0290cd200b40188147087a03f48e29360809b18b42438042806b046473580c30099007608d9252802f351400583051a350056044802d001a00c404780d90ab6060a003c0072a1a0072003c01d0c9a0044003801701ce013c01a80152002170402a404f803a132400e864d002e004402791a91d5640b40038cd51026019c7d44035800e005c00e864d002200d2027c01d0c9a013c0038cd5212e40b4028881300cf302428a93ff1a0a107c1848b5b0a5208c48444051809e3ea400e864d000e425c8168812809f132400e4007803a43f4264801d009e170400380852626204c3fa4007803a19341a8804f21fa19742e0801701ce06242fa80070c0202fc09e94090836105403780d1075d013e617801c809b3b2402d4039815e074a00bc04d0c0e0074326850f1f2a01441bd80810c1643f432e803901ce06dc7c38017045a013c06984f50d0602e2027c04f04c5014601c8309022d01362878f95003a19347f68539009a18040c48378809b0074287864d022e00e433080b1061100e600e92ef003a143c919864d002e08b47f680e71f2a00e47c385fd009a014404987d900e2106c20f823d183645e403393ba80a3143c04082c70a5e13d47cf823d00e6098a026c64d0c02197c08286608073007481b860705060de200bc22d003a19340748465037e519400b846b01ce143c08b82290462478c105403592b6438ca9f402f83563d6438487030f623d3414a81de805713f42d480c9112e145405e401d9f1200ac0b78011003a00b4015801305b600040a08125006200bc2d28039006a04ec0284039838601f405e94eb2a420232017c02b00260b6c016812d002200040a0801d010e00c401794af0c164cc400681850bce36dc2d58038803b0044015801305b600040a0802d0a2a00dcab090f70132044c08a81c302920ec402e8049007e36c4186853d0b860074711402b805a004401583250bea06dc08d804d0c56010c2ef80371d3614f42e18ded1b8a166c6f8404d9a8a17d4a9f903102ca436412f90a7023a0622015c02d001a156c026803706b614f4018811b01c233b4015404d805a156c008802f010e01a402e819d009901a6043801100d2025c03a809b0242474402c4069805a156c0d285e900d201f412486f10bda0d52034c02d0c924a0c27787090e0600c43d3870f03163bbc2d2830b1a424d32025c087005a00d405e81c31da604442698e491c1100fe09380c7031616f401682db007e04fc024403f834a050c03a40398026004402e8039009204d4a87402b80563d6402e402ba6be3d6403e40118122020c0b98031002200ac01685ab009900ae04880830022016405185cb0a2605cc018804b001a155c1e1802b0c16180c2f685fb005a0ae437e86470f46029c2ce88e5076214ac2a78099230a021a015c3c300520244041801100b2012c01f84a5001a05cc018802b00d20dfc449879d0ece454c261809a80d301a42e5851302e63a2c0538c8d281e))) (q (ReplayFast.packedGroup 5 0x10a00ccf4f01fe03e476b401580320054001800b00223aac01085c108864dac32e900901323d3c07c8e811dad009674080648043004c00482da803300540148009000e000c0088019024e17d4818819703d20934774862d0c56010c33c81ff005a177c0de83f3087214c40b1802100a60262010c0310aaa008466f807f025e032200cc00300161694008801900861934011c35b0045006600a8009000e002c343913f0032020401380250b7a0f2a013c00b0b82040c74340258006002c2d280110047003406d801e804300c409581ab0526025c8558058803300cc01240158052004c00480070006002c03192051d8e057c08c80ed0042008c15280191d32005401393950d0e00d401c805b04062394073803f0b0602540068ddb1bae355466f8dc91ada0fd4694402780320024003815f02320a9401080ed1d8e000c0058011008619f4871820305f219e43038ff90919006600885f5206218ac7f04015802e057c01a867d0029005e009800901ce0b6a00ac00900263ba416d4013802200240038e5b00063b5418e8303000a5584043809d25bd0026001800b018a009c015860100120c8c2e190fd05aa03bc00a40098016006403080270006031418485c324ba0a74196800b004e004c00180c52152194400b865d0ba230a47638008805700640018de123020cb402f40278026000c062800b0b4a00442e0802d001a00c408d80271bc24604929830b021603c418b810c804f002c00180c50b82046c0188013001a006432885a50bda01843d581e3004e0c24196925d178a0cac0028034804f004c00585c10006031400c80610c021944181802f0fb900660098003018a002c2d284fd00321704006801f803a00c200cc679022e002c00180c50b8619440098679003219747b2895f0205006600180c50016005e3288f090b850056854800b0cba1482009c003215219442fa8d450c1a40c4a9f820102ca10e404980ab21b1000e00180132a7e40c40b285f50016004411690d90a620ffc2f1822b1ff21062009c6510252001a001c00b00ae169400880150c5e1944021864d000e000c016800d002600c40a38305013e3b6c7b5949109fa042472f8029022a0b6c0008125026605047b980cd232e1dec15487992245005600a8007002e027c182800b00ae0044002956100321a1c3428331000600d42e08607004e0cc476985312626007c756822b08321cec059804101c9007e18282f100920904039837c8033002c02b8015000e0c14ab08005002e027c2f68601004e08eca9a831103c6104c039841100de0df41488ed30b82014200ac045002a00647f6800b00ae00c401e802b0a1e) (q (ReplayFast.packedGroup 4 0x170404c80e70012001c00a83310616000c0098011001a316c4fc820f0a0e0cfc397878f0a7e150425283cd07a6198c221800f0036046400b8f4f003b03e406e40178002193400480130d0a001c00a833100223d74298400f81fe36e2006c0010c9a002c2e08ed300021934342800b0b82000c07381b700123e1c6ef865d0132002c0088eab004900060048007002a0cbc009800300160004341800f003a049c28585bd002e42c40e6800d007e456c9cf401d8016170c00a80010d0600b400480130006002c13483e7008d003e00a80010d0600b400980090006002c007801d07c209a4023401d802a000400586830b86003e01680130012002c2de80170b0e09a4794803f1bbd000600880db002a0c2c014866900260024001800b003a0dfc007812706b616f400b85810b0e0034134804b010e02ec01f800108aa35540a0812301be17a41b8400f803a0dfc00880db00161694018800f1d420032007c02d0026002400185f5001d0076008802d00260024001801d0d0a010c1ad801f001f065c607800f008d007600480070bea059c2fa80150cfe17ec0168009000e0cc400e803128da005c09690290a8d0076006801101b615ac001800b0b4a007200fc00d0022036c001800b0b4a0d6c00f40158006002c2d28011002a3ebc34491a90046) (ReplayFast.packedGroup 3 0x48007000a0034005800101ce005418580130012000c2d28011001e005c5538a3d07522d2200bc01100161694001800101ce00340078015061600240d4801707f228dc4ef816d2561005e001801300020024008800b0b4a039c006800f000e005419785c914ce4d7c86c8b4e801f00a43348151129e03544e2400d801600042e0864d1da6000432680e70012001c00a8331001a17d401a800b0b82003c32e8102801f000432680e70012001c00a8331001a17d401a800b0b82026400186630032000432680090cc6039c0038015066200342fa80350016170404c80031e9e464c00e400d8002193434285170016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38237 : (runProg 6 (evenMask 217) (s38237,get4 s38237 0) p38237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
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
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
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
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h68 h76 h78 h84 h90 h102 h104 h107 h115 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38237 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4151 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1070,Z5248,Z1070,Z1070⟩,⟨(R u102 Z1902 102),Z6034,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u120 Z2911 120),(R Z7593 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4385 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,Z5466,Z1210,Z1210⟩,⟨(R Z2161 u58 58),Z6434,(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u76 (R u68 Z590 68) 76),Z4623,(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R Z1499 u125 125),(R Z5572 u115 115),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2354 62),(R Z6936 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3551⟩,⟨⟨Z811,(R Z5121 u84 84),Z811,Z811⟩,⟨Z1714,(R Z5693 u115 115),Z1714,Z1714⟩,⟨Z2589,Z7300,Z2589,Z2589⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4199,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1100 u30 30),(R Z5278 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1977,Z6122,Z1977,Z1977⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7737 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),Z4423,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R Z5489 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,(R Z6562 u28 28),Z2212,Z2212⟩,Z3337⟩,⟨⟨(R u14 Z653 14),(R Z4675 u115 115),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1585,Z5610,Z1585,Z1585⟩,⟨(R Z2426 u63 63),Z7007,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3596⟩,⟨⟨(R u26 Z866 26),(R (R Z5152 u84 84) u115 115),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u102 Z1750 102),Z5766,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2637,(R Z7356 u28 28),Z2637,Z2637⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4236 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1127 u118 118),Z5301,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2023 71),Z6218,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z7798 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4481,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,Z5517,Z1375,Z1375⟩,⟨Z2280,Z6702,Z2280,Z2280⟩,Z3430⟩,⟨⟨(R u7 Z710 7),(R Z5060 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5632,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2478 u64 64),Z7070,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3645⟩,⟨⟨Z917,(R Z5174 u84 84),Z917,Z917⟩,⟨(R (R (R Z1816 u67 67) u107 107) u115 115),(R Z5796 u107 107),(R (R (R Z1816 u67 67) u107 107) u115 115),(R (R (R Z1816 u67 67) u107 107) u115 115)⟩,⟨(R u120 Z2709 120),(R Z7491 u28 28),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4343,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z5435,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),Z6342,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3119 u128 128)⟩,⟨⟨(R u76 Z522 76),Z4567,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1469 u30 30),Z5549,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2319,Z6899,Z2319,Z2319⟩,Z3509⟩,⟨⟨(R u71 Z748 71),(R Z5098 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z5670,Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z7112,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3708⟩,⟨⟨(R (R Z996 u4 4) u28 28),Z5218,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1847,Z5826,Z1847,Z1847⟩,⟨(R (R Z2767 u118 118) u125 125),Z7537,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4160 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,Z5252,Z1076,Z1076⟩,⟨Z1914,Z6050,Z1914,Z1914⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z7614,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4392,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1223 120),Z5471,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2185,Z6446,Z2185,Z2185⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z599,(R Z4631 u115 115),Z599,Z599⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5579 u115 115),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6941 u104 104),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3568⟩,⟨⟨(R u1 Z825 1),(R Z5128 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1727,(R Z5700 u115 115),Z1727,Z1727⟩,⟨(R Z2607 u118 118),Z7307,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3758⟩⟩,⟨⟨⟨Z35,Z4208,Z35,Z35⟩,⟨Z1104,(R Z5283 u107 107),Z1104,Z1104⟩,⟨(R u7 Z1987 7),Z6142,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),(R Z7750 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4439,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u26 Z1296 26),Z5495,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2244,Z6614,Z2244,Z2244⟩,Z3373⟩,⟨⟨(R u14 Z659 14),Z4685,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1590,Z5615,Z1590,Z1590⟩,⟨(R u127 Z2435 127),Z7054,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3615⟩,⟨⟨(R u26 Z879 26),(R (R Z5158 u84 84) u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u102 Z1756 102),Z5772,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2669,Z7366,Z2669,Z2669⟩,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4248,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z5418,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6254 u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3033 57),(R Z7809 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,Z4489,Z440,Z440⟩,⟨Z1389,Z5524,Z1389,Z1389⟩,⟨(R u76 Z2284 76),Z6887,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3455⟩,⟨⟨(R u7 Z719 7),(R Z5065 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,(R Z5638 u115 115),Z1637,Z1637⟩,⟨(R (R Z2501 u104 104) u128 128),Z7075,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3656⟩,⟨⟨Z943,(R (R Z5183 u84 84) u115 115),Z943,Z943⟩,⟨Z1820,(R (R Z5802 u107 107) u115 115),Z1820,Z1820⟩,⟨Z2725,(R Z7502 u28 28),Z2725,Z2725⟩,Z3854⟩⟩,⟨⟨⟨Z247,(R Z4351 u115 115),Z247,Z247⟩,⟨(R u71 Z1172 71),Z5439,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),(R Z6362 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z4576,(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨Z1474,(R (R Z5554 u107 107) u115 115),Z1474,Z1474⟩,⟨Z2325,Z6919,Z2325,Z2325⟩,Z3521⟩,⟨⟨Z758,(R Z5105 u84 84),Z758,Z758⟩,⟨(R u1 Z1672 1),(R (R Z5675 u107 107) u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2556 u115 115),Z7174,(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z3715⟩,⟨⟨Z1041,Z5227,Z1041,Z1041⟩,⟨Z1858,(R Z5838 u115 115),Z1858,Z1858⟩,⟨(R u62 Z2781 62),(R Z7547 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4171 u84 84) u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1083,(R Z5268 u107 107),Z1083,Z1083⟩,⟨(R u102 Z1959 102),(R Z6082 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u57 Z2940 57),(R Z7650 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4399,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R (R Z5476 u107 107) u115 115),Z1235,Z1235⟩,⟨Z2193,Z6490,Z2193,Z2193⟩,Z3319⟩,⟨⟨Z638,Z4644,Z638,Z638⟩,⟨Z1559,Z5590,Z1559,Z1559⟩,⟨(R u126 Z2386 126),Z6950,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3574⟩,⟨⟨(R u65 Z847 65),(R Z5132 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1737 u38 38),(R Z5755 u107 107),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2612 u118 118),Z7311,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4220 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1110,Z5288,Z1110,Z1110⟩,⟨(R u7 Z1995 7),Z6162,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R Z7757 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4451 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5504,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2250,Z6642,Z2250,Z2250⟩,Z3385⟩,⟨⟨(R u14 Z667 14),(R Z4696 u115 115),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u127 Z1595 127),(R (R Z5620 u107 107) u115 115),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2449 u107 107),Z7059,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3619⟩,⟨⟨Z897,(R (R Z5163 u84 84) u107 107),Z897,Z897⟩,⟨Z1773,(R Z5779 u115 115),Z1773,Z1773⟩,⟨Z2676,(R Z7446 u28 28),Z2676,Z2676⟩,Z3806⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z4324,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R u7 Z1143 7),Z5424,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z6302,Z2083,Z2083⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7823 u104 104),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u76 Z470 76),Z4500,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1393,Z5528,Z1393,Z1393⟩,⟨(R u76 Z2288 76),(R Z6891 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3472⟩,⟨⟨(R u7 Z725 7),(R Z5069 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1644,(R Z5645 u115 115),Z1644,Z1644⟩,⟨(R (R Z2506 u104 104) u128 128),Z7080,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3665⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u115 115),Z5209,(R (R (R Z968 u67 67) u84 84) u115 115),(R (R (R Z968 u67 67) u84 84) u115 115)⟩,⟨Z1826,(R (R Z5809 u107 107) u115 115),Z1826,Z1826⟩,⟨Z2741,Z7515,Z2741,Z2741⟩,Z3861⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4363,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1183,Z5446,Z1183,Z1183⟩,⟨Z2136,Z6386,Z2136,Z2136⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z4595 u107 107),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨Z1484,Z5560,Z1484,Z1484⟩,⟨Z2336,Z6923,Z2336,Z2336⟩,Z3530⟩,⟨⟨(R u76 Z790 76),(R Z5109 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1695 65),Z5681,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2572,(R Z7228 u28 28),Z2572,Z2572⟩,Z3725⟩,⟨⟨Z1051,Z5233,Z1051,Z1051⟩,⟨(R Z1865 u104 104),(R Z5845 u115 115),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2838,Z7566,Z2838,Z2838⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4183 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1092,(R Z5272 u115 115),Z1092,Z1092⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6106,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u57 Z2944 57),(R Z7693 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4407,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5482,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2202,(R Z6542 u28 28),Z2202,Z2202⟩,Z3325⟩,⟨⟨(R Z647 u78 78),Z4659,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1579 u63 63),Z5594,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2402,(R Z6972 u28 28),Z2402,Z2402⟩,Z3591⟩,⟨⟨(R u65 Z854 65),(R (R Z5148 u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1743 102),Z5761,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2625,Z7332,Z2625,Z2625⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4227,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1119,Z5294,Z1119,Z1119⟩,⟨(R u71 Z2018 71),Z6182,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7765 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4473,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),Z5513,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,(R Z6682 u104 104),Z2259,Z2259⟩,Z3422⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4715,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1606,Z5626,Z1606,Z1606⟩,⟨Z2463,(R Z7063 u104 104),Z2463,Z2463⟩,Z3637⟩,⟨⟨(R Z913 u84 84),(R Z5168 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1788,(R Z5790 u107 107),Z1788,Z1788⟩,⟨Z2686,Z7461,Z2686,Z2686⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4335 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z5429,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z6322,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z514 u12 12),(R Z4556 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1439 76),Z5544,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2302,Z6895,Z2302,Z2302⟩,Z3501⟩,⟨⟨(R u71 Z740 71),(R Z5094 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1655 u128 128),Z5665,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2515 57),Z7088,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3692⟩,⟨⟨Z977,Z5214,Z977,Z977⟩,⟨Z1835,Z5819,Z1835,Z1835⟩,⟨Z2757,(R Z7524 u28 28),Z2757,Z2757⟩,Z3866⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4376,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1199,Z5450,Z1199,Z1199⟩,⟨Z2151,Z6415,Z2151,Z2151⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R (R Z4604 u107 107) u115 115),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R Z1495 u125 125),Z5566,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2346 u125 125),Z6928,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3545⟩,⟨⟨(R u76 Z802 76),(R Z5115 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1703 65),Z5687,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u58 58),Z7295,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3735⟩,⟨⟨Z1058,Z5241,Z1058,Z1058⟩,⟨(R Z1894 u38 38),Z5858,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 Z2855 120),(R Z7589 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z4136 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4155 u84 84) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1072,(R Z5249 u107 107),Z1072,Z1072⟩,⟨(R u102 Z1903 102),Z6038,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z7594 u28 28),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4387 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1212 120),Z5467,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2162 u58 58),Z6435,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u76 Z591 76),Z4624,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1530 126),Z5573,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6937,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3563⟩,⟨⟨(R u1 Z814 1),(R (R Z5122 u84 84) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1715,Z5694,Z1715,Z1715⟩,⟨Z2590,Z7301,Z2590,Z2590⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4200,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1101 u30 30),(R Z5279 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1981 7),Z6126,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),(R Z7739 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4431,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u121 Z1279 121),Z5490,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,(R Z6566 u28 28),Z2213,Z2213⟩,Z3339⟩,⟨⟨(R u14 Z654 14),(R Z4676 u115 115),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u127 Z1586 127),Z5611,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2429,Z7023,Z2429,Z2429⟩,Z3612⟩,⟨⟨(R u26 Z873 26),(R Z5153 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1752,Z5768,Z1752,Z1752⟩,⟨Z2639,(R Z7358 u28 28),Z2639,Z2639⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4239,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1128 u118 118),(R Z5303 u115 115),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2035,Z6222,Z2035,Z2035⟩,⟨(R u57 Z3021 57),Z7799,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4483,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,Z5519,Z1379,Z1379⟩,⟨(R u76 Z2281 76),Z6884,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3451⟩,⟨⟨(R u7 Z713 7),(R Z5061 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5633 u115 115),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2480 u64 64),(R Z7072 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3647⟩,⟨⟨Z926,(R Z5176 u84 84),Z926,Z926⟩,⟨(R (R (R Z1817 u67 67) u107 107) u115 115),(R (R Z5797 u107 107) u115 115),(R (R (R Z1817 u67 67) u107 107) u115 115),(R (R (R Z1817 u67 67) u107 107) u115 115)⟩,⟨(R (R Z2716 u84 84) u115 115),Z7494,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4344,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),Z5436,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2105,Z6350,Z2105,Z2105⟩,(R Z3120 u128 128)⟩,⟨⟨(R u76 Z525 76),Z4568,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1470 u30 30),(R Z5551 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2320,Z6900,Z2320,Z2320⟩,Z3512⟩,⟨⟨(R u71 Z749 71),(R Z5100 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),(R Z5672 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R Z7135 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3710⟩,⟨⟨Z1023,Z5220,Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R Z5828 u115 115),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7539,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4163 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1077,(R Z5253 u115 115),Z1077,Z1077⟩,⟨Z1923,Z6054,Z1923,Z1923⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z7616,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4393,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1224 120),(R Z5473 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2186,Z6447,Z2186,Z2186⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u14 Z602 14),Z4635,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1553,Z5582,Z1553,Z1553⟩,⟨(R u126 Z2377 126),Z6942,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3569⟩,⟨⟨(R u65 Z840 65),(R (R Z5129 u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1732,Z5703,Z1732,Z1732⟩,⟨(R Z2608 u118 118),Z7308,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4215,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,Z5285,Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z6150 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),(R Z7751 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4443,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5497,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2245,Z6622,Z2245,Z2245⟩,Z3380⟩,⟨⟨(R u14 Z661 14),Z4687,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1591,(R Z5617 u107 107),Z1591,Z1591⟩,⟨(R u127 Z2437 127),Z7055,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3616⟩,⟨⟨(R u26 Z882 26),(R (R Z5159 u84 84) u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u102 Z1757 102),(R Z5774 u115 115),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2670,Z7399,Z2670,Z2670⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4315,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),Z5419,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6278,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3034 57),(R Z7810 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4491,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1390,Z5525,Z1390,Z1390⟩,⟨Z2285,Z6888,Z2285,Z2285⟩,Z3456⟩,⟨⟨(R u7 Z720 7),(R Z5066 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1638,Z5639,Z1638,Z1638⟩,⟨(R Z2503 u128 128),(R Z7077 u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3658⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5185 u84 84) u115 115),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1821,(R Z5803 u107 107),Z1821,Z1821⟩,⟨Z2726,Z7506,Z2726,Z2726⟩,Z3858⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4353,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u71 Z1174 71),Z5441,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z6366,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u76 (R u68 Z577 68) 76),Z4583,(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨Z1475,(R Z5555 u107 107),Z1475,Z1475⟩,⟨Z2330,Z6920,Z2330,Z2330⟩,Z3524⟩,⟨⟨(R u14 Z761 14),(R (R Z5106 u84 84) u107 107),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u65 Z1689 65),(R Z5676 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z7178 u28 28),Z2560,Z2560⟩,Z3716⟩,⟨⟨Z1044,Z5228,Z1044,Z1044⟩,⟨(R u68 Z1859 68),Z5839,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u62 Z2790 62),Z7548,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4172 u84 84) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1086,Z5269,Z1086,Z1086⟩,⟨(R u102 Z1968 102),Z6086,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z2941 57),Z7674,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4400,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5477 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2194,(R Z6494 u28 28),Z2194,Z2194⟩,Z3321⟩,⟨⟨Z641,Z4651,Z641,Z641⟩,⟨Z1564,Z5591,Z1564,Z1564⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6953,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3575⟩,⟨⟨(R u65 Z849 65),(R (R Z5133 u84 84) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1739 102),(R (R Z5756 u107 107) u115 115),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2619,Z7314,Z2619,Z2619⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4223,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,Z5290,Z1113,Z1113⟩,⟨(R u7 Z1996 7),Z6166,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R (R Z7761 u28 28) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4455,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1341,Z5509,Z1341,Z1341⟩,⟨Z2253,Z6650,Z2253,Z2253⟩,Z3386⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R Z4701 u115 115),(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R u127 Z1597 127),(R Z5621 u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2454,Z7060,Z2454,Z2454⟩,Z3620⟩,⟨⟨Z909,(R Z5165 u84 84),Z909,Z909⟩,⟨Z1779,(R Z5781 u115 115),Z1779,Z1779⟩,⟨Z2680,(R Z7447 u28 28),Z2680,Z2680⟩,Z3808⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z4329,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨(R u7 Z1145 7),Z5425,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R Z6310 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,(R Z7825 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z481 76),Z4508,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1426 76),Z5530,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2289 u107 107),Z6892,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3475⟩,⟨⟨(R u71 Z733 71),(R Z5071 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1646,Z5648,Z1646,Z1646⟩,⟨Z2507,Z7082,Z2507,Z2507⟩,Z3689⟩,⟨⟨(R (R Z969 u67 67) u115 115),Z5210,(R (R Z969 u67 67) u115 115),(R (R Z969 u67 67) u115 115)⟩,⟨Z1829,(R Z5812 u107 107),Z1829,Z1829⟩,⟨Z2743,Z7518,Z2743,Z2743⟩,Z3862⟩⟩,⟨⟨⟨(R u102 Z292 102),Z4364,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1187,Z5447,Z1187,Z1187⟩,⟨Z2138,Z6394,Z2138,Z2138⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z4596 u107 107),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1485,(R Z5561 u115 115),Z1485,Z1485⟩,⟨(R Z2342 u125 125),Z6924,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3531⟩,⟨⟨(R u76 Z791 76),(R (R Z5110 u84 84) u115 115),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1698 65),(R Z5682 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R Z7255 u28 28),Z2576,Z2576⟩,Z3729⟩,⟨⟨Z1053,Z5237,Z1053,Z1053⟩,⟨Z1871,Z5848,Z1871,Z1871⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7568 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4184 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5273,Z1095,Z1095⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6110,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u57 Z2945 57),(R Z7695 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4408,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z5484,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,(R (R Z6550 u28 28) u104 104),Z2204,Z2204⟩,Z3326⟩,⟨⟨(R Z649 u78 78),Z4660,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1580,Z5596,Z1580,Z1580⟩,⟨Z2406,Z6983,Z2406,Z2406⟩,Z3593⟩,⟨⟨(R u65 Z856 65),(R Z5149 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1744 102),Z5762,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2632,(R Z7333 u28 28),Z2632,Z2632⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4228,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1124 u118 118),Z5296,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2019 71),(R Z6194 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7766 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4475,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),Z5514,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2264 u12 12),Z6690,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3424⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4716,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1614,(R Z5627 u115 115),Z1614,Z1614⟩,⟨Z2472,Z7064,Z2472,Z2472⟩,Z3641⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5170 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1790,(R (R Z5791 u107 107) u115 115),Z1790,Z1790⟩,⟨(R u120 Z2703 120),(R Z7463 u104 104),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4336 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),Z5431,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2097 57),(R Z6330 u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z515 u12 12),Z4559,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5545,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2310,(R Z6896 u104 104),Z2310,Z2310⟩,Z3503⟩,⟨⟨(R u71 Z742 71),(R Z5095 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1656 u128 128),Z5666,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2518 57),(R Z7090 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3696⟩,⟨⟨Z983,Z5215,Z983,Z983⟩,⟨(R Z1842 u4 4),Z5821,(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2758,(R Z7525 u28 28),Z2758,Z2758⟩,Z3868⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4381,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u56 56),Z5452,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2154,Z6422,Z2154,Z2154⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R Z4608 u107 107),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R Z1496 u125 125),(R Z5567 u115 115),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2347 u125 125),Z6932,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3546⟩,⟨⟨(R u76 Z803 76),(R Z5117 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1704 65),(R Z5688 u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2584 u58 58),(R Z7297 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3737⟩,⟨⟨Z1062,(R Z5242 u115 115),Z1062,Z1062⟩,⟨(R u102 Z1898 102),(R Z5864 u115 115),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z7590 u28 28),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩,(R Z4139 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4156 u84 84) u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1073,Z5250,Z1073,Z1073⟩,⟨(R u102 Z1905 102),Z6042,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7595 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4388 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1217 120),(R Z5468 u115 115),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2166,Z6438,Z2166,Z2166⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z4627,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R u126 Z1535 126),Z5575,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2360 62),Z6938,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3564⟩,⟨⟨(R u1 Z817 1),(R Z5123 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1720,Z5696,Z1720,Z1720⟩,⟨Z2596,(R Z7302 u104 104),Z2596,Z2596⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4203,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1102 u30 30),(R (R Z5280 u107 107) u115 115),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1984 7),(R Z6130 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),(R Z7744 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4432,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),Z5492,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z6586,Z2242,Z2242⟩,Z3341⟩,⟨⟨(R u14 Z656 14),Z4679,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u127 Z1588 127),(R Z5612 u115 115),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2430 127),Z7037,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3613⟩,⟨⟨(R u26 Z875 26),(R Z5155 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1754,(R Z5769 u115 115),Z1754,Z1754⟩,⟨Z2666,(R Z7360 u28 28),Z2666,Z2666⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4240,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,(R Z5305 u115 115),Z1129,Z1129⟩,⟨Z2048,Z6226,Z2048,Z2048⟩,⟨(R u57 Z3022 57),Z7801,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4484,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z5522,Z1384,Z1384⟩,⟨Z2282,Z6885,Z2282,Z2282⟩,Z3452⟩,⟨⟨(R u7 Z714 7),(R Z5063 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1633,Z5634,Z1633,Z1633⟩,⟨Z2484,Z7073,Z2484,Z2484⟩,Z3649⟩,⟨⟨Z938,(R (R Z5178 u84 84) u115 115),Z938,Z938⟩,⟨Z1818,(R Z5798 u107 107),Z1818,Z1818⟩,⟨Z2719,Z7499,Z2719,Z2719⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4347,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),Z5437,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z6351,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3123 u128 128)⟩,⟨⟨Z531,(R Z4571 u115 115),Z531,Z531⟩,⟨(R Z1471 u30 30),(R Z5552 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2321,Z6901,Z2321,Z2321⟩,Z3515⟩,⟨⟨(R u71 Z751 71),(R Z5102 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R Z5673 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),(R Z7164 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3712⟩,⟨⟨Z1032,Z5223,Z1032,Z1032⟩,⟨(R u68 Z1853 68),(R Z5830 u115 115),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7541 u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4167 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1079,Z5254,Z1079,Z1079⟩,⟨(R u102 Z1955 102),(R Z6062 u28 28),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u57 Z2938 57),(R Z7645 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4395,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1228 120),(R Z5474 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2187,(R Z6454 u28 28),Z2187,Z2187⟩,Z3317⟩,⟨⟨(R u14 Z603 14),Z4636,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1554,Z5588,Z1554,Z1554⟩,⟨(R u126 Z2380 126),Z6947,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3570⟩,⟨⟨(R u65 Z843 65),(R Z5130 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1734 u38 38),(R Z5753 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2610,Z7309,Z2610,Z2610⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4216,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,Z5286,Z1107,Z1107⟩,⟨(R u7 Z1992 7),Z6154,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z7752 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4447,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5499 u115 115),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2247,(R Z6634 u104 104),Z2247,Z2247⟩,Z3382⟩,⟨⟨(R u14 Z663 14),Z4688,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u127 Z1592 127),(R Z5618 u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2441 127),Z7056,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3617⟩,⟨⟨(R u26 Z884 26),(R (R (R Z5160 u84 84) u107 107) u115 115),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1758,Z5775,Z1758,Z1758⟩,⟨Z2674,(R Z7401 u28 28),Z2674,Z2674⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4316,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),Z5421,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),Z6294,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7812,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4492,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1391,Z5526,Z1391,Z1391⟩,⟨(R u76 Z2286 76),Z6889,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3458⟩,⟨⟨(R u7 Z722 7),(R Z5067 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1640,Z5641,Z1640,Z1640⟩,⟨(R (R Z2504 u104 104) u128 128),Z7078,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3661⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u115 115),(R Z5188 u84 84),(R (R (R Z966 u67 67) u84 84) u115 115),(R (R (R Z966 u67 67) u84 84) u115 115)⟩,⟨Z1823,(R Z5805 u107 107),Z1823,Z1823⟩,⟨Z2735,(R Z7512 u28 28),Z2735,Z2735⟩,Z3859⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4355,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1175 71),Z5444,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z6374,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u76 Z578 76),Z4584,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1476,(R Z5557 u107 107),Z1476,Z1476⟩,⟨Z2332,Z6921,Z2332,Z2332⟩,Z3527⟩,⟨⟨(R u14 Z774 14),(R Z5107 u84 84),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u65 Z1692 65),(R Z5678 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2567,(R Z7205 u28 28),Z2567,Z2567⟩,Z3719⟩,⟨⟨Z1046,Z5229,Z1046,Z1046⟩,⟨(R u68 Z1860 68),Z5841,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2825,Z7550,Z2825,Z2825⟩,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4175 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,Z5270,Z1088,Z1088⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6090,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u57 Z2942 57),(R Z7690 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z334,(R Z4403 u115 115),Z334,Z334⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5479 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2196,(R Z6534 u28 28),Z2196,Z2196⟩,Z3323⟩,⟨⟨Z644,Z4652,Z644,Z644⟩,⟨Z1565,Z5592,Z1565,Z1565⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6958,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3579⟩,⟨⟨(R u65 Z851 65),(R Z5134 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1740,(R Z5757 u107 107),Z1740,Z1740⟩,⟨Z2620,Z7318,Z2620,Z2620⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4224,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1114,Z5292,Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z6174,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z7763 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4463,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5511,Z1358,Z1358⟩,⟨Z2254,(R Z6674 u104 104),Z2254,Z2254⟩,Z3388⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4703 u115 115),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u127 Z1598 127),(R Z5623 u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2459,Z7061,Z2459,Z2459⟩,Z3632⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5166 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1782,Z5784,Z1782,Z1782⟩,⟨Z2681,(R Z7449 u28 28),Z2681,Z2681⟩,Z3809⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z4331,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5426 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z6311 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7828,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4553 u107 107),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1427,(R Z5542 u107 107),Z1427,Z1427⟩,⟨Z2295,Z6893,Z2295,Z2295⟩,Z3488⟩,⟨⟨(R u71 Z736 71),(R Z5090 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1649,(R Z5663 u107 107),Z1649,Z1649⟩,⟨(R u57 Z2509 57),(R Z7085 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩,⟨⟨Z971,Z5212,Z971,Z971⟩,⟨Z1830,Z5817,Z1830,Z1830⟩,⟨Z2744,Z7520,Z2744,Z2744⟩,Z3863⟩⟩,⟨⟨⟨(R Z294 u78 78),Z4371,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1193,Z5448,Z1193,Z1193⟩,⟨Z2141,(R Z6410 u28 28),Z2141,Z2141⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z582 76),(R Z4600 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1487,Z5562,Z1487,Z1487⟩,⟨(R Z2344 u125 125),Z6925,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3533⟩,⟨⟨Z794,(R Z5111 u84 84),Z794,Z794⟩,⟨(R u65 Z1700 65),Z5683,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2579,Z7293,Z2579,Z2579⟩,Z3732⟩,⟨⟨Z1054,(R Z5238 u107 107),Z1054,Z1054⟩,⟨Z1885,(R Z5853 u115 115),Z1885,Z1885⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z7578 u28 28),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩,(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4195,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1097 u30 30),Z5275,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6114,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z2946 57),(R Z7734 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4415,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1274 121),Z5486,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,(R Z6554 u28 28),Z2207,Z2207⟩,Z3327⟩,⟨⟨(R Z650 u78 78),Z4667,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u127 Z1583 127),(R Z5608 u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2408,(R Z6997 u28 28),Z2408,Z2408⟩,Z3594⟩,⟨⟨Z859,(R Z5150 u84 84),Z859,Z859⟩,⟨Z1746,(R Z5763 u115 115),Z1746,Z1746⟩,⟨Z2634,Z7337,Z2634,Z2634⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4231,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1125 u118 118),(R Z5298 u115 115),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2021 71),Z6206,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7767 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4476,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,Z5515,Z1369,Z1369⟩,⟨(R Z2268 u12 12),Z6694,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3425⟩,⟨⟨Z705,(R Z5058 u84 84),Z705,Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5628,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2475 u64 64),Z7068,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3642⟩,⟨⟨(R Z915 u90 90),(R Z5172 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5792 u107 107),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u120 Z2704 120),Z7464,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4339,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),Z5433,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),Z6334,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3117⟩,⟨⟨(R Z518 u12 12),Z4560,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1447,(R Z5546 u115 115),Z1447,Z1447⟩,⟨Z2316,Z6897,Z2316,Z2316⟩,Z3505⟩,⟨⟨(R u71 Z745 71),(R Z5096 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1657 u128 128),(R Z5667 u115 115),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2524 57),Z7092,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3703⟩,⟨⟨(R Z992 u28 28),Z5216,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1843 u4 4),(R Z5823 u115 115),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2761,(R Z7529 u28 28),Z2761,Z2761⟩,Z3873⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4383,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1206 u56 56),(R Z5464 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2157 u58 58),Z6423,(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u76 Z588 76),(R Z4615 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1497 u125 125),Z5568,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2348,Z6933,Z2348,Z2348⟩,Z3547⟩,⟨⟨Z804,(R (R Z5118 u84 84) u107 107),Z804,Z804⟩,⟨Z1706,Z5689,Z1706,Z1706⟩,⟨(R Z2585 u58 58),Z7298,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3738⟩,⟨⟨Z1064,Z5243,Z1064,Z1064⟩,⟨(R u102 Z1899 102),Z5939,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z7591 u28 28),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩,(R Z4140 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4159 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1075,Z5251,Z1075,Z1075⟩,⟨Z1911,Z6046,Z1911,Z1911⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z7596 u28 28),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4391,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,Z5469,Z1222,Z1222⟩,⟨Z2183,Z6439,Z2183,Z2183⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z595 76),Z4628,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1541 126),(R Z5577 u115 115),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6939,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3566⟩,⟨⟨(R u1 Z823 1),(R Z5125 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,(R Z5698 u115 115),Z1726,Z1726⟩,⟨Z2602,Z7303,Z2602,Z2602⟩,Z3757⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4205,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1103,(R Z5281 u107 107),Z1103,Z1103⟩,⟨(R u7 Z1986 7),Z6134,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),(R Z7746 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4435 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1282 u90 90),(R Z5494 u115 115),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2243,(R Z6610 u104 104),Z2243,Z2243⟩,Z3372⟩,⟨⟨(R u14 Z657 14),Z4680,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u127 Z1589 127),Z5613,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2431,Z7039,Z2431,Z2431⟩,Z3614⟩,⟨⟨Z877,(R (R Z5157 u84 84) u107 107),Z877,Z877⟩,⟨(R u102 Z1755 102),Z5770,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2668,Z7363,Z2668,Z2668⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4247,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z5308,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2052 u38 38),Z6234,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3032 57),(R Z7808 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,Z4488,Z436,Z436⟩,⟨Z1388,(R Z5523 u107 107),Z1388,Z1388⟩,⟨(R u76 Z2283 76),Z6886,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3454⟩,⟨⟨(R u7 Z716 7),(R (R Z5064 u84 84) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1634,Z5636,Z1634,Z1634⟩,⟨Z2493,Z7074,Z2493,Z2493⟩,Z3651⟩,⟨⟨Z940,(R Z5181 u84 84),Z940,Z940⟩,⟨Z1819,(R Z5800 u107 107),Z1819,Z1819⟩,⟨Z2722,Z7500,Z2722,Z2722⟩,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4348,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5438 u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z6354,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z4575,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R Z1472 u30 30),(R Z5553 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2323,Z6918,Z2323,Z2323⟩,Z3519⟩,⟨⟨Z754,(R Z5103 u84 84),Z754,Z754⟩,⟨(R u1 Z1668 1),(R Z5674 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2551 121),Z7173,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3713⟩,⟨⟨Z1038,Z5225,Z1038,Z1038⟩,⟨(R u68 Z1854 68),Z5833,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u62 Z2777 62),Z7542,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4168 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1082,Z5256,Z1082,Z1082⟩,⟨(R u102 Z1957 102),Z6074,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2939 57),(R Z7646 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4396,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),(R Z5475 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2188,Z6478,Z2188,Z2188⟩,Z3318⟩,⟨⟨(R u14 Z609 14),Z4643,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1558,(R Z5589 u107 107),Z1558,Z1558⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6949 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3572⟩,⟨⟨(R u65 Z845 65),(R Z5131 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1735 u38 38),(R Z5754 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2611 u118 118),(R Z7310 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4219 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R Z5287 u115 115),Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z6158,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),(R Z7753 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,Z4448,Z387,Z387⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5501 u115 115),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2248,Z6638,Z2248,Z2248⟩,Z3384⟩,⟨⟨(R u14 Z665 14),(R Z4695 u115 115),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u127 Z1594 127),(R Z5619 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2443 127),(R Z7058 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3618⟩,⟨⟨Z887,(R (R Z5161 u84 84) u107 107),Z887,Z887⟩,⟨Z1762,Z5777,Z1762,Z1762⟩,⟨Z2675,(R Z7413 u28 28),Z2675,Z2675⟩,Z3805⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z4319,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨(R u7 Z1141 7),Z5423,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6299,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u121 Z3048 121),Z7813,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z4496 u115 115),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1392,(R Z5527 u115 115),Z1392,Z1392⟩,⟨(R u76 Z2287 76),Z6890,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3469⟩,⟨⟨(R u7 Z723 7),(R (R Z5068 u84 84) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1643,(R Z5643 u115 115),Z1643,Z1643⟩,⟨(R (R Z2505 u104 104) u128 128),Z7079,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3663⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u115 115),Z5208,(R (R (R Z967 u67 67) u84 84) u115 115),(R (R (R Z967 u67 67) u84 84) u115 115)⟩,⟨Z1824,(R (R Z5807 u107 107) u115 115),Z1824,Z1824⟩,⟨Z2740,Z7513,Z2740,Z2740⟩,Z3860⟩⟩,⟨⟨⟨(R u102 Z286 102),Z4356,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1182,(R Z5445 u107 107),Z1182,Z1182⟩,⟨(R Z2131 u107 107),(R Z6382 u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u76 Z579 76),(R Z4592 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1481,Z5559,Z1481,Z1481⟩,⟨Z2334,(R Z6922 u28 28),Z2334,Z2334⟩,Z3528⟩,⟨⟨(R Z783 u12 12),(R Z5108 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1694 65),Z5680,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2570,(R Z7217 u28 28),Z2570,Z2570⟩,Z3722⟩,⟨⟨Z1050,Z5231,Z1050,Z1050⟩,⟨(R u68 Z1864 68),(R Z5843 u115 115),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2837,(R Z7557 u104 104),Z2837,Z2837⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4176 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1089,Z5271,Z1089,Z1089⟩,⟨(R (R u102 Z1972 102) u104 104),Z6102,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u57 Z2943 57),(R Z7691 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4404 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5481,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2198,(R Z6538 u28 28),Z2198,Z2198⟩,Z3324⟩,⟨⟨(R Z646 u78 78),(R Z4655 u115 115),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1577 u63 63),(R Z5593 u115 115),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2401,(R Z6961 u28 28),Z2401,Z2401⟩,Z3589⟩,⟨⟨(R u65 Z853 65),(R Z5136 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1741,(R Z5759 u107 107),Z1741,Z1741⟩,⟨Z2623,(R Z7322 u28 28),Z2623,Z2623⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4225,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1116,(R Z5293 u115 115),Z1116,Z1116⟩,⟨(R u71 Z2016 71),Z6178,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7764 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4464,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R Z5512 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,(R Z6678 u104 104),Z2256,Z2256⟩,Z3390⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z4704 u115 115),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1600,Z5625,Z1600,Z1600⟩,⟨Z2461,Z7062,Z2461,Z2461⟩,Z3635⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5167 u84 84) u115 115),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1787,(R Z5789 u107 107),Z1787,Z1787⟩,⟨Z2682,(R Z7451 u28 28),Z2682,Z2682⟩,Z3823⟩⟩,⟨⟨⟨Z194,Z4332,Z194,Z194⟩,⟨(R u7 Z1148 7),Z5427,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),Z6318,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7844 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z512,(R Z4555 u107 107),Z512,Z512⟩,⟨(R u76 Z1430 76),Z5543,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2300,Z6894,Z2300,Z2300⟩,Z3491⟩,⟨⟨(R u71 Z739 71),(R Z5092 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1654 u128 128),Z5664,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2512 57),Z7087,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3691⟩,⟨⟨Z974,(R Z5213 u107 107),Z974,Z974⟩,⟨Z1832,(R Z5818 u115 115),Z1832,Z1832⟩,⟨Z2745,(R Z7522 u28 28),Z2745,Z2745⟩,Z3864⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4375,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1194,(R Z5449 u115 115),Z1194,Z1194⟩,⟨Z2145,(R Z6411 u28 28),Z2145,Z2145⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R Z4603 u107 107) u115 115),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1490,Z5564,Z1490,Z1490⟩,⟨(R Z2345 u125 125),(R Z6927 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3534⟩,⟨⟨(R u76 Z801 76),(R Z5113 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1701 65),Z5685,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u58 58),Z7294,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3733⟩,⟨⟨Z1056,Z5239,Z1056,Z1056⟩,⟨(R Z1893 u38 38),(R Z5855 u115 115),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 Z2854 120),(R Z7588 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z4135 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4196,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1098 u30 30),(R Z5277 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6118,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u57 Z2947 57),(R Z7735 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4416,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),Z5488,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,(R Z6558 u28 28),Z2210,Z2210⟩,Z3333⟩,⟨⟨Z651,Z4668,Z651,Z651⟩,⟨Z1584,Z5609,Z1584,Z1584⟩,⟨Z2423,(R Z6999 u28 28),Z2423,Z2423⟩,Z3595⟩,⟨⟨Z864,(R Z5151 u84 84),Z864,Z864⟩,⟨(R u102 Z1749 102),Z5764,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2635,(R Z7355 u28 28),Z2635,Z2635⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4235 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1126 u118 118),Z5299,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2022 71),(R Z6214 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3018,(R Z7768 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R Z4480 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,(R Z5516 u115 115),Z1372,Z1372⟩,⟨Z2279,Z6698,Z2279,Z2279⟩,Z3427⟩,⟨⟨(R u7 Z707 7),(R Z5059 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5630,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2477 u64 64),Z7069,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3644⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5173 u84 84) u115 115),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1815 u67 67) u107 107) u115 115),(R Z5794 u107 107),(R (R (R Z1815 u67 67) u107 107) u115 115),(R (R (R Z1815 u67 67) u107 107) u115 115)⟩,⟨Z2706,Z7465,Z2706,Z2706⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4340,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5434 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),Z6338,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z3118 u128 128)⟩,⟨⟨(R u76 Z520 76),Z4564,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1461,Z5547,Z1461,Z1461⟩,⟨Z2318,Z6898,Z2318,Z2318⟩,Z3506⟩,⟨⟨(R u71 Z746 71),(R (R Z5097 u84 84) u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1658 u128 128),Z5668,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2538 121),(R Z7097 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3707⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R Z5217 u115 115),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1846,Z5824,Z1846,Z1846⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7530 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3874⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4384,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u56 56),Z5465,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2159 u58 58),(R Z6431 u104 104),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R Z4616 u107 107),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R Z1498 u125 125),Z5570,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2351 62),Z6934,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3550⟩,⟨⟨(R Z808 u78 78),(R Z5119 u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1712,Z5691,Z1712,Z1712⟩,⟨(R Z2586 u58 58),Z7299,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3739⟩,⟨⟨Z1067,Z5245,Z1067,Z1067⟩,⟨(R u102 Z1900 102),Z6030,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2865 127),(R (R Z7592 u28 28) u104 104),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4144 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38237 ok38237)
