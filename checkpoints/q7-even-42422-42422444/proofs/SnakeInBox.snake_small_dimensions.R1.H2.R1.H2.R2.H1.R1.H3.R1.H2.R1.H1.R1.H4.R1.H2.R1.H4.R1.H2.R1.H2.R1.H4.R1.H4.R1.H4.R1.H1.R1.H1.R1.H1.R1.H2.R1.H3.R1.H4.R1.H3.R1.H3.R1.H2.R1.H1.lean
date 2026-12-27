import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s36539 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 868392) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 1144034160576118874) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911075) (lf 882780298319101960) (lf 16040911075) (lf 16040911075))) (node (node (lf 79791760605864921497911300) (lf 3473785) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062944631225090188) (lf 8043699245025388494892) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523156041) (lf 138001058529300) (lf 44535523156041) (lf 44535523156041)) (node (lf 1958125) (lf 738671705970737172) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 14227767307) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 9371981917422762115126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040021) (lf 1103475378334548006) (lf 2040021) (lf 2040021)) (node (lf 2056411) (lf 891802890870849572) (lf 2056411) (lf 2056411))) (node (node (lf 1253513) (lf 9150359763266782461976) (lf 1253513) (lf 1253513)) (node (lf 46734412161093) (lf 7822338331533634011208) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321435) (lf 1130512370872401982) (lf 15101321435) (lf 15101321435)) (lf 3244301))) (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 125355869642884) (lf 112157300195368) (lf 125355869642884) (lf 125355869642884)) (node (lf 51132727140421) (lf 1103475376321282056) (lf 51132727140421) (lf 51132727140421)) (node (lf 15504023753) (lf 8781532959386884407304) (lf 15504023753) (lf 15504023753))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 8412724198492798189612) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 134700241125398) (lf 123709085556881) (lf 123709085556881)) (node (lf 13651140118577370775602) (lf 909828289731313684) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 7748434236364146507923) (lf 17046757502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956063) (lf 126457259802696) (lf 69823350956063) (lf 69823350956063)) (node (lf 1794139) (lf 1130517866820010022) (lf 1794139) (lf 1794139)) (node (lf 1941693) (lf 999900283486847014) (lf 1941693) (lf 1941693))) (node (node (lf 156136825323532) (lf 7822284261949826400280) (lf 156136825323532) (lf 156136825323532)) (node (lf 125908377182341) (lf 1026930673317609544) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457348688) (lf 1103496271203270726) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490073))) (node (node (node (lf 2483134469) (lf 3342687) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 1117015860944044072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724033677) (lf 1130517864806744072) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133265261412394) (lf 7674512144379207122956) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 647199) (lf 116557292929064) (lf 647199) (lf 647199)) (node (lf 417827) (lf 123157516910646) (lf 417827) (lf 417827)) (node (lf 14698569923) (lf 1130496975293464602) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 828753600967917590) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237015) (lf 1117004867103031372) (lf 1237015) (lf 1237015)) (node (lf 9371810785588483047582) (lf 136353669906516) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9224371956933029675210) (lf 12349038640) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099197104318) (lf 891820483057057840) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14966579351) (lf 8486511163792654336024) (lf 14966579351) (lf 14966579351)) (node (lf 15503843527) (lf 981896876067078220) (lf 15503843527) (lf 15503843527)) (node (lf 6778806339) (lf 6272523563778688778248) (lf 6778806339) (lf 6778806339)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3391851) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 112161729380396) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1103489670241091596) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 8191093036038052151308) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 12214255627) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 8043735279319965663286) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728711) (lf 1130496975964553252) (lf 1728711) (lf 1728711)) (node (lf 17114783927) (lf 7674737329858134196246) (lf 17114783927) (lf 17114783927))) (node (node (lf 153933305774088) (lf 1144037459110920203) (lf 153933305774088) (lf 153933305774088)) (node (lf 5570601027) (lf 15435907174) (lf 5570601027) (lf 5570601027)) (node (lf 15101305051) (lf 134702926594110) (lf 15101305051) (lf 15101305051)) (node (lf 3260675) (lf 7674728344649111994430) (lf 3260675) (lf 3260675))) (node (node (lf 2885984291) (lf 1144008871808172072) (lf 2885984291) (lf 2885984291)) (node (lf 13490512009) (lf 9150593983432754987092) (lf 13490512009) (lf 13490512009)) (node (lf 15369789637) (lf 828744803935240200) (lf 15369789637) (lf 15369789637)) (lf 3473717)))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 105560230330408) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410416455883) (lf 1144039658134257764) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911047) (lf 882806691161735176) (lf 16040911047) (lf 16040911047))) (node (node (lf 900799099506311300) (lf 3219847) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 9150503889449974857772) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 1130512368053829652) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105553) (lf 747678905225494548) (lf 2105553) (lf 2105553))) (node (node (lf 3422740499) (lf 14630871130) (lf 3422740499) (lf 3422740499)) (node (lf 136902151184567) (lf 119859653066816) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843353) (lf 134702523793446) (lf 1843353) (lf 1843353)) (node (lf 2105595) (lf 891813892295540772) (lf 2105595) (lf 2105595))) (node (node (lf 6107160603) (lf 819738702179123224) (lf 6107160603) (lf 6107160603)) (node (lf 97926090784102505085681668) (lf 918844282260521032) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321375) (lf 1130525565012131902) (lf 15101321375) (lf 15101321375)) (lf 3244303))) (node (node (node (lf 1335435) (lf 3375445) (lf 1335435) (lf 1335435)) (node (lf 56628540137507) (lf 1026937269984591912) (lf 56628540137507) (lf 56628540137507)) (node (lf 100344827939109294114947140) (lf 134702523547656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2040037) (lf 8781587002582412951560) (lf 2040037) (lf 2040037))) (node (node (lf 112709673787525) (lf 1138695) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040583343) (lf 9150611975841031946284) (lf 16040583343) (lf 16040583343)) (node (lf 15101206673) (lf 1130507970141470742) (lf 15101206673) (lf 15101206673)) (node (lf 2007251) (lf 7305766418486741418004) (lf 2007251) (lf 2007251))) (node (node (lf 5704458261) (lf 918844284475113544) (lf 5704458261) (lf 5704458261)) (node (lf 11732696719070564040734) (lf 116561923440716) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 51133398212635) (lf 134701583302698) (lf 51133398212635) (lf 51133398212635)) (node (lf 69826975227967) (lf 7674737338654227218470) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 6375596059) (lf 8265042148516679974936) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 9371981927318366765128) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101321437) (lf 1130534361642156102) (lf 15101321437) (lf 15101321437)) (lf 3277083))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 136347495776296) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132676) (lf 1130534357481406472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742821) (lf 6272568601973985820684) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187975) (lf 9329000488) (lf 1187975) (lf 1187975)) (node (lf 100067571941522) (lf 139650191573046) (lf 100067571941522) (lf 100067571941522)) (node (lf 46734814781461) (lf 1130507970409906202) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 101165136478230) (lf 2023543) (lf 2023543))) (node (node (lf 10256524826167014998022) (lf 1008926172358901850) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 21475369022) (lf 126458467762266) (lf 21475369022) (lf 21475369022)) (node (lf 9224371956382669815962) (lf 134703328297008) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249067233) (lf 891817192172601406) (lf 17249067233) (lf 17249067233))) (node (node (lf 15101075615) (lf 1143997876692402200) (lf 15101075615) (lf 15101075615)) (node (lf 40136939708425) (lf 1026932872340865100) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369789603) (lf 7453115184498247565320) (lf 15369789603) (lf 15369789603)) (lf 3260715))) (node (node (node (lf 581639) (lf 3244399) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 125355869110316) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1130514566540247052) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291535) (lf 101164465389580) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288473613) (lf 954863182198259719) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 954863183674900534) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826967) (lf 138001058660388) (lf 1826967) (lf 1826967)) (node (lf 2039929) (lf 7453250302382673575962) (lf 2039929) (lf 2039929))) (node (node (lf 12416393367) (lf 1144040757645852683) (lf 12416393367) (lf 12416393367)) (node (lf 13356277955) (lf 17046683754) (lf 13356277955) (lf 13356277955)) (node (lf 15101305037) (lf 138001998348358) (lf 15101305037) (lf 15101305037)) (lf 3449251)) (node (node (lf 3422904355) (lf 981884780365135912) (lf 3422904355) (lf 3422904355)) (node (lf 13490495625) (lf 9371972926716181774420) (lf 13490495625) (lf 13490495625)) (node (lf 15369543845) (lf 828747002958528520) (lf 15369543845) (lf 15369543845)) (lf 3211583)))) (node (node (node (node (lf 548883) (lf 3162443) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 981894675969933352) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982156300426) (lf 1130484879457419272) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15503777959) (lf 999900281473581064) (lf 15503777959) (lf 15503777959))) (node (node (lf 106507) (lf 3441021) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 8412670155297269645356) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632368042000) (lf 1130525562193559572) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974931) (lf 765693303735009300) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 15301959780) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475160) (lf 12885770304) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101239497) (lf 1130507971215212582) (lf 15101239497) (lf 15101239497)) (node (lf 2105589) (lf 828755801064947750) (lf 2105589) (lf 2105589))) (node (node (lf 981871590588432522) (lf 116558433779736) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289283) (lf 9150539933640156676168) (lf 117111747289283) (lf 117111747289283)) (node (lf 17114587355) (lf 1130514570298343492) (lf 17114587355) (lf 17114587355)) (lf 3162391))) (node (node (node (lf 1597603) (lf 3539285) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 1144030862041055272) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510062301387) (lf 1130507969201946632) (lf 121510062301387) (lf 121510062301387)) (node (lf 61030211084363) (lf 6124985642184786214924) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 918813498284261508) (lf 954846692946640920) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416572945) (lf 1116987273641803820) (lf 35737416572945) (lf 35737416572945)) (node (lf 12470404363979179180050) (lf 1103492969447112726) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2023635) (lf 7453376399873705295892) (lf 2023635) (lf 2023635))) (node (node (lf 117108257235091) (lf 1117002668079775816) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200686117039) (lf 13691076684) (lf 140200686117039) (lf 140200686117039)) (node (lf 50033349713947) (lf 1130507971483648042) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544902529086) (lf 891813892698193962) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302683) (lf 7822338305145354944536) (lf 1302683) (lf 1302683)) (node (lf 56630151028807) (lf 8043735291414593568844) (lf 56630151028807) (lf 56630151028807)) (node (lf 1843421) (lf 1103512764146368586) (lf 1843421) (lf 1843421)) (lf 3490077))) (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (node (lf 10994736874783114616842) (lf 8043600165833586163756) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8707854107422429315212) (lf 1130488178260787212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693613) (lf 7453160222693544607756) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302667) (lf 11543085063) (lf 1302667) (lf 1302667)) (node (lf 20669825044) (lf 7822320307239519846454) (lf 20669825044) (lf 20669825044)) (node (lf 12544200348022960848916) (lf 1103492969715548186) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8523800679) (lf 891813891356016662) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893331) (lf 1144034161448697946) (lf 10268893331) (lf 10268893331)) (node (lf 12953575609) (lf 125359358771296) (lf 12953575609) (lf 12953575609)) (node (lf 6241869901) (lf 134703730999344) (lf 6241869901) (lf 6241869901)) (node (lf 2105569) (lf 1071964475802632260) (lf 2105569) (lf 2105569))) (node (node (lf 105563720712336) (lf 918828887084204072) (lf 105563720712336) (lf 105563720712336)) (node (lf 114912455614661) (lf 1117004865827848268) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876069) (lf 6124985639985762959368) (lf 1876069) (lf 1876069)) (lf 3178801))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786243596) (lf 8412580083304722071596) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040730831) (lf 1130534357749841932) (lf 16040730831) (lf 16040730831)) (node (lf 17114718439) (lf 936849886958714892) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436219409) (lf 1144014369366392843) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669479) (lf 9371927874227233570870) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967005383) (lf 1103490771363348516) (lf 14967005383) (lf 14967005383)) (node (lf 3080313) (lf 6272640672762163413028) (lf 3080313) (lf 3080313))) (node (node (lf 12416393367) (lf 954846689523728408) (lf 12416393367) (lf 12416393367)) (node (lf 13624729795) (lf 7822338327135587500096) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701915) (lf 138002669437008) (lf 69825498701915) (lf 69825498701915)) (lf 3178761)) (node (node (lf 12013838499) (lf 1116992771199516712) (lf 12013838499) (lf 12013838499)) (node (lf 14027399305) (lf 1144030862041235540) (lf 14027399305) (lf 14027399305)) (node (lf 56631493189671) (lf 738665108900970504) (lf 56631493189671) (lf 56631493189671)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1138821) (lf 1138821)) (node (lf 125355869642914) (lf 954875276826345512) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921925) (lf 1103472077786349576) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143297191) (lf 7674701293364533772296) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 9371900847131911159852) (lf 4228243495) (lf 4228243495)) (node (lf 15101206735) (lf 1130493676490096662) (lf 15101206735) (lf 15101206735)) (node (lf 1007667) (lf 936830091722620948) (lf 1007667) (lf 1007667))) (node (node (lf 12013723795) (lf 868363) (lf 12013723795) (lf 12013723795)) (node (lf 12886450348) (lf 116561655005256) (lf 12886450348) (lf 12886450348)) (node (lf 16711950537) (lf 1130512369261789222) (lf 16711950537) (lf 16711950537)) (node (lf 2007277) (lf 882806693175001126) (lf 2007277) (lf 2007277))) (node (node (lf 1812111373) (lf 126454038577176) (lf 1812111373) (lf 1812111373)) (node (lf 125908377215173) (lf 9371927884122838220872) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587343) (lf 1130525565414785092) (lf 17114587343) (lf 17114587343)) (lf 3293463))) (node (node (node (lf 1409359877) (lf 3244383) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 1117012562409111592) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 1130512367248523272) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076604459) (lf 7010429357724455305228) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253969) (lf 94560953106443) (lf 253969) (lf 253969)) (node (lf 11215908654132681310224) (lf 109963377180726) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916691) (lf 1130525562327777302) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 8191291198819703324692) (lf 2056371) (lf 2056371))) (node (node (lf 116558434312338) (lf 981896878281670732) (lf 116558434312338) (lf 116558434312338)) (node (lf 864796144030826654) (lf 123159530176596) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 121510733373595) (lf 1130517867088445482) (lf 121510733373595) (lf 121510733373595)) (node (lf 140203773386943) (lf 111063023042608) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10671579287) (lf 954846691000483864) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106405347334) (lf 954875278302806092) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 17248821457) (lf 1130534362313244752) (lf 17248821457) (lf 17248821457)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (node (lf 95669055742090) (lf 9150404810258172526636) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436465223) (lf 134699570036748) (lf 5436465223) (lf 5436465223)) (node (lf 1941677) (lf 6125057699778824273932) (lf 1941677) (lf 1941677))) (node (node (lf 1433735) (lf 94567328989228) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 8043699250522946633782) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803989) (lf 1130534358689366042) (lf 14832803989) (lf 14832803989)) (node (lf 2040055) (lf 1071957876451164182) (lf 2040055) (lf 2040055))) (node (node (lf 6715326495144419672198) (lf 123152416636939) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1153027620231151800) (lf 139653010145376) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 794717) (lf 134705073340464) (lf 794717) (lf 794717)) (node (lf 3187075) (lf 1071965575314260038) (lf 3187075) (lf 3187075))) (node (node (lf 1008911880251703440) (lf 1026915279751708712) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 14027399367) (lf 8412697198885266473044) (lf 14027399367) (lf 14027399367)) (node (lf 1603340847750594596) (lf 7305577260705321746440) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3326257))) (node (node (node (lf 40134926016521) (lf 3375481) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460010125) (lf 900814490588217388) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 1130494775867523092) (lf 14966972615) (lf 14966972615)) (node (lf 17114718383) (lf 7305586274501646270484) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187977) (lf 13690830855) (lf 1187977) (lf 1187977)) (node (lf 135802505322647) (lf 9371954895824997842998) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577716375) (lf 1103496268921569316) (lf 16577716375) (lf 16577716375)) (node (lf 1040507) (lf 828755800930730020) (lf 1040507) (lf 1040507))) (node (node (lf 101715094446217) (lf 7527046284777389129752) (lf 101715094446217) (lf 101715094446217)) (node (lf 15235375299) (lf 8265123235300205346880) (lf 15235375299) (lf 15235375299)) (node (lf 12913153249393756454942) (lf 138004682702958) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293449)) (node (node (lf 15235080355) (lf 14630469672) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 9150612001129799385178) (lf 58829979623499) (lf 58829979623499)) (node (lf 65427854647335) (lf 7305658325498614562824) (lf 65427854647335) (lf 65427854647335)) (lf 3522881))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 2751766563) (lf 16643981352) (lf 2751766563) (lf 2751766563)) (node (lf 99740291233317385855918090) (lf 9150621011627589025888) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15504007367) (lf 891787497708060680) (lf 15504007367) (lf 15504007367))) (node (node (lf 79791760605869320014209030) (lf 3506553) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1062952877763674252) (lf 8412634126500250615852) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412361) (lf 1103486372243030036) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105583) (lf 828752501322055700) (lf 2105583) (lf 2105583))) (node (node (lf 1812111379) (lf 14228217940) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1144014369366818870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1745049) (lf 1130496976098770982) (lf 1745049) (lf 1745049)) (node (lf 1007725) (lf 909817289648767012) (lf 1007725) (lf 1007725))) (node (node (lf 1515673) (lf 100065759117336) (lf 1515673) (lf 1515673)) (node (lf 55530505183301) (lf 8043699260418551283784) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025195727) (lf 1130514569895690302) (lf 123710025195727) (lf 123710025195727)) (lf 3326221))) (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 1117004865827602472) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 1130496974085505032) (lf 59928820162629) (lf 59928820162629)) (node (lf 2040039) (lf 7674737322161552801800) (lf 2040039) (lf 2040039))) (node (node (lf 5167751181) (lf 3539327) (lf 5167751181) (lf 5167751181)) (node (lf 16040452267) (lf 9150593961442522431532) (lf 16040452267) (lf 16040452267)) (node (lf 14027432081) (lf 137998776008726) (lf 14027432081) (lf 14027432081)) (node (lf 2023669) (lf 936849887495585812) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 17046683659) (lf 1220629) (lf 1220629)) (node (lf 11732417495893667069982) (lf 13422641224) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 52233044189259) (lf 1103503965637296166) (lf 52233044189259) (lf 52233044189259)) (node (lf 1810621) (lf 1071957877524906022) (lf 1810621) (lf 1810621))) (node (node (lf 1302559) (lf 9371810764144247308312) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 9150611991234194735176) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 193520556818524) (lf 1130517868967493702) (lf 193520556818524) (lf 193520556818524)) (lf 3522841))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 1117018059967332392) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301325) (lf 1103503963624030216) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288167125515646877738) (lf 8191020978444014092300) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 647215) (lf 123154362794024) (lf 647215) (lf 647215)) (node (lf 417811) (lf 125356540198966) (lf 417811) (lf 417811)) (node (lf 14698569875) (lf 137999044444186) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 7305658333195195957270) (lf 2040053) (lf 2040053))) (node (node (lf 30238247673875) (lf 1008922873824018516) (lf 30238247673875) (lf 30238247673875)) (node (lf 1144019320927797406) (lf 139652204838996) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9224371956933029675162) (lf 16845832240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9408965512754617893054) (lf 936856480001851440) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966841503) (lf 9150593950447406153752) (lf 14966841503) (lf 14966841503)) (node (lf 8486430125394151096454) (lf 9150566957436944203852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181492323) (lf 630578717843881992) (lf 7181492323) (lf 7181492323)) (lf 3326247))) (node (node (node (lf 73735) (lf 3441003) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 116559775957036) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1103490769752735756) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324327) (lf 828753600296828940) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7600842271574581133446) (lf 12214951990) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 8265096208204882935862) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728663) (lf 134701180649508) (lf 1728663) (lf 1728663)) (node (lf 2023655) (lf 7674755344256643710998) (lf 2023655) (lf 2023655))) (node (node (lf 10268893333) (lf 125351439925259) (lf 10268893333) (lf 10268893333)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (node (lf 14832853205) (lf 138001461477438) (lf 14832853205) (lf 14832853205)) (node (lf 3293443) (lf 7674737351848366751806) (lf 3293443) (lf 3293443))) (node (node (lf 3422855203) (lf 12214255656) (lf 3422855203) (lf 3422855203)) (node (lf 14027399365) (lf 9371954912317672259668) (lf 14027399365) (lf 14027399365)) (node (lf 15369789605) (lf 7231799291609604079624) (lf 15369789605) (lf 15369789605)) (lf 3506485)))) (node (node (node (node (lf 286731) (lf 3293511) (lf 286731) (lf 286731)) (node (lf 6778331173) (lf 1116998268757737512) (lf 6778331173) (lf 6778331173)) (node (lf 120410282221763) (lf 1144050653250650218) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911015) (lf 891813890416492552) (lf 16040911015) (lf 16040911015))) (node (node (lf 900803497552822404) (lf 3375485) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288719403) (lf 9371864818334892130348) (lf 3288719403) (lf 3288719403)) (node (lf 12396576851988690042896) (lf 1130514567077117972) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140753462198480) (lf 828753600833699860) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 5570224147) (lf 15033171979) (lf 5570224147) (lf 5570224147)) (node (lf 105565532897432) (lf 123158187999296) (lf 105565532897432) (lf 105565532897432)) (node (lf 2040009) (lf 101166210834470) (lf 2040009) (lf 2040009)) (node (lf 2056429) (lf 909828290805055524) (lf 2056429) (lf 2056429))) (node (node (lf 6107127827) (lf 105563317338136) (lf 6107127827) (lf 6107127827)) (node (lf 97926681079912863791333380) (lf 9150503904843137646664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202833862863) (lf 1130534361105285182) (lf 140202833862863) (lf 140202833862863)) (lf 3260687))) (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 1035944469373550632) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939107644646129676) (lf 101164197568520) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1876169) (lf 5534689831825006821388) (lf 1876169) (lf 1876169))) (node (node (lf 112711552868493) (lf 112159246352395) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176664260774) (lf 9371972904725949218860) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8265082710607389065360) (lf 1103489670912180246) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007219) (lf 7305793440084505690132) (lf 2007219) (lf 2007219))) (node (node (lf 5704458261) (lf 1026930675263766600) (lf 5704458261) (lf 5704458261)) (node (lf 106115691372719) (lf 119860458373196) (lf 106115691372719) (lf 106115691372719)) (node (lf 52232909905995) (lf 138000118186026) (lf 52232909905995) (lf 52232909905995)) (node (lf 69826975096895) (lf 8191246172719034187814) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 4228112407) (lf 8412616101106624823320) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 1117002666804592712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321425) (lf 1103496271471706186) (lf 15101321425) (lf 15101321425)) (lf 3293467))) (node (node (node (lf 9463472261) (lf 3375461) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1144050653250650152) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 1103463281961631756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742797) (lf 675616913140924428) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302673) (lf 136348502523944) (lf 1302673) (lf 1302673)) (node (lf 20669939748) (lf 7527136373262611120182) (lf 20669939748) (lf 20669939748)) (node (lf 1531274456545771588) (lf 1103489671180615706) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 8523817079) (lf 891795194289455126) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256632912558071889926) (lf 1008926172627337306) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 21475369008) (lf 14630600794) (lf 21475369008) (lf 21475369008)) (node (lf 1810525) (lf 138001863180336) (lf 1810525) (lf 1810525)) (node (lf 17249067201) (lf 891820490707484740) (lf 17249067201) (lf 17249067201))) (node (node (lf 12953264273) (lf 819749693805658152) (lf 12953264273) (lf 12953264273)) (node (lf 44535120453641) (lf 9150611993433217990732) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007363) (lf 7674476113383164837896) (lf 15504007363) (lf 15504007363)) (lf 3309867))) (node (node (node (lf 1122439) (lf 3285391) (lf 1122439) (lf 1122439)) (node (lf 59926672416805) (lf 11543593004) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448523) (lf 1103496267310956556) (lf 14027448523) (lf 14027448523)) (node (lf 13503516619794991923246) (lf 882806691430170636) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435957261) (lf 954863182198259723) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 8265123229802647207990) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 1103486373316771876) (lf 2023623) (lf 2023623)) (node (lf 25233924214) (lf 891813891624452122) (lf 25233924214) (lf 25233924214))) (node (node (lf 1253527) (lf 139646433312779) (lf 1253527) (lf 1253527)) (node (lf 13624713411) (lf 139654620758136) (lf 13624713411) (lf 13624713411)) (node (lf 14832804045) (lf 134703731900490) (lf 14832804045) (lf 14832804045)) (lf 3482023)) (node (node (lf 6644129827) (lf 1008906378532012072) (lf 6644129827) (lf 6644129827)) (node (lf 13490495625) (lf 9150621005030519259220) (lf 13490495625) (lf 13490495625)) (node (lf 9003074083391570215076) (lf 7231817306008113594376) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244351)))) (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 1026930672914726952) (lf 125905692565667) (lf 125905692565667)) (node (lf 981896882577490058) (lf 1103464381204840456) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407143526599) (lf 1071957875511640072) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 221195) (lf 3473789) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 8486457131592242069548) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 1130534358286712852) (lf 123709085573325) (lf 123709085573325)) (node (lf 974899) (lf 828755799856988180) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 15435874315) (lf 10403094675) (lf 10403094675)) (node (lf 1116998273120780440) (lf 136352327729216) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101239449) (lf 1103489671985922086) (lf 15101239449) (lf 15101239449)) (node (lf 2105581) (lf 101166210220070) (lf 2105581) (lf 2105581))) (node (node (lf 119857371897994) (lf 119856968712216) (lf 119857371897994) (lf 119857371897994)) (node (lf 125907840311491) (lf 9371900862525073948744) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967070879) (lf 1103496271069052996) (lf 14967070879) (lf 14967070879)) (lf 3211543))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1008926169741606952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 1103489669972656136) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030211084331) (lf 6272559594774731063308) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 7527046280383705464964) (lf 1008889888475185176) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91880723694654925561987088) (lf 1144008871808679980) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1745107) (lf 1130514567211335702) (lf 1745107) (lf 1745107)) (node (lf 2023603) (lf 7674737328758622568468) (lf 2023603) (lf 2023603))) (node (node (lf 117108257235077) (lf 1144024265575612488) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200686117023) (lf 136353133035596) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608357357961290) (lf 1130511270018580522) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902398014) (lf 936849888971980842) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302679) (lf 8043735262827291246616) (lf 1302679) (lf 1302679)) (node (lf 12027628456416746422278) (lf 8265096220299510841420) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15101305041) (lf 1130534361910591562) (lf 15101305041) (lf 15101305041)) (lf 3522845))) (node (node (node (lf 10000375941) (lf 3506533) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 8264961094718503436332) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8707854109071898083468) (lf 1130493675819008012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 7674521151578461880332) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433739) (lf 11543085067) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 8265042165009354391606) (lf 1499191) (lf 1499191)) (node (lf 1531274456545656852) (lf 1130514567479771162) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 8523800631) (lf 909828289865531414) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282175639) (lf 1026943869403299936) (lf 12282175639) (lf 12282175639)) (node (lf 141300197744825) (lf 126458870415456) (lf 141300197744825) (lf 141300197744825)) (node (lf 761947) (lf 138002265882672) (lf 761947) (lf 761947)) (node (lf 2105537) (lf 909835988728627270) (lf 2105537) (lf 2105537))) (node (node (lf 123155906756752) (lf 954857684640038952) (lf 123155906756752) (lf 123155906756752)) (node (lf 13490512069) (lf 1144026463994724428) (lf 13490512069) (lf 13490512069)) (node (lf 55531981545509) (lf 666607514862911496) (lf 55531981545509) (lf 55531981545509)) (lf 3211569))) (node (node (node (lf 40133852209157) (lf 3359091) (lf 40133852209157) (lf 40133852209157)) (node (lf 95119232770189) (lf 7527172396562072010796) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1130485979774369812) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 1071957875780075532) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940489) (lf 12885426187) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841255) (lf 8412724203990356328502) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967005335) (lf 1130512369127571492) (lf 14967005335) (lf 14967005335)) (node (lf 17249018041) (lf 828753601907441700) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268876937) (lf 1008889885857480728) (lf 10268876937) (lf 10268876937)) (node (lf 14161600707) (lf 9150503900445091135552) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701903) (lf 134705074077790) (lf 69825498701903) (lf 69825498701903)) (lf 3211529)) (node (node (lf 15235063971) (lf 13422362664) (lf 15235063971) (lf 15235063971)) (node (lf 1646729) (lf 9372062998708729348180) (lf 1646729) (lf 1646729)) (node (lf 65428391780423) (lf 828752500516749320) (lf 65428391780423) (lf 65428391780423)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 981896874993221672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132727140427) (lf 1130493675550572552) (lf 51132727140427) (lf 51132727140427)) (node (lf 135805189808295) (lf 7453367386077380771848) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 8265123224305089069100) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556937) (lf 1103473178237517846) (lf 123709085556937) (lf 123709085556937)) (node (lf 811091) (lf 855785094202769428) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 1138794) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 119860189937736) (lf 1564735) (lf 1564735)) (node (lf 15101141145) (lf 1103492970520854566) (lf 15101141145) (lf 15101141145)) (node (lf 2007261) (lf 891813892429758502) (lf 2007261) (lf 2007261))) (node (node (lf 156136825372692) (lf 10201415704) (lf 156136825372692) (lf 156136825372692)) (node (lf 125908377247941) (lf 8412724213885960978504) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587295) (lf 1103512763743715396) (lf 17114587295) (lf 17114587295)) (lf 3326231))) (node (node (node (lf 2483101701) (lf 3277151) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 1144034160575987752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849485) (lf 1103492968507588616) (lf 121509793849485) (lf 121509793849485)) (node (lf 58830516477995) (lf 7231790286609372577804) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647185) (lf 100059182333963) (lf 647185) (lf 647185)) (node (lf 11215908654132547092496) (lf 112162400469046) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1794259) (lf 1130534358420930582) (lf 1794259) (lf 1794259)) (node (lf 1859795) (lf 6272631657866327261206) (lf 1859795) (lf 1859795))) (node (node (lf 954846693886673028) (lf 1008918476045942860) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019871287656622) (lf 125358553464916) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 122610245066955) (lf 1130525563669954602) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099734106334) (lf 114361557975088) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12819095707) (lf 9150539907251877609496) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106338197510) (lf 9150539935839179931724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1859683) (lf 1130534363252768862) (lf 1859683) (lf 1859683)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (node (lf 94569476931722) (lf 9371765739143089799212) (lf 94569476931722) (lf 94569476931722)) (node (lf 6376005711) (lf 137998104920076) (lf 6376005711) (lf 6376005711)) (node (lf 15906676941) (lf 828752500785184780) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695879) (lf 1116987274648551468) (lf 1695879) (lf 1695879)) (node (lf 65425170161703) (lf 8265060179407863906358) (lf 65425170161703) (lf 65425170161703)) (node (lf 14295802005) (lf 1103473179177041956) (lf 14295802005) (lf 14295802005)) (node (lf 16712130743) (lf 7305793441184017317910) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253401) (lf 1117015861950873696) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 15301689444) (lf 1597507) (lf 1597507)) (node (lf 6241820749) (lf 138003608223792) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 936859785516154954) (lf 3195139) (lf 3195139))) (node (node (lf 123158188458128) (lf 1035922479140667432) (lf 123158188458128) (lf 123158188458128)) (node (lf 14027399367) (lf 981901274113589332) (lf 14027399367) (lf 14027399367)) (node (lf 1603336999258325028) (lf 7453151213295266594824) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375413))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 9150485875051465343020) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 1130496974890811412) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452495) (lf 7674521155976508391444) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14026940553) (lf 13690830859) (lf 14026940553) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 8486529194683838267446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568218308758) (lf 1130517866685792292) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1007723) (lf 7010528450110397169700) (lf 1007723) (lf 1007723))) (node (node (lf 10268876937) (lf 7822194189957278826520) (lf 10268876937) (lf 10268876937)) (node (lf 8338874188302428700867) (lf 8412724209487914467392) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105785658228184424664121374) (lf 1103489673596534846) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326217)) (node (node (lf 12013887651) (lf 15033172008) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 9150621008329054142554) (lf 58829979639883) (lf 58829979639883)) (node (lf 13208400242012121219142) (lf 765686706665242632) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 6778298403) (lf 17046683688) (lf 6778298403) (lf 6778298403)) (node (lf 99740291233317385788735498) (lf 1117015860944126048) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15504007335) (lf 936823494652854280) (lf 15504007335) (lf 15504007335))) (node (node (lf 684626317392527492) (lf 3539321) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8707709974640019669132) (lf 8486421102795223040044) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 1130507970007253012) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958097) (lf 7305649324896429572116) (lf 1958097) (lf 1958097))) (node (node (lf 5570207763) (lf 14630838362) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 109964048269376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843401) (lf 134701314867238) (lf 1843401) (lf 1843401)) (node (lf 893021) (lf 936838887815643172) (lf 893021) (lf 893021))) (node (node (lf 12416393353) (lf 8043600154838469885976) (lf 12416393353) (lf 12416393353)) (node (lf 55531042054213) (lf 8265060189303468556360) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202833862875) (lf 1103496270666399806) (lf 140202833862875) (lf 140202833862875)) (lf 3162383))) (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 981901273039798312) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 134699301601288) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892553) (lf 8191246156226359771144) (lf 1892553) (lf 1892553))) (node (node (lf 81000834017446539126980612) (lf 83571943604235) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 8486529189186280128556) (lf 12819226791) (lf 12819226791)) (node (lf 15101206729) (lf 134702523662358) (lf 15101206729) (lf 15101206729)) (node (lf 2056437) (lf 999900282278887444) (lf 2056437) (lf 2056437))) (node (node (lf 172051) (lf 17046790270) (lf 172051) (lf 172051)) (node (lf 11732696719620923834398) (lf 136352864600136) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 52233044189211) (lf 1130525563401519142) (lf 52233044189211) (lf 52233044189211)) (node (lf 9445858999802391134396) (lf 7305766428382346068006) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 2080595991) (lf 7822320290746845429784) (lf 2080595991) (lf 2080595991)) (node (lf 7822338331541218279556) (lf 9371972920119112007752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 193520556818512) (lf 1103503967784779846) (lf 193520556818512) (lf 193520556818512)) (lf 3195163))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 1144039658134208552) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793800333) (lf 1130525561388253192) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176132714901618730) (lf 8781316788803793485836) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 81605370723245044590002182) (lf 125353654517800) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 12214681654) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 134702523695130) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 765694403246637078) (lf 2007269) (lf 2007269))) (node (node (lf 30238650343447) (lf 1008922874092453972) (lf 30238650343447) (lf 30238650343447)) (node (lf 1581121) (lf 123159932829786) (lf 1581121) (lf 1581121)) (node (lf 9224371956933029609626) (lf 134702925594672) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249067257) (lf 936857579513495600) (lf 17249067257) (lf 17249067257))) (node (node (lf 12953313433) (lf 1026904285038542872) (lf 12953313433) (lf 12953313433)) (node (lf 1646665) (lf 8412724216084984234060) (lf 1646665) (lf 1646665)) (node (lf 15504023779) (lf 828739306377019400) (lf 15504023779) (lf 15504023779)) (lf 3195179))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (node (lf 59926672416811) (lf 119858310889516) (lf 59926672416811) (lf 59926672416811)) (node (lf 6375989319) (lf 1130512367516958732) (lf 6375989319) (lf 6375989319)) (node (lf 61030076833839) (lf 7305658327697637818380) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187857) (lf 918834384642424839) (lf 1187857) (lf 1187857)) (node (lf 105015777091763) (lf 8412670160794827784246) (lf 105015777091763) (lf 105015777091763)) (node (lf 1827015) (lf 137999715532836) (lf 1827015) (lf 1827015)) (node (lf 16577781943) (lf 828752501724708890) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462613) (lf 1144039658134208523) (lf 101715094462613) (lf 101715094462613)) (node (lf 5570617411) (lf 139653412798566) (lf 5570617411) (lf 5570617411)) (node (lf 14832853197) (lf 134703329247300) (lf 14832853197) (lf 14832853197)) (lf 3318163)) (node (node (lf 2886000675) (lf 918834384642424872) (lf 2886000675) (lf 2886000675)) (node (lf 14027399365) (lf 1026937270387376212) (lf 14027399365) (lf 14027399365)) (node (lf 125909316706469) (lf 7305586267904576503816) (lf 125909316706469) (lf 125909316706469)) (lf 3522869)))) (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 6778363941) (lf 918844280247222312) (lf 6778363941) (lf 6778363941)) (node (lf 8043708269824413548682) (lf 1103458883646619656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577781959) (lf 909828288926007304) (lf 16577781959) (lf 16577781959))) (node (node (lf 900803498022609030) (lf 3391869) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288719399) (lf 8043735273822407524396) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 936830094608564244) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007735) (lf 7305658332095684329492) (lf 1007735) (lf 1007735))) (node (node (lf 3422773267) (lf 15033524320) (lf 3422773267) (lf 3422773267)) (node (lf 136352328261814) (lf 125357211287616) (lf 136352328261814) (lf 136352328261814)) (node (lf 1646745) (lf 138001058676774) (lf 1646745) (lf 1646745)) (node (lf 2056413) (lf 936849888569327652) (lf 2056413) (lf 2056413))) (node (node (lf 10404368998033136959498) (lf 109961363914776) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 97926681115943860034904068) (lf 9371864833728054919240) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 140202833862815) (lf 1103490773510832196) (lf 140202833862815) (lf 140202833862815)) (lf 3293455))) (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 116555346772008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114897932) (lf 138001058430984) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2040009) (lf 5682263784414951669772) (lf 2040009) (lf 2040009))) (node (node (lf 112711552835717) (lf 83571943735320) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605737) (lf 9150620983040286703660) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728595) (lf 1130511268676403222) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 7453367392674450538516) (lf 2056439) (lf 2056439))) (node (node (lf 172037) (lf 1026930675532202056) (lf 172037) (lf 172037)) (node (lf 106115691372703) (lf 123158993305676) (lf 106115691372703) (lf 106115691372703)) (node (lf 52232909905947) (lf 101166479269930) (lf 52232909905947) (lf 52232909905947)) (node (lf 69826438225983) (lf 101166478655530) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596055) (lf 9150485864056349065240) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167501956) (lf 1144024264971468872) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1843423) (lf 1130517869235929162) (lf 1843423) (lf 1843423)) (lf 3391773))) (node (node (node (lf 10000343173) (lf 3391845) (lf 10000343173) (lf 10000343173)) (node (lf 10994466657705893576714) (lf 7527091331768779194412) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707800064226900869260) (lf 666609718919331852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742765) (lf 828744804203675660) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433745) (lf 136348770959400) (lf 1433745) (lf 1433745)) (node (lf 20669939732) (lf 7822284278442500816950) (lf 20669939732) (lf 20669939732)) (node (lf 1531274456545771540) (lf 1130511268944838682) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 8121147495) (lf 855785094336987158) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856673923078) (lf 119856096428122) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106115691421881) (lf 136354072559706) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510321755) (lf 134703462531120) (lf 6510321755) (lf 6510321755)) (node (lf 2105593) (lf 909834889216999492) (lf 2105593) (lf 2105593))) (node (node (lf 15101075609) (lf 11543085096) (lf 15101075609) (lf 15101075609)) (node (lf 44535120437257) (lf 9371972922318135263308) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007331) (lf 5534689829625983565832) (lf 15504007331) (lf 15504007331)) (lf 3326251))) (node (node (node (lf 1237127) (lf 3309935) (lf 1237127) (lf 1237127)) (node (lf 59926672416781) (lf 136350985551916) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027448519) (lf 1130517865075179532) (lf 14027448519) (lf 14027448519)) (node (lf 13503584176538449985582) (lf 891813890684928012) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 3288473609) (lf 1008906381149601846) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 981884781439172662) (lf 105015777091735) (lf 105015777091735)) (node (lf 1630359) (lf 1130507971080994852) (lf 1630359) (lf 1630359)) (node (lf 25233924214) (lf 909828290133966874) (lf 25233924214) (lf 25233924214))) (node (node (lf 101715094462601) (lf 10200875032) (lf 101715094462601) (lf 101715094462601)) (node (lf 14161584323) (lf 9150485886046581620800) (lf 14161584323) (lf 14161584323)) (node (lf 1008927827197329612) (lf 138002266783818) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3514795)) (node (node (lf 11208532131) (lf 1035927976698888232) (lf 11208532131) (lf 11208532131)) (node (lf 1712329) (lf 9371981933915436531796) (lf 1712329) (lf 1712329)) (node (lf 1892455) (lf 7305604282303086018568) (lf 1892455) (lf 1892455)) (lf 3277119)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 109958276907048) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982089117834) (lf 1130485978969063432) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 127008828350631) (lf 7231979435594699227144) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 352267) (lf 3506557) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 954857686116761644) (lf 4228243499) (lf 4228243499)) (node (lf 14027448525) (lf 1130488178931875862) (lf 14027448525) (lf 14027448525)) (node (lf 1007715) (lf 101165002260500) (lf 1007715) (lf 1007715))) (node (node (lf 12013707411) (lf 15436177510) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261784) (lf 139650862661696) (lf 136352328261784) (lf 136352328261784)) (node (lf 14295834777) (lf 1130511269750145062) (lf 14295834777) (lf 14295834777)) (node (lf 2105565) (lf 891803990382477350) (lf 2105565) (lf 2105565))) (node (node (lf 119857170497674) (lf 123155503644696) (lf 119857170497674) (lf 119857170497674)) (node (lf 125908377182403) (lf 8265123239698251857992) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202699612367) (lf 1130517868833275972) (lf 140202699612367) (lf 140202699612367)) (lf 3227927))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 1026940568519524392) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849541) (lf 1130511267736879112) (lf 121509793849541) (lf 121509793849541)) (node (lf 59930564976683) (lf 666609713886167052) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 918828891648401546) (lf 1026904286984699928) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11215841098488869093392) (lf 9372062976718496792620) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698586323) (lf 1103496267982045206) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 8191246162823429537812) (lf 2056419) (lf 2056419))) (node (node (lf 83572884127876) (lf 954875276826345483) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200551833775) (lf 139651667968076) (lf 140200551833775) (lf 140200551833775)) (node (lf 104576584825608357357895706) (lf 1130512369530224682) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310388959) (lf 107764488110128) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1564831) (lf 8412670144302153367576) (lf 1564831) (lf 1564831)) (node (lf 98531217785703672605851654) (lf 8412670172889455689804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1843409) (lf 1103503968455868496) (lf 1843409) (lf 1843409)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3539301) (lf 11074117765) (lf 11074117765)) (node (lf 783720904639398026) (lf 8412535047308448284716) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 1130494775330652172) (lf 1695823) (lf 1695823)) (node (lf 1941733) (lf 6051225687487578062860) (lf 1941733) (lf 1941733))) (node (node (lf 1695883) (lf 11543863340) (lf 1695883) (lf 1695883)) (node (lf 34638307680295) (lf 8412616117599299239990) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916741) (lf 1130517866014703642) (lf 14295916741) (lf 14295916741)) (node (lf 7986798647) (lf 936849887629803542) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 1035951068658057312) (lf 12282159251) (lf 12282159251)) (node (lf 17248559295) (lf 15033253984) (lf 17248559295) (lf 17248559295)) (node (lf 6510321749) (lf 134704133701680) (lf 6510321749) (lf 6510321749)) (node (lf 17248821441) (lf 936857586492899398) (lf 17248821441) (lf 17248821441))) (node (node (lf 123158188507288) (lf 981879282806915112) (lf 123158188507288) (lf 123158188507288)) (node (lf 13490512069) (lf 9372062994310682837068) (lf 13490512069) (lf 13490512069)) (node (lf 59930162274341) (lf 828743704423596040) (lf 59930162274341) (lf 59930162274341)) (lf 3244337))) (node (node (node (lf 22541666230281) (lf 3391859) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915460059277) (lf 8265042159511796252716) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 1130488178797658132) (lf 14966972619) (lf 14966972619)) (node (lf 16040911023) (lf 828744804740546580) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187981) (lf 12886040640) (lf 1187981) (lf 1187981)) (node (lf 105015642841239) (lf 8486511180285328752694) (lf 105015642841239) (lf 105015642841239)) (node (lf 14161600663) (lf 1103492970386636836) (lf 14161600663) (lf 14161600663)) (node (lf 2039993) (lf 7305658340891777351716) (lf 2039993) (lf 2039993))) (node (node (lf 12416393365) (lf 83569997578264) (lf 12416393365) (lf 12416393365)) (node (lf 15235342531) (lf 954868681233039424) (lf 15235342531) (lf 15235342531)) (node (lf 69825498701855) (lf 138003608961118) (lf 69825498701855) (lf 69825498701855)) (lf 3227913)) (node (node (lf 11476983971) (lf 13690830888) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 8412724223781565628506) (lf 1663051) (lf 1663051)) (node (lf 65428391780391) (lf 828753600028393480) (lf 65428391780391) (lf 65428391780391)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 125355399856260) (lf 1008918473160097832) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921869) (lf 1103473177297993736) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870067985174806694) (lf 7674728314962298044424) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1400971) (lf 3408255) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 8412697176895033917484) (lf 7449600047) (lf 7449600047)) (node (lf 14027432137) (lf 1130494776001740822) (lf 14027432137) (lf 14027432137)) (node (lf 811059) (lf 882806691967041556) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 16643981323) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956087) (lf 123158724870216) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711950489) (lf 1130514568285077542) (lf 16711950489) (lf 16711950489)) (node (lf 2007229) (lf 909828290939273254) (lf 2007229) (lf 2007229))) (node (node (lf 156136825372684) (lf 136349643374616) (lf 156136825372684) (lf 156136825372684)) (node (lf 117111747289221) (lf 8486511190180933402696) (lf 117111747289221) (lf 117111747289221)) (node (lf 9371954918371161129118) (lf 1130534361507938372) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3408153))) (node (node (node (lf 4630585349) (lf 3293535) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 1026943867054456872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301381) (lf 1130514566271811592) (lf 121510062301381) (lf 121510062301381)) (node (lf 109412288176133265261609034) (lf 7305577262904345001996) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 253963) (lf 327691) (lf 253963) (lf 253963)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 1130493676758532122) (lf 1728707) (lf 1728707)) (node (lf 1859763) (lf 738672805482364950) (lf 1859763) (lf 1859763))) (node (node (lf 116558232961156) (lf 1026932874287022156) (lf 116558232961156) (lf 116558232961156)) (node (lf 1144019871287656606) (lf 126458065109076) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 122610245066907) (lf 1130534359763107882) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881521099734106302) (lf 130854232637488) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14966579355) (lf 9371900836136794882072) (lf 14966579355) (lf 14966579355)) (node (lf 15503794375) (lf 9371900864724097204300) (lf 15503794375) (lf 15503794375)) (node (lf 6913040483) (lf 5460866824533992112136) (lf 6913040483) (lf 6913040483)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (node (lf 95668988559498) (lf 105564659515436) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449747535) (lf 138001058463756) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 7010501415318493364236) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433759) (lf 1116987274916986924) (lf 1433759) (lf 1433759)) (node (lf 65425170161687) (lf 8412634131997808754742) (lf 65425170161687) (lf 65425170161687)) (node (lf 9003002017000365523092) (lf 1130494776941264932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783975) (lf 7453367393773962166294) (lf 17114783975) (lf 17114783975))) (node (node (lf 13745439023113) (lf 1117015862219309152) (lf 13745439023113) (lf 13745439023113)) (node (lf 4765294659) (lf 136354743648356) (lf 4765294659) (lf 4765294659)) (node (lf 761941) (lf 134706147213360) (lf 761941) (lf 761941)) (node (lf 3227907) (lf 1071971072872398928) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 94565113888808) (lf 1335331) (lf 1335331)) (node (lf 1646791) (lf 9150566961834990714964) (lf 1646791) (lf 1646791)) (node (lf 13134568224772871192612) (lf 7674512142180183867400) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3391797))) (node (node (node (lf 79790579942186610048679940) (lf 3424633) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 846771849111306380) (lf 9371846803936382615596) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845519) (lf 134702523645972) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452463) (lf 6125057704176870785044) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1712273) (lf 13691347020) (lf 1712273) (lf 1712273)) (node (lf 9076653869361651925158) (lf 1026920777712959542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843413) (lf 1130525563267301412) (lf 1843413) (lf 1843413)) (node (lf 1007707) (lf 101166076002340) (lf 1007707) (lf 1007707))) (node (node (lf 12416393365) (lf 8412490000317058220056) (lf 12416393365) (lf 12416393365)) (node (lf 1613893) (lf 9150593972437638709312) (lf 1613893) (lf 1613893)) (node (lf 12913288357932668928030) (lf 1130511271360757822) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3178765)) (node (node (lf 15235113123) (lf 15301640232) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 9371981937213971415130) (lf 58829979607107) (lf 58829979607107)) (node (lf 13208400242012121219110) (lf 828755799051681800) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3178821))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 3020234789) (lf 1026926274868150312) (lf 3020234789) (lf 3020234789)) (node (lf 113813212455107) (lf 1117018059967381604) (lf 113813212455107) (lf 113813212455107)) (node (lf 16577847527) (lf 855785093397463048) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062952877763625100) (lf 918828889097732140) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750363153) (lf 1103489670777962516) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941713) (lf 7674584206371291693076) (lf 1941713) (lf 1941713))) (node (node (lf 1812127763) (lf 14630469643) (lf 1812127763) (lf 1812127763)) (node (lf 106115288719513) (lf 116561118134336) (lf 106115288719513) (lf 106115288719513)) (node (lf 2040033) (lf 137999849750566) (lf 2040033) (lf 2040033)) (node (lf 208915397443676) (lf 855785095276511268) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1269787) (lf 8264961083723387158552) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 8412634141893413404744) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114603743) (lf 1130517868430622782) (lf 17114603743) (lf 17114603743)) (lf 3211535))) (node (node (node (lf 1204363) (lf 3277139) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 1008922871206674472) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162573) (lf 137997836484616) (lf 59928820162573) (lf 59928820162573)) (node (lf 16711999689) (lf 7674755336560062316552) (lf 16711999689) (lf 16711999689))) (node (node (lf 95117487743109) (lf 9060024331) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452263) (lf 1026915280154820652) (lf 16040452263) (lf 16040452263)) (node (lf 14027399313) (lf 138001058545686) (lf 14027399313) (lf 14027399313)) (node (lf 2007267) (lf 1071957876316946452) (lf 2007267) (lf 2007267))) (node (node (lf 204821) (lf 918844284206678088) (lf 204821) (lf 204821)) (node (lf 96114251527134608588390430) (lf 139651399532616) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 51133398278219) (lf 1130534359494672422) (lf 51133398278219) (lf 51133398278219)) (node (lf 2089087) (lf 7453376409769309945894) (lf 2089087) (lf 2089087))) (node (node (lf 4228112411) (lf 8043681219631762702360) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 9150620998433449492552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 193520556802128) (lf 1130525565549002822) (lf 193520556802128) (lf 193520556802128)) (lf 3244315))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 1117019159478976552) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 1103512759717183496) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 6051207673089068548108) (lf 1941613) (lf 1941613))) (node (node (lf 1187979) (lf 126450682626059) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 136351656640566) (lf 12282388627) (lf 12282388627)) (node (lf 51132995625029) (lf 138001058578458) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007253) (lf 828755799991205910) (lf 2007253) (lf 2007253))) (node (node (lf 84022336846697872777953286) (lf 1035944471588290644) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 175926223028272) (lf 125358956118106) (lf 175926223028272) (lf 175926223028272)) (node (lf 9224362949183415074970) (lf 138001460478000) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105599) (lf 999907975236206640) (lf 2105599) (lf 2105599))) (node (node (lf 15100797081) (lf 9150620972045170425880) (lf 15100797081) (lf 15100797081)) (node (lf 44535120453701) (lf 9150593979034708475980) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789635) (lf 7231754255613330292744) (lf 15369789635) (lf 15369789635)) (lf 3244331))) (node (node (node (lf 319495) (lf 3162479) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 123156845821996) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1103492968776024076) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324303) (lf 828755799320117260) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1140957193) (lf 918834384642424843) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 8486457137089800208438) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023647) (lf 134702523777060) (lf 2023647) (lf 2023647)) (node (lf 2023607) (lf 828753601236353050) (lf 2023607) (lf 2023607))) (node (node (lf 10268893321) (lf 1117019160485757030) (lf 10268893321) (lf 10268893321)) (node (lf 6644359235) (lf 16643981418) (lf 6644359235) (lf 6644359235)) (node (lf 15101305045) (lf 134703463465030) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 3422871587) (lf 954863182198259752) (lf 3422871587) (lf 3422871587)) (node (lf 1646789) (lf 9150611997831264501844) (lf 1646789) (lf 1646789)) (node (lf 15906676933) (lf 7674521149379438624776) (lf 15906676933) (lf 15906676933)) (lf 3359031)))) (node (node (node (node (lf 286739) (lf 3457353) (lf 286739) (lf 286739)) (node (lf 6778298373) (lf 954873077803057192) (lf 6778298373) (lf 6778298373)) (node (lf 927853687049044106) (lf 1130480481410842632) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577781927) (lf 936849886690279432) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 8265096202707324796972) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 1130517865612050452) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974947) (lf 7674593213570546450452) (lf 974947) (lf 974947))) (node (node (lf 5570256915) (lf 15301640203) (lf 5570256915) (lf 5570256915)) (node (lf 1116998273120780440) (lf 126456722931776) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2039961) (lf 1103486373450989606) (lf 2039961) (lf 2039961)) (node (lf 2056381) (lf 1071957877390688292) (lf 2056381) (lf 2056381))) (node (node (lf 86871821664394) (lf 112160387203096) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907571876035) (lf 954873079279550536) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967070927) (lf 1130512371275055172) (lf 14967070927) (lf 14967070927)) (lf 3326223))) (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1117009263874179112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082885) (lf 1103486371437723656) (lf 114912724082885) (lf 114912724082885)) (node (lf 136354878750920) (lf 6051198665889813790732) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 774698310208405636) (lf 918817895927611416) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055115281) (lf 9371981911925203976236) (lf 26941055115281) (lf 26941055115281)) (node (lf 6107603027) (lf 1130512368188047382) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 7674728321559367811092) (lf 2023651) (lf 2023651))) (node (node (lf 696341) (lf 1117002667811340360) (lf 696341) (lf 696341)) (node (lf 140200686117047) (lf 125358016593996) (lf 140200686117047) (lf 140200686117047)) (node (lf 52232909840411) (lf 138001058709546) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529118) (lf 882806693443436586) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375858207) (lf 9371846792941266337816) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 9372062992111659581512) (lf 1630279) (lf 1630279)) (node (lf 15101321425) (lf 1130525565817438282) (lf 15101321425) (lf 15101321425)) (lf 3440925))) (node (node (node (lf 11074084997) (lf 3424613) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 7822239236948668891180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132620) (lf 1130484879725854732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 7231799293808627335180) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695889) (lf 139646432772107) (lf 1695889) (lf 1695889)) (node (lf 169328146415636) (lf 864791191127326774) (lf 169328146415636) (lf 169328146415636)) (node (lf 1531270608053633044) (lf 1130512368456482842) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147447) (lf 882806692101259286) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856606773254) (lf 1144034160575987719) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575613) (lf 139652607492186) (lf 12953575613) (lf 12953575613)) (node (lf 6241869909) (lf 138001997414448) (lf 6241869909) (lf 6241869909)) (node (lf 17249018049) (lf 936856486981271620) (lf 17249018049) (lf 17249018049))) (node (node (lf 15101075601) (lf 864785690750451752) (lf 15101075601) (lf 15101075601)) (node (lf 1477224663142137864) (lf 1035940071595622476) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1035953273856082082) (lf 6051198663690790535176) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457325))) (node (node (node (lf 1368199) (lf 3342703) (lf 1368199) (lf 1368199)) (node (lf 59926403915789) (lf 139649520484396) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966989007) (lf 1130525561656688652) (lf 14966989007) (lf 14966989007)) (node (lf 13503584176538181550126) (lf 909828289194442764) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5435957257) (lf 1026920777309929483) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 9150566945342316298294) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 1103489671851704356) (lf 2023575) (lf 2023575)) (node (lf 25233924214) (lf 936849887898239002) (lf 25233924214) (lf 25233924214))) (node (node (lf 10268893321) (lf 918817891967893528) (lf 10268893321) (lf 10268893321)) (node (lf 15235326147) (lf 9371846814931498893376) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 134704134553680) (lf 1826911) (lf 1826911)) (lf 3383707)) (node (node (lf 11476967587) (lf 100062672109608) (lf 11476967587) (lf 11476967587)) (node (lf 14027399305) (lf 1117009263874359380) (lf 14027399305) (lf 14027399305)) (node (lf 61029808365607) (lf 6272631650169745866760) (lf 61029808365607) (lf 61029808365607)) (lf 3309887)))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (node (lf 94569074278532) (lf 1117002666804314152) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 1130488177992351752) (lf 1679437) (lf 1679437)) (node (lf 135805726941383) (lf 7305766411889671651336) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 614411) (lf 3539325) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 9150539918246993887276) (lf 7449468971) (lf 7449468971)) (node (lf 14027448521) (lf 1103472078725873686) (lf 14027448521) (lf 14027448521)) (node (lf 1007699) (lf 891794094777827348) (lf 1007699) (lf 1007699))) (node (node (lf 10403111059) (lf 1106026) (lf 10403111059) (lf 10403111059)) (node (lf 12953559213) (lf 112163608428616) (lf 12953559213) (lf 12953559213)) (node (lf 16711852185) (lf 1103490771497566246) (lf 16711852185) (lf 16711852185)) (node (lf 2105533) (lf 855785095410728998) (lf 2105533) (lf 2105533))) (node (node (lf 981871590588432522) (lf 125354526933016) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840344261) (lf 9150566955237920948296) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202699612319) (lf 1103503967650562116) (lf 140202699612319) (lf 140202699612319)) (lf 3277079))) (node (node (node (lf 872488965) (lf 3440987) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 119853881704488) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886871749) (lf 1103490769484300296) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030076801067) (lf 828743704692031500) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 918828891447050372) (lf 1116976279532273688) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132681342992) (lf 105565330604086) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 1130517865746268182) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 7674755343157132083220) (lf 2056403) (lf 2056403))) (node (node (lf 954846693886673028) (lf 954875280517398604) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200551833759) (lf 119860995244116) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610379350171) (lf 1130514568553513002) (lf 122610379350171) (lf 122610379350171)) (node (lf 140204310257855) (lf 108863999754288) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1826975) (lf 8486457120597125791768) (lf 1826975) (lf 1826975)) (node (lf 12027736542807803314182) (lf 8486457149184428113996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2105569) (lf 1130525566220091472) (lf 2105569) (lf 2105569)) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 819749697295401004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 1130496974353940492) (lf 5436465227) (lf 5436465227)) (node (lf 1941709) (lf 6272586616372495335436) (lf 1941709) (lf 1941709))) (node (node (lf 1302663) (lf 918828891312324652) (lf 1302663) (lf 1302663)) (node (lf 34638307680279) (lf 7822338321638029361206) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832804037) (lf 1130525562596212762) (lf 14832804037) (lf 14832804037)) (node (lf 17114800375) (lf 999900282413105174) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282224791) (lf 123154362876000) (lf 12282224791) (lf 12282224791)) (node (lf 12953559225) (lf 136354475212896) (lf 12953559225) (lf 12953559225)) (node (lf 6510321741) (lf 138002668585008) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 999907981276201030) (lf 3162371) (lf 3162371))) (node (node (lf 123158188507280) (lf 1008900880973791272) (lf 123158188507280) (lf 123158188507280)) (node (lf 110514274869385) (lf 8265123246295321624660) (lf 110514274869385) (lf 110514274869385)) (node (lf 1603340847750594628) (lf 7231790284410349322248) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3309873))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739125901) (lf 8412616112101741101100) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 1103472078591655956) (lf 16040714443) (lf 16040714443)) (node (lf 17114718415) (lf 7231799298206673846292) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940557) (lf 13422878792) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 9150593966940080570422) (lf 105015642742935) (lf 105015642742935)) (node (lf 14966907031) (lf 1130514568150859812) (lf 14966907031) (lf 14966907031)) (node (lf 2056315) (lf 765702099828031524) (lf 2056315) (lf 2056315))) (node (node (lf 1253525) (lf 94568200896536) (lf 1253525) (lf 1253525)) (node (lf 14161633475) (lf 9371900858127027437632) (lf 14161633475) (lf 14161633475)) (node (lf 69825364451407) (lf 134706147819630) (lf 69825364451407) (lf 69825364451407)) (lf 3260681)) (node (node (lf 12013854883) (lf 14227767336) (lf 12013854883) (lf 12013854883)) (node (lf 50033081294923) (lf 9150593986731289870426) (lf 50033081294923) (lf 50033081294923)) (node (lf 61029808136231) (lf 7231871349203642138632) (lf 61029808136231) (lf 61029808136231)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 1026932871938015272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 1130494775062216712) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892581) (lf 8191237149027105013768) (lf 1892581) (lf 1892581))) (node (node (lf 1663115) (lf 3441023) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 981879283881033772) (lf 11745452199) (lf 11745452199)) (node (lf 15101206733) (lf 1130496975025029142) (lf 15101206733) (lf 15101206733)) (node (lf 679987) (lf 891813891221798932) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 16644137080) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956079) (lf 125357748158536) (lf 69823350956079) (lf 69823350956079)) (node (lf 1117015867118911640) (lf 1103496269055787046) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1941725) (lf 936849888703545382) (lf 1941725) (lf 1941725))) (node (node (lf 1279072873453092876) (lf 139648178307096) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 125907840311429) (lf 9371954905720602493000) (lf 125907840311429) (lf 125907840311429)) (node (lf 1843297) (lf 1130514570432561222) (lf 1843297) (lf 1843297)) (lf 3424537))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 123152416636968) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323589) (lf 1103496267042521096) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133265261609002) (lf 7453151215494289850380) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 385055) (lf 1138728) (lf 385055) (lf 385055)) (node (lf 450611) (lf 119858981978166) (lf 450611) (lf 450611)) (node (lf 1728659) (lf 1130494776270176282) (lf 1728659) (lf 1728659)) (node (lf 1728691) (lf 828752501456273430) (lf 1728691) (lf 1728691))) (node (node (lf 116558434312324) (lf 112159515033676) (lf 116558434312324) (lf 116558434312324)) (node (lf 1144019871287591070) (lf 14227947604) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 122610245001371) (lf 16443179056) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099733975230) (lf 891817184522125360) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12819095703) (lf 8412697165899917639704) (lf 12819095703) (lf 12819095703)) (node (lf 15503777987) (lf 8265123241897275113548) (lf 15503777987) (lf 15503777987)) (node (lf 7181475939) (lf 6051162634893771505672) (lf 7181475939) (lf 7181475939)) (lf 3260711))) (node (node (node (lf 7231862348606289805445) (lf 3359083) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 109962706092076) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1130507969470382092) (lf 5302214727) (lf 5302214727)) (node (lf 15906480301) (lf 7453223273088327909388) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695903) (lf 1144008872412823596) (lf 1695903) (lf 1695903)) (node (lf 65424633159703) (lf 918834386655871030) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827027) (lf 1103475378200330276) (lf 1827027) (lf 1827027)) (node (lf 2089207) (lf 7674728322658879438870) (lf 2089207) (lf 2089207))) (node (node (lf 153933305790484) (lf 1144037459715145824) (lf 153933305790484) (lf 153933305790484)) (node (lf 5033730115) (lf 139653278580836) (lf 5033730115) (lf 5033730115)) (node (lf 761933) (lf 138004682096688) (lf 761933) (lf 761933)) (node (lf 3252619) (lf 7305793463174249873470) (lf 3252619) (lf 3252619))) (node (node (lf 2617548835) (lf 1116987273641295912) (lf 2617548835) (lf 2617548835)) (node (lf 13490512009) (lf 8412724220483030745172) (lf 13490512009) (lf 13490512009)) (node (lf 1603340847750348836) (lf 8191020976244990836744) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3424565))) (node (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062952877763674276) (lf 7822338316140471222316) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1712209) (lf 101165002874900) (lf 1712209) (lf 1712209)) (node (lf 1144045712428351662) (lf 6272631656766815633428) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1204243) (lf 14227767303) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 9371972910223507357750) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1745097) (lf 1130534359360454692) (lf 1745097) (lf 1745097)) (node (lf 2089211) (lf 855774093315014692) (lf 2089211) (lf 2089211))) (node (node (lf 12416393353) (lf 774702705905336344) (lf 12416393353) (lf 12416393353)) (node (lf 55530236715075) (lf 1116998268758081600) (lf 55530236715075) (lf 55530236715075)) (node (lf 12913288357382577569822) (lf 1103490773108179006) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3195149)) (node (node (lf 8338730055520019054755) (lf 15435874344) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 1117012562409242714) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13208400238163494748198) (lf 101164196954120) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p36539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42146535087818a1e243af8795029d421603284550d6e1ab4842846f09f542161489069210703143c682b70faf1d943eb5081994e0694663507f9ef21a2a83ed07b19ae06b464a507b834a06a465c5079800e0ed2310c621011141de0498095198141a607880ed188141960f68055042d4186152809920ba01bc19e870f0e161bfc35c86b704fe41a40da833f06860d1417582f701ea038c80a9061155e04848328d2f194e350c6638297034a024c22a80990d6e1ad4032900b01e203b46b88c2d009611ac23680b31f5211041bd50759982069464f50659a8641946744aaf81322aba832c2611a5d1e464438790a0c31bfc152834305d641940259060a0e7012c05750718c7214bc51b503b80ca40ea837c15b01092ace03e80c515661dc2836c2a500de41ae1758238a0d30074832506790d61ea2832c70f0e160a9404c905d04fe418e07a80aea0c333a46a18249185927fe37f8a050cc627fa82fc6ff13ba278433189daa0bb07d412e50538bda0eea1e7c2d3068a416219ec33d079e1c3c385827f054240f46bc5005851a019c37f80c520161e241a2875f06761ef4169822c867b06d419e901519b2414c1e782731a7a35e41a8901919760694802502ba0561ee219ed0531abe015419e8d27048e31247c98d78867b01bc15281ed067a08e282dc2a506011886310821ca0b30acc7dd822ca0af221c3dc505580d60212829d04f079d414644487a4a09f1c3c385904d85060a1c04e82a12091412e143904983de09727c1c4170e021bfc7e08439086636a46ce8db900d211641ae83c7208a36ec23a859d0b3e3e0a823c8871005411622c80690352410e06287890ebe201c1d95041818a1e9481fc8890f0d0f3e1e78d7891bf1ae4356806d00de0c0446f43cf879e40f637f81b506a20cfa81dc107207303143c4875f206f1e540a450358376400a1e7c3cf203634f406680d31abe09841318cff18e240ce02a80aea06305e4042502f8f2e21ac3df502d828e01f43c8902b910e1dc21e7cd791abe06d44e683cf0dfe086467f82431a4e40ac1758342a05727341e782a51a4e357c121821919fd406e04e901aa05310cc2085005a05203fc08390049f47027c7d1502980ca1bfc19d833f05a60a24152814f1a4e1e640f2822d204f1d943e050259f8213ea811c17f00960212810c89d203f223c430501d8f8203143b2878ca01b1c04806501b85420962110cf791b75086610c801d0441406637f82ed202f0d4419d50158e02404e04d8192a023026c806500f83ca08b2806c117032d402e1599009818a1f44559c8870f092abe02980ae955b1c04232846114fb36a47e08db291bf1bfc06b80d90685236e3b58cfe913f1bfc42dc0cb019a0d0a407c06f0edf0a943b5c1ed04711da6035808a8d4b136c09d43cf879e1bd46bc43cf8c560f3c37f8ab515621bdc18d86a51892277c30f8aad0b861b443b5885b0ed2227c398476ba01217f2352c8db0d4a1daa1e7c6ff0dee0c6c7b583cf0d9a187c557476b8302022a352c70b0d6a1a9402780510bd50f3e18d86f71ed61bfc3158a7d1566237c38587090dd621e4440876f0ed6215c407861f13c22abc2e185fd20123fb4624870b0d6a1a946dc83cf01f60df4044804f0bd540261238d5ea00f007c0188216a00b3364801c7012003026c0cb4f6b8d963daa19ec2eb1af10cee19e80dd06753ffe06f833e9fbf153c7ef4ffd8e8e19c439e4ff183ee07e4360476d899a20bc377876d11053f8e3658fe311333fc444c4ffb8ab2168a7fcc15306013fde36686ea9fc71b2c7f14ff590f63fce44787dc9fe31dbc43c86ee9fdf03f40eb4fed88fe1a2a7f5c12305993fa6423876d0fee0d227f3c6cb0ddd3f960f980328e671b4c39947e791361f9a7f1c6f90e651f7e3ef83490ed21fd27d2c2cd0e0e3e943ef4fe1857e0b327efc4af09993f7632b87249fb70afc11382e09fb3128c345482d90fe20b27ebc6ff0dae1cf23d0c76d0f413f467e886c09fab21fc3ef4fd38d021c927e8c02d005e173a12ac2a104a93f3e14f82569f9b15ac32d839b089116862d08fcb90fa21fc4224fc9803600bc1d244f189ee13c40904fc780d63f161f9808a9f870c5c5304f7f86e23dfa7e0c09f08e60dc420a4fbf82c6044409a4fbd856a3eee3dc88870fa13ee637f874b1f6f0c5c3924fb5819e037c0e94fb380e21b8c1e14fb190123ebe43587969f5b01c42398fab8786180c30686c09f53035406d80329f4f1c1c4278fa590fe22420f9c1f103e61b027d1c47508293e8637a8f9f8306147a7c5c06b01fa3e2a7cec0f90366059c0e84f9b88fa038a7ccc569089d3e5e22b848c9f2b03e40d9816703a53e4e07c806b02fe02127c2c0f91f093e460bb851e9f1f15a422941db8192035c0eb41d583b6032c0ea4f8d80d63e2e1f880889f1303740eb4f878dfe2da27c2c06b07d602227c1c3b309123e064018887103d3dfe04f8473081916e62dc85b30e493df661e852f18893dee0db81d103a61d542d487249eeb027c1b58f7487a311b403883d106d20f0a7bcc1b71eef16bc237859c9eeb10bc235840c906714cc38388331117226c4454f7385460962320c6fd0c960fe43204f718dda17647b7c87b109b223c42647cf8e0e1f3c43888929edb15a43924f6b8dda1cc47b4c8791ecf226c44c4191823e06427b2c6cf0ddd) (ReplayFast.packedGroup 6 0x26e2818c3c91999245e376887d8e0e21ec447888c8edf1ab435b816b09f5064e04d903482c740c416640b3922e064c3b78c95016604440b181b302b102ce0c9876f192a02cc2748cd681671dbc63a870116963e1c0599105162215c45aa81cd133613f40948b3e832721f448d81830e02064c66350318fca1fec4428fe690fb2b1405982d9122e4414588831b140221f43b78c75197e442466182a7219208e460b81ed049232f243ec99b0e1e1c240958b3f0a020c441ac40b3816633243b7c7011236064a059ca011236245c059887d18ea049c097899b0a062cfa059c70f0e1640646638cc30ede32f41038243016632fc13f82a520b91dbe80c8cc3113e1dbc02c8cbf048e40c460b5023a046341a41ac88f106921f6380910c8ddf1fd443f887d0ddd444e43f887ca2231e3406241938362064a887c49b059944360dd81929057223c415510b84ba34c2882d1051f0d442666c87010dfe1c243858f870e5a41fc66b510785b22b12882c31d1589440e24f868aa203403c18e82b8a1fb026c87e50ff83760d0a87ec25b04b200b406e9002a1f706c480a500d83724032870c09b0e0240d6089819499d303d4557408b8116273246fccc10c72334a045c08b0c4202cc6868243048e33a461680f90e121c2c7c6868a811702cc35c86ad0dfe0aa40da834311be0c044e68d0d0486091c6748c2d009e059c0454f7d9efa305a46fc2a90dfe06d41a180b311be406c17b860b0cfe08ec22a847108fa00b481a907720fa1bfc1a182f7067e0d1465380651a5e35c414580f12105435e23880e2a11f0a2c1468d028447019469d908f035a053a059c0b30446408a864c04d011541d6232846121ad417e37f81bf05da0d0a81ec0f320e540660899034a02f1bfc80b408b80d61bfc042808b019e189433f501786860c1c19f4fbd8cfe182427d479780da06fc3cb46698dfe19fc22a9082816702cc111c2a9207902ce059866904453386235868a8cd3068c334479785da0562334c17f21c1088e53580b3067a406c80c903d01a6038411190c920e9088e146822300ce1c0435a86ad0c7219a4123905f0bda18747e08fbc8cd3068c3808c15187a069420a8c17005e400a059c33d051a019c80d901921da056c670901721f6091c0bf8175182a308c608809503ca04040a3879710d61f24334824f21a202ca334c0670f161efc0628669046543ee8768ce1067a0a3411180670e021ad4356905f13ba22e430e86671f8240240bf80b2a02f1bfc1699016a1f3031481f87c499c31bfc5374c5399c2314c62b50f78e161c247f650f581e60212879c04f1f8d43c603580fb07e202323afc7011a6e3f0469a475980ce0a4406287890ebe1ef43c287590fa243c2802c09d0542096412e825f03ba4012878c6ff201e0b4c19d90ef868a0ae2876c1b5207a0d4406681d0a1d7420480750e990ee1ef2873c107210d439607680e9181d02ce07680b30c7230f2871c243048e306a670c26904c63382870c35101f20742867c8770ee9431e3808c3d1f8230e284cc067048e431a811d0190c424264811870b0e121c0437f8c9d219e06b483f8d24a133023c0498095197e340c0dd9098a04703940768c1f00d6408a867c621193a433c19e90d905221bfc1a8833b21bf0b4c84350dd80ca052286dc6391a394366380846308ce435e68e8fc11a31421e0329086a04703b40748c1f20463152867c0ff020e433a86ac0fd21a716d40ec50d181da03a48349029181d433e81a8cbea19b037c1a14c658e02027c7e0841118ca10cc6d150cb8596126e7fa86ec8167406c07280f101da03a469c8c2318ae06d41a8806b02fe012c04380990166126c0ec50c983764052629c26118a5431e01c807c8fbb1f7416550c58dfe1ae435681b5207a0c041a150c39a3a17dc6cf50c1a11a02923bfc8890efd402680482b4a17f0b4c80750bd8e0232fc66985f71f82333a445c6a10e0e222c43950bb9b4613dc6db50b991121f12840d0810f7942de033909e9f7b347461e909f01da3ef285ac785110e1df2859c057016542c60748269056941ce04c9072a05311ac814507988c6119c6cf4767901a03143b3878e8ecb1ee43e087590eca1dc44059078a15f1d7c856c789018942ae06287850f121d643af8771100e41e683c8080a1530d7406283b50f12429e43b8806a14b1f0441f880aa147019c0348d18a14340646ba509f83ca08ba84ec5f7213540a604c87012051426e1b183baa133400c150802d04b9425e033822d201e077469582a104b94256380846308ce41866a98fc11a9d403604d900c98bb3f046d346218c42413c80d906118ba34ba849c7010dfe11742348d391ef234ea847c0ff020e40d46604d43999e3f046694c5d9a860cf43109061209e0a9437f81b506860b4c17b908f18b9424603e8003028d3e360278f8ca11f329c037908f034a041c03280e904c60a5c04a90912126038c22a9086a1271c2c38480fd0d15424604f88d90c7235b2847d015198d42363bf908b91121f4a6a1d0611a8541ae04f846b01c54186152903c8c430a94037906103da41ac0da8620a10b42140625065a0ca0312844c8770f2942163ca908190ee1e22832c78b1f5e051a310c2a501ea41840f6805501324174037833d0dfe0cfc1a180e3068a0bdc80a906504be41dc11d90811a8607b403786110c42)) (q (ReplayFast.packedGroup 6 0x92413082b28167071c88f862122c243ec83b81a301be03440318701016633640d981b7197636ec0838aad018a1e1c3c4888910ee1e94403818d0a5e36cc7e084151b520d6c1b583b307923672059c06321f6071c310911f22c2450483b81a301be034438080b31f0e18cc31c863721be03143c48877100e44148128cd31f821054667903186b60dac81883b2a20b437c3968663036e037c06880630e0236bc7e084151b4e0d6c1b59130a1bf1c04234916aa04b1bfc3808b4f21f6071c88f90770346018c35686f70d6e03143c4878b10ee21ac40387ed06520b4c0d981b721be154c849852d204a36ba873c26114dd437e0e391431965424e16e82d711153e1e83b81a30e021ab435b8cc1212606cc0db80c51a761e2c435883b194e452a059d077034602cc88282d31f0e424c0d990e7193d3e1e0d187011f0e1ca439690df22d21f144448787018a45ae23381b718b945a612882ad1401437e3808b4b0dee118c2948531018a1e1c44487c504a609440f581e921bd450688f90770346414e0db8cc91b1206cc8a08ca9018a041c3c388890f4a414c297818ca1bf0994445505383464504062878910ee201c86f9052a0f341e46d4845f1b6545963c280c4a2c740a46c15161a2920a3c69841c78366071a8acd077198207946564d438e0211842328d42a2af18246a751418e0211842328d831f823602899d13305360a7468851339a4e0a646c54c5d98ba36ba898d1411b3141d612f82b4a03b1dc48b04ca78e5a14bc2bf4ca38e021bfc6988d370e5a14bc5fe4c9d8bee450264cc2db05aa222a639c6391695071e0db81c721f6068c06e80d100c6325464e8cb9012641d48998c73193e097401881ef193209146518cbb053644c406f80d70bda17dc65783dd0785328e0e390fb192a06dc65c80d101be03746398c9f04ba32740f78c99048a44cc83a80930346018c37f867f0bda328c6568299194d32b680e822e98e7071c0db8cb92266327483a90fb192a024c0d180df01ba018c37f829318e632ec33f85ed195a44c611787c1107e1e340628ca381da328a656c247194531ce0e38c9d036e32e489990fb192a037438086ff18e632cc297863918021cb4653d0c5195131ce83a90fb192a024c06f80d100c61c047e08411082a32bc20b802f003e0d6c1b585f7195a00f41e483b51006201444388890ffa1d6c1c48015098a040c6398ca7221705d409b507581ba03440ee81e504ba327a7dec1a32271071e83a81c71f7941768af82309f7b41d48ab8fbd048e351a7ded0fb22ae332483a910b028203740db905d1f7a018c8ac91651b1644c40769162a2cb43ec66480930282068c23491652261459e31c8d30a2cb0a6c03180ed226940ce1308c5f206633b28b1c28d01be037437f867f0bda08bc8afcfbb05713ef60a08fbd0d721ab48ab830522bd45861e183c50101457e6b1834503061bd4187515d911e21d643a86a0a2b3442c08381a300c6456489c822ca2b30a346a351578282037486251398f8220fc3cc814ea0bb43146c44fbda0ea071e0a086b90d5a0c6c16c8305038e06dc4f188f1848e356a0e3c2d90532050487d80df01ba1ab437f86b70ade071c478872d1f7a3362478c6ff11e215bc0a090fb0346018c38086ad0d6e13ec7e08cd308c244e406290870f12003c43b87bd20ba08b289cd0fb01da330a0e3d139020e024c0d186ff159215dc2b890871582071c282898300ee2ae283ac14121f6037438086b90d5a1adc65f90c5036e0c146888d2520ea455c841c7010dfe44e418e8b4ea0eb06dc692907501ba05048628d1121f632fc04981a301a2018c8ac8d0304b2097c68380ed051e420a8adc7011611456606e8141218a344414a81b71a4a41d468390fb197e024c0d180cb01a2018c076908304be098c1308c55206633728abc52f204a34728aac17d0269454e0318245007601f28a8d0cf0fa9442e06e80d103ba0794885514f89ca36028a6c5ed0cfd417687d905ca297409469b5149852a0a2c6a351478c3219fa83ac70120e9451614e8d3ca0a7037c06e80d701a21c046c18fc1082a3604018835b20a609023b5c0dd01ae1daa46dc2d301ba035c46d514381be037406b80d100c61c047e08415195e00c41ad836b048232b42f6914187920ed289fc5ed047544f606f80dd0dfe4246305867ea05b018c848883f0f8208b400780052059424603187790f32424289dc469155942068408230a2731c0455f513790d61fb289ac0c50f0a221c3e882b8a2671c04230846519663f0465751319a8e0b646514b11a20a2c4281fc015018a40fc3ad512f8f1a09343e5c83f0f9544b66728d2b20930274824512b86a20c52894c1ef0505449e0888796a24b1fc440650b5a16a0312891c05504e607bc10b51218f0e031288fc09d222941b60f6906ca23b066462f5117a19e1e02884c0950499432687d80b28fbb223c3ee4fc5855a0d2a63ac70f0e160a1a059d11d222e31d40598c1700d601347e240b3998e447437a8315068a28040598cc3198e43246648247197e0bbc64a81ab049232f488b8c7500b207b410b825f051e03b403189192212182c1538668a23b445c63a817d198d446e41287f10f05445e88b8183198d432617590c8a233444c3fa5117824e266a88ac1f5053e0972886c87b1fcd432665f905d848e330a81ac127025e) (q (ReplayFast.packedGroup 6 0x445412c825d1a4a097c0f78cfd048a356c14681892011052641c8daf1b6e0354067847b1b4e0d8c1e581491b12062c69d825122e641ea8afd15f201d09461e588391b5e03bc049806322f6115c12851819b5e115c077809300c6201c43b8789018a45ee1458d5a831736dc077809300c6445412e8d2503ba07bc67e8245007602043b888870eae062c00a4149907211ec6d383cb019e035422b80ef0126018c0d381491a760a54128c0c50f0a1e1c4438889103e1f14245841707f2106420e82511b3231bc859c25f21650526031911504ba34940f78299029233f241cc6851071352e0318465215e352a89fc0ed01ce316a6a5c063100e1ef41da83c91a2a352c0f28247045d40de29781a90126018c8a58d2b0ebe340c69980e7006e11941239180907340dc154828901c2034c29787011072450c6c18d87082a0d6c46d4839a06e0a9c14480e101a61494296852f0352024c0318701107244fc7e08411082a105c1ad836b22f634846ab8da31b2a091c0768465007a46061e480bb817603128bdc1a90126018c077845b11b603146c78785079a45e6443881f091545be1e4876aa27f018c37b8dad1aa63474077845b03ca091c0628cad0f0a1e1c3c48887111221dc3e887c50f7a0ad4129822d0c9a170c64c4839a06e0a8c06c852f035220e281bc685206d43163809178a06f02cc38687010e1645ec81b809f227d40de37f917b0cfe40dc2978d8322de182c862517ba06e14bc35686b708f611dc8b784faa06f1a1481b5179813e45c620a802522e144f604e825d004644f281bc0b30e1a1c043859037013e11dc89fc411082a00948c15037a06e0a548bd852f0352024c03186ff228a36b4077845b018a1e143c38789110e222443b881f0f8a201c3de913f0cfe17b48c08d9f155a347416c81e5046544fe6d6845b01de035406d913ea06f14bc0d480930e0240dc8bc809f08ee009420a517b8a5e02cc387870b00da45ec238913d22e234dc6a980fd01c60264634828304c623528b8c701013e45c4208513d8e1e1c2c04e825904ba038c0f7913ca2f701b4059870d0e021c2c8bc829522f6027c23b8411082a460e071836b01ea114a8bdc52f0352024c03186ff1b5a03bc22d80c50f1221dc403917b0cfe17b48c086091b3d460622d917f80c60f2c1dc517b812614bc6d680ef0352018c22d80c50f1221dc403878711121f143c28887103e01b406a913f819e11ec6cf83cb227e45ec126517d80220eca89fc06303ba004c0f283b5227e34728bdc70d0e16097c8bd80af016a015c224517b9b5a116c38686ff0e16113c63480a3166a15c424451798a5e06a40499037208a20e641c875ea06f36b469b845b013a445412e81c703ba07bc81b5177804a038a8bac261011545ce82f8d74a2df360c154916ea2e3128c071516fa0be35b289ec0f7050d411604e82a304ba00c43808477082940de03186ff1b3e36b468e8cf708f603bc22d8299048a19fc2f68cac90731194297809301661c34380870b038e027c23b8411082a00c41ad836b08a620e407a88db01c60a8c69c41c780c634dc6d6809d222a0a8c07781c691b7024c07783cb208920e6144828f04ba34aa0e3c25d079634740f7829919ee05260628245007602ee3c490cf010102ce87d80b301da330c05980ef01ce03b40e380df01ba1c040db88db18ca45bc8b880bb029236bc6398dba829302ec8b780b301ce03bc06f88db18ca06d438086ff16962d3c0a4872d227905260d190fb038e447c83b916f0366037406f80b301da03bc46d9171228e1e9c43b87951976041c6dc8da900c61c040a483d900ee2c6a05dc0dd01be071c05980ed01de236c8b8911f1a7a06d469881b71a761cb40d98c9f020e34e469a916f0176068c03187010dfe15fc1ec8839173221dc03b9036a2e32ab46a7516f91b6037c05980ed01ce03bc6328d530a5e02cc0db916d81da356a8b5cc6f205236da8b4cc71205236e2812d0251b5d458e6c48d8718be14bc8b1514b9a76315c69c852f205234da8a3ccbb020e06323c7cca919660ff485547298f1e03120f4c5530dee1bfc31c853107fa2da4128825308021ca40f45145997214bc6594a7d8e0229f28a1c7011b0236247e0852f1b0545063af852f1a7544f631c8d82a2631cb42bf5105882e104286fc61f04393246648819918dd237e86488df19b142ae31c8404a0a70a548a250258ade0ebc35686b709f53e1e3c48877100e0d6c0188063079244fc1da41eba19e208a059c1c7016607ac6a3913d0c4107ae0e380b303d6425489e8d5e83d7071c88f80b31a560a5487d8cc320ee068c06f80dd00c61c0437b86ff018a1e1c44487a50f8a204c46d8d4f1f82354c1fe8aad1abe18e45b48b4b04a6094420087290a5214c40f4c1eb03d2194c4454aad8dfe451a1fec2950022004c0c683fd04a5236e1d786ad0d6e06cc0db84fa8167071c89e80b28ed7018c85540b3a1f6071c88f90770346018c310916120a602cc0e3911f0c42458446d876b08c6437a3b5c1b7038e188488f91610166236c87d90770346018c06287850f16221c43587d10fda2ab43968d3b06460b4c3b58f8719f92ab687d81c7223e41dc31091610346018c062878b10d61fb4059832491b743ec0e3911f20ee068c0318d3d036e36ec55680c50f0a1e2c443886b0fa21fb419188db1f0f) (ReplayFast.packedGroup 6 0xb4c1a28cfd048a08b43dc88870fa20acc6ad42658292088c6dd84630126018c0d3829d018a1e1c44487a50f8a204c132911f03d234ea132c149044636ec2318093034e018c14e80c50f0e22243e28d2504ca34ec31c81e504a509961118d25029236ec2318093034e018c29485311ab6091c13245ef8bee0eea132c09d053a03143c488770f7a1bdc804825f04b607740f78cad045a33f42fa85ef05aa09ac44542238292099411187590f1a236c07380ef0c42458a46dc223029209943ac878d0a4a0a5c04f913b0352024c0318701018a1e143c4888710ee1df440f88070c42351c8a188db1b0e32748b14c9984c6326246dc09f00c61c041e5848b082e0ecc1ad84128f1b06a40498ce1013e1c0446d80e1082a00c414a913b00c603146a5878b0f1a1cb4435883f0fda21b4194866f05a601bc2f6823c9a9744ec14a8063018a1e14443877d0e121c2c6af8fed013e1c048b48db9193b098c2358c99a20a14b23acc26519c20524132822319323e0c292809f0e02038420a836b06b60a247e0913b0352024c03180c50f1221dc4038c9d0eb2352c2fb8d8a993b052429280632286344464e8d7c9f07092c18d82aa9b17408c68647598a4a360468c87591a9d32660a4826511b71c2438580b30d1611ac8624325a2ee1052111c70104ca3f0405986ad0dfe1adc1928223223e34c415287fd86860bdc27d422382920c942928265013e44ec0d480930e02088c3fe80e105120a8420a91431a22351c1b585f701da091c8b78d7c8ffb088c0a482650e02027c12e8031082a1e5623591708a4b0cf46c54223864a09940a4913b0352024c0318d3d1a0634c414d87950a4a42bc1114795829234f4681829b2282099404f870101c210541ad836b11b640da111c79501661bfc1a182d30446327c82f8d2e864b099404f8149227606a404980630e1e1c04385832501c20a242088415082e00c400f835b06d6326488f91411a6634ac46d803d079203b48a580c501421e1414188870efa1ff4052838b18a6174410d4c9984ca0c94070828901b23264670c0ed01de44fc8148d5699330524356870104ca3f0404f841506d600bc89d81a9012602cc03186b7018a1e143c5888710d61dc43f686370e5a0ca416984fb02d605625b2c5f7124118de0318d271b52357c6ce8247007a0f24040432584ca027c0a4913b0352024c03187010a4a0c94037911f2282414c06286371eea11ac6998f87082918de88f8d39079644ec04981a900c6414c062878910ee201c3c28887103e45fc2f6806f013e1c0411d8031082615f620b848a8a4b027c05980e501da039c077914b04ba008c071846b1aad0c960a4831b22661c04132809f227606a404980630e121c2c0628785110e1df4192852504ba00c467084148a5b00dc05245258e5a0524356870104ca3f0435a861d0dfe450468185f716c90c9604f809301661c0469e825904ba097c01881ef082633fc20b8f830076029463842658a5e052489d81a9012636cc1328c991a6e0c946c182a523064602192c52f193234dc1328289019a05246d985250a5a44ec0d480930166018c37b86ff0e5a2da431986371aa603b4062878b10d61fb441d8329064a0d146b69093228a05a40ec859f0af932661328289019a034c0a4852f1b6644ec0d480930166018c15091151b0634746a9872d01da03143c5886b0fda0ca419282d9068a45146b6816903a12486062878d107e21b43374265a2e605242978db30a4a14b489d81a9012602cc03182651a6e0a5c80e89211b06460c06287870f121e2c444887710d61f143de87ed0c423262490c6ff0e5a2494490902581fa038a80ec1490a5e36cc1328d37052e44ec0d4809300c640748c180c4a03b05242978db304ca34dc14b917301661bfc3c488770f7a40746c1834305a620e43108d1ca03b1e2c43587ed08da367c0678db3052e06a43968325204a0d146b6816921a509960a4852f1b6644ec0d480932306099480e518381da354a8c0cd1d1aa61d661238758a2e705248b8c7090e161a2a64cc29701661bfc68e8c991b060d0c1698838993334740f282970352024c37b872d049a094c194864d0c6e326280ec063013a445412e8d1d004600c40ee81ef053633dc062824500761e1465688870bda4074861483980c6403c1238d5284cb036c06a81490a5e36cc89d81a9012602cc03186ff222a097468e802d03ba07bc14d8cf7018a091401d87850f12221c43b87710f7a01f4116815b05a605641a1914505b2360a0a4c0930166018c38088390292027c7e084770822411420a8da7082e34ec1ad836b1b3200f41e482651b6e40a463780e71f020a241538d5b1a4a098c0f28247049a020486787c69f03027c23b870122e10996049806301de11640c48289054e0aa46ad8d251b12091c0d380ba8313116407786ff0cfe17b42458f8104a1052634288391b5e14a4298809300c61bdc6db80ef08ae052414482a705520a8c6ad8d251b1234ec12381e5034e03143c38789111221dc3e287bd2012094c80782650c7632620a4c8391b5e36dc22b80ef0166018c37f8149031234ec8b980bf034e41ec6c48343067e0b4c17b83451ab634948bdc24722bd45ce37f867f0bda20e46d7918122e6062e22b806306c6062a8b9c6091b4d0946031818b87960ed20c4c8391b6e03bc0498063013a)))) (q (q (ReplayFast.packedGroup 6 0x105c68c8d4f16c2091c01e8063079a02043ba8877104612422fac86102921bfc31984750bea119c22c8cfd19c21ee604f870108ea10541b5835b005e009437f80b30b3a104424f8295012602cc0318d211aae36540f28247007a0f240408771110e1d5c3dc8015201e040c08382d3191e32dc0ac81651ae133f638081490dfe3de46dc48618e02052437f80b30c6611d42ce859f013e10541b5835b0822105c7e085f5052a069c0498063018a1e143c4888710ee1df440f880710c2363c01e8d4f113a319413180a4913b0f34244486180c633f41d983c90b563652319c1490c6621847c1889c955b0a9c5564f83829218cc430845709ca366638086ff16c33de46d14861875e117c22c8b6120f118ce2fa8295034e05240498063018a1e1c44487a50f8a204c319886103d222762728d9e90c318cc2fa8295029221846cc8f811fda22741328d9f09ee32ca7c0c6ff19c136662728da8913b1c040a486ff016621842ce859f0bea0a5404981a700c603143c388890f8a1e14443881f0ade3fb40f2825307f2099444e8f970d0a34ce85d8cb69a2b018c2f68cad048e455a44ecda909ee32ea132c1a701260992430c47908fa36a2319c5f5052a024c0d38063018a1e2443b88070f0e222440987c50f4a05242b780b30e021bdc37f886103d222742ce88330c660eca419c3cb0b5636b2319c7c50126004c1b282530aa618cc419489d8bea0a5404981a700c603143c388890f4a1f14409886103d219840a4846f21ee36b20f4c295034e024c0f4486182921bfc430889d1b6611f4670489d8bea0a5404981a700c603143c48877100e1e1c44487c50f4a052405987010dfe0ff46cc80e1054e16741d983cb1a6521862fa82950126069c03180c50f1221dc3de878711121f140a4856f0dee1bfc68a8d1d1aa607941238253049a427c32685c30c7a17e4430888f113a1cbc5024d158bea0a5404981a700c603143c48877100e1e1c44487c50f4a052405987010dfe0ff467e8d151b3b16b42ce4d998bea0a5404981a700c603143c48877100e1e1c44487c50f4a05241fe8cfd0166018c38086ff1a2a16741dd85ed0cfe34ce2d58db89a2b11bc23e8db899fb018c7c145f5834e0524049870119fa0fd404f8fc108ea104420a841700620dac2fa8cf3222a411412d825f1a2a29f468c8d4f1b1e1174123803d18ca43047c34d158e023f0423384591b3a45a431b803d222e0292679c7010dfe0fd43af84591ef234e22fac70108ea027c20a836b06b600947e0831b00c617d488a9045226603143c28789110e21dc3b888070c6e34546798d189a2b018c1d983bb079217dc68a45f58e021bfc05984750b3a167c04f841506d60d6c208841707ea018c3af8d330bea0f244018807110e21dc40f87890912031469c82891f02414a67ec149038e33f4272907899fb33f414e81a70292024c03180c50f1221dc4038d99223e34dc80e902389ca34d280ed11f00c60d8c80e85f58166018c38086ff0b3a0ecc1e585f4a03b11bc69c8f8387960eca6ccccfd029223c46cc8149034e024c7c18fed89ca34627c1c29d00c603147c180d909ca33ce04e878910ee1ef43c288870fa21dc414e80b300c6353c1238f8704be096c01681dd03de08b467982d305b2454c657815b02b13e1e14e82b49f07027412c825f09ca1e1444387d1053a353c12382b49b330a7404981a700c603143c488770f7a201c1d78d991a3a430c6a98247045e004c1dd4d998126018c062878910ee201c05987010dfe0d8c2f78d0718f203842ce83b30796352e2d58d2098f302743c388890eb61e1444387710126018c12e801d005a07740f78cdd0076092400a807d0102040c0ad83c918f21a9468a45ef86c6018c062878910ee201c2f748f1853a024c0d38063018a1e2443b88071a6e340c6a58d3509ee23c26a5c063213933f60a481c706361ae43568d3d1b66027488a8d2719fa41e41fd84f7060a441c65d4cfd9a7a027488a8d27063644cc0d3809300c603143c48877100e33f46d484f704ca32ea67ec0b30e021bfc1b18cfd07963ddc6dc4cfd80c60eca0e3c6ff08fa071c670c2a72121071e3c681c709ca327664c8d9f08ae1a146d14c9988be11645b0c6851b591e3614782991a0d071e23e81a70126018c37f80c50f1221dc40387bd038e2d8469a878d054645325b0c47d034e024c27b88db1a0623c61328c9e91b71bfc15186090cfd1e360318d191a6a353c04e82a304ba091c0ee822e838f1c0437f80b308fa167403181c706c60eec1d985ed079619fc15185f58b5634e20e3c685038d0996083822385b2421a0a4c7010292088c1328fc11b4e17d446d876b1b121e34850907a8f1b36ec3c6829708ce024c03181e50bee23c4656476b91b6024c0d3876a91b7039c077916a8ed736ec14b87011f82369c233809f00c603143c288870efa356c87b8db7205211ac64c8c6e8beb05241118dbb0e0209947e08da708ce027c0498d3b222a349414d85f711b617d46c481a70ed5236e111916c8ed7027c88a8d2511b61c047e08da711e21daa46dc7011f82369c1e483cb1b323dd46db4265844645b413247598bee2d82132c149044636ec6d782651b1217d469d86390eb21e363108d248eb3088c6ad8247140117d605980630dfe027488a82a12036349412e8343067e097c14d81dd03de) (ReplayFast.packedGroup 6 0x43615d80b30dfe04341548343021e3e041758d68821f043c20d8833211e0a3446d8d18883702cc37f82a906860b4c049806308fa11ec68c8da7048e0a340d49005018a43ac69a410f9a9e11ec46d8aad1066200c695410d8576052404980630e021bdc37f87d90ffa447c7c0916108fa11dc23d90c11b3e369c6c08d35018a1e1c5a58b4f111218d431d872b0f4a1f1440983fd031a0ffc087810d08351ff615d87fd034e06948608d8109ee32a23fec2bb0fb21ff404980630dfe21d46c08d1111b6091c1468d3103ca345433f80d3019a402412f8263206521d615d87d90cc2052404980630e021bdc37f828f018a1e1c44487a516962d3c0c6800f021e043443a8b490b861b442fd8859a2ba216243ac6091a2a34623fec1490126018c06a80e108fa11ec8608d191b020a6412380c50f0a1e2444388770fa21ef480482b904be420c12c82d3201e34d23ecc6610292024c03187010dee1bfc6a38d4f034e3f0423d88db1aa62ab46958d070f1a07945a58b4f1a2a031431d8b490f0e1b4444485fb0f4a21640c6888f021e043443a42bb88fe1c2438582bb0d1512461d786ad0d6a187438086ff1a8e341c6af8d5b0e5a17dc5fe42bb85760f2c0a487010dee1bfc330849106360aa433f86250c462e647b58b9689230aec7c080b30e021bfc24881a7218216742cf8d8e89230f2c248809300c6452482944918fb212443c6828d1a2112463ec82bb0796024c03186ff018a1ff482282a3229a12423fec09300c603143c388890f4a1e1444387710292340c1238081000606323ecd0d31a8d0aee23f87090e161a2c15d80e101661bfc23e87d9218240dc83d47d988fa0aec07083af01661ab437f86b70ffa11dc049806319ba4524062878910ee201c1e580630fb233846c14cdd8576447c1e590f6857711fc384870b05761a2a41ccd4710c2357a15dc0e10166018c37f847d057602fc0d490c11a4a356c19f8343048e0d14169866922be34ea334c0e101aa097412c81dd04be416215dc2bb049619a484788038526341a334c2bb01661bfc07090b306860b4c23b809300c603143c488770f7a19a441c8d1c8cd3024c0318cfc8577038405986ff21660cfc1a2847701aa0f2c0498063220e097412c81ef04be19a4401828d19ba00ec12480810eea21dc3ea82ba900703840318d071aa644b41b1803b048a02043b8888710060eca334c0e101aa02cc37f833f068a441c12c825f08ee018c062878910ee201c3de90970cd2402c2f682470316347284bc0b30dfe03841a182d301aa341c8968245212d441e0318d2b1a060a341239134a167038406a83cb0126018c85990f704ba07bc8698d111a8e33b41468247007602ea869c3cb0126018c3c690d2a16711dc06780d50796024c0319149018a1e14443881f09161f6420b8d111b06351c20e8419048e402462f90b31af943de04980631a5634c414790d38fb20312319c63321a643dc8828861218544166c3846d1b01218638086ff10c143de8698db908da36a2869c47108f6368a862c0c520ba1e1a861c7011b4e34ec6dd8fc118e636ba3b5c149012636ec69d876b218636ba6b4c47b1ad1430e1b190aaa183069c0d48d8889231e2443b88070f0e22243d2818b04a212446c15081a1020312857c293201d2536380809d22ce2532850c61d213b17dc5a45093969e06341ff86350c761cac2af810f021a222a82fc80520bb22244094411813e1042829c0c50f1221dc403878711121e940a4917d03193e0e380845b08ae31726b8c063018a1e14443877101020014656441b8836222a430c72d169d1f6603187870f12222443b87a5100e0ecc248c1a70292024c008818c8293052443084910fb21c040a486ff016635c42ce85ab09ca368a6cac6850a4912466b88d951f0218842484d9588fe1c24385868b0fb235c437f8d95051219fc3049157051a34626cacd710fb21244419c0b300c61bfc154833f068619fc1a282d30bda18248ab8d19048e4172248c7d9029212448a747d982921c0437f80b31ae216742488f830fb23e04310905e8fb3052438086ff0fb23de48b8480d8e021bfc82947d99f061c040a486ff016635c42ce8491213a203422f87d9079220cc82f809f082a0aa41b590c51b291f666b88f8302921c0437f84910fb20aa482947d9a13a02cc03186ff0cfe17b43428d871a42355c849833f048e0edc1a287d8a13b1a14690828d1aad20367c181490e021bfc0598d710b3a1244031905f05520cfc33f83450bda1a148498d211aae0eec12387d9901a0ae43f887d8a1270d6c1b18f971b59417e2d58d86a0a73de46c34f838e02052437f80b31ae216742cf849121ee363e1e5845900c63e0c1548d8f07660d6c1b18f971b0540de17b8342a03b13f41d24f8388b21bfc33f85ed1f05352e23383af0e021bfc059859d00c6352c1ad83631f2e430c41983b89f2f1c047c3c09f0829352e23387010dfe02cc2ce8063077617dc6a54f838772363e4018887103e123a6b8c1490e121c2c237847d0d1533f6062878910ee201c1e58ce186c60eca248c1490922218607680ef0be918ce23784791b4517d638086ff1ef2355a0f4c7a50f8a204c0f4449182921c0431983f51f8211d443085f5092236645b0c6ff08ba338453e4491813e1c040a48475082a0dac7e08d8f0dfe02cc2ce859f0822)) (q (ReplayFast.packedGroup 6 0xc741e5848b07f22d3a0c4c36300ea432438086ff0cfe18943428cd5079606241fc8a108ebf45248b08d2a820711f4081900d0d5a1adc23d84fa820701d423e81c708e2040c23d845500c6330c6698cd5199e0a3c04b8cfc8e570d8c82146a581664052333c07511bd18ce04a90868beb34f42fb8d02892301d466c8cbf0bee0ebc35686b50c3a0a74077845500c61bfc0e38cd70e5a25a4062878910ee201c8bf42bb955a40546674221a08e1dc20e3c1ab035e32e48068cd6829303148bc87848187018c04b8767031501d606180ed02921c040e380751a9e27e406181490e0201e41ed8b1a80eb1c040a489f9075e030c07680ef0bea01d20e3c0c3020703bc0768d5680eb052438080750ede264a061c1490206071c061833d0c420aec86c82470c65030e34280c3020611540a487011aae3e0435241c78206052438086ff038e44ec2488b4b169e199c11041c78d0a071a334c26314c9071e0e3810308aa030c0a487010d721ab46c38f811a4219a46d18fc11b5a118469990bb05b20c1455f4669820611547c080c308be11946d687b91b6d18de841915a838f040c38086ff038e44ec248863708ce118c7bc870118b918de38086ff04411246081913b01861c046dc8db708ce118c6cc8fc11b590aee84a8d5e838f040c0878d3105761d7c1fa8461038e34ea15dc465193233cc69d410f88aa411446d8c9c820705242488103021e188415d86338e0227e2292c063048e19a2087c1030922030c05986ff05520d0c087828b0a4a1a1416980931a420bdc65b8107034a421a292c491021e0a2c05986ff0206100e154834305a60cfc1a2806322f5043e08182a90922030c34280b30dfe0d0c169833f068a018c69c809d222a406c12e8d2104be0774123828d20b1040e24880c30292024c03187010ffa043c88f9161018a1e1c44487a50f8a204c31b872b101a040c6c385251b023f046c1894d0c7242ac2018013082e093c12f826318be03dc05a41038c6645843fe80930e022d2c484818d22e2003c0818107049a097c131826118ca1dac3c788610c72430c27b8d9e901b1cac31b80c30ffa024c0318491021e447c8b080c50f1221dc403878711121f143d281490e021bfc5a58b4f12120634008800f0206093412f826304c245c43b5866307751dae6498c7119fe016453e472b8c6e030c3fe809300c61244087911f22c203143c5886b107634c43958d3d0292408c89890c28e57043c88f80c31a7234c431b8d3d0ffa024c031849122c203143c5886b10761e1c444881302921c0437f8f7922621daa31bc0c30ffa024c0318491021e447c8b080c50f0e22243e287a50c6e030c0a480930e0224240c6800f0206093412f826304c21a146478c6d19f63e0402c80cf015d18de153911f0dfe34e42389090821f030c3fe84910126018c3959133018a1e143c38789110e222443b87710f4a1f143de8637021e0524061824b0c6644cc3fe80930e022d2c0c6800f049a098c632880d21b6349a406c0c30ffa024c0a4818d000603fc38089050dfe2d3c0598063048e403c84f807d05a625440ad8159228d043e31b80c30ffa024c031872b226603143c5886b10761e1c44488130f0a221c3b88491029202cc380810f1b0e36048828d111a623f0489e82471b06033440683d11afa00f41af808107fe0f1420b84ab09ca167c2bc8d88901b02742f68874821f18dc06187fd0126018c3959133018a1e2c435883b0292043c6938fed1071043e31b80c30ffa024c031872b226612440a487010dfe091c8b888f1101a043c51d89518e02198c5a5410f821e36a2478c6370e56030c0a480b30e021bfc1558d3d0ebe34d431983f500e223c4861872d12a24092406c09d018a1e1444387d1210232b416981dd2106096c12f82b28c6f030c3fe809300c61cac89980c50f0e22243e287a50f0a221c3b88491075e45c440686ad0d6a18740a480930e021bfc5a58b4f121206345a4800f0206198c1268c930c6e097c131805b18e229f607b80ae901b1cac89980c30ffa12440498063101a34446988525048e02742fb8875995a20ce0ee825b04be4022406c14901861cac8b887fd0126018c89980c50f1621ac41d878910ee201c248880d1a4e340c4198d4b107344c4692483381c211ac63c83631a3920360a480c30e561ab435a83af0c3a1ff40498063226603143c488770f7a1e1444387d10922091c406809d20120ae412f908304b60b4c0ee822c901b1c0484e8d3c9007018c062878910ee1ef43c288870fa2091c88047fd834e2034860472b8d0a124406181490e021a963958d208923030c0a480b30e02355c24886a51abe1ff46a7841b08da200c6398d2a90070a8489e47fd8c42341c6af87010d6a1ab41d790a08923024c0318d47034e1a946af829d018a1e2c435883b0922353c6a38d5f034e052427291311ab512466a381a70126018c3528d5f053a03143c48877100e1e1c44488130186355c0a480b30e021bfc248911f10723ddc3b544919abe355c248846f1a951a9606186851aad043602d86a48187052438086b90d5a043422a80c308b2117422b8f8314fa2d84419841b10063f0427b8d830ffa3472401c45902921c043958d188ffb0c1465987d985b22afa395c24713f1106e3809060821b11fc384870b021a1a2a15dc2471b15043e27682651975) (q (ReplayFast.packedGroup 6 0xa0c35c86ad060a01d43808c231a56340c69d8c9f0a5e0b643338a510d4a314a37bc04b0bdf189404441978f1a069c0498075032e30f468e8d3700ce07942f7804b1f2635b22f7cd371aa601d461e870f0e1a1c0437f870b050631a413180e914ca093453787c511121e1c06285771b5e3de46d6844f08b229846cf8481084a297c1eb8d90832f1c0437f85ef1ef21e3c3dc83fb0f4a1c0437f8f790f1a069c0498075183e10547be8c4500ce07943338461032e05a444487870f761fa406286f70c6e2c2416982b1201d1bde03681a701261c041a2832305a6056407f818d0f5221ac3e4824d055e27e21fdc78d034e024c38787010e160a0c33486f704c603a453288d114d614bc1fd8d25018a0794897466980ea1c047be8669181d1ee638086ff1ef201d4387870b184e356c29786670d4a09fc6728a6504ce316c3d2c04b1f151e3e38086ff1ef21e340d38075184634ac6818d3b00ce118429786670f1e1e560258f928f1f01d4611817f0e021bfc7bc8d3b01fa024c62b80e9018a1e2c435883b03a6167c2bc47898f1603122f7c5ef0f121e3c0258f931a191e3e6838d031a421c3c386870b0506113c62a841d04c629823b7c76f1a491e262f787010dfe17d43c2c47d1b391dae1fc8a608beb019c3c681a70c6a1dac0f2876f1b6e115c2fa476f8c6a012c2978f930ccd17d607c80931ab603c42fa80c48ed7012c0358d3b0eb314bc333863b82fe43d231ac70f0e1a1c043858283089e18d437b863b1aae36dc131852f14c91bde387870b05061c0462d8c6f0a5e299462986670d4b013c7c946678e1e1ae4356870905fa0d6431b463b8e0210745308b2b04c614bc6ad46358e02315c69d8d390a5e107459545f58f0e22243e2824d04be41ca2f7c78d034e024c03a8c1f1882308c613806701e2115c0f280c50f0e22243e2824d04be098c1308c0f1836026402a90628a5718e4588441b80ea1c0437f8c1f182a31247be8c4505b2106a248c2d9020e0a6403381e509210f3e1e78d3a87c30f84044452588de038a0b7c16f02b1148e85a80a4892344e4119441b8e5a2bc220ac6b90d5a0c1403a8701183e30546188f7d0fb1100e03a87010d6a1ab460f8c3d189218e45a58f7d09ee18743ac8c38832f204c3e287a50a5e01d438086f70dfe307c61881e507fa424c12941899a6e34f42318d0300ce1e243c5887710d6201c41d8189032e34ea0c4cd371a7a118c0c48cc0879f34f435a86ad1a6a18742fa8ca2838f01b4044419789ee34d41b185f5077506266538d308207012c87a40b38a5e35d203ac0b300ea071c08140b38d4a040c03a80b30dfe0a941a182f7223e062483e81970ccd01d635283cf013e062405c80bf020601d405987010dfe32fc661840319820a8419f834304ba0d1416980310a4a1052201c075198632fc1238701079e3f0408190c90d6a1ab4201833d0c3a27fa201c189017202fc08180b30dfe100a1e7c6a5031202e405f810300ea02cc03186ff197e330c123841b013a406c150825d04be0cfc1a181dd079d106e03a8189017202fc08180b30dfe199c2018cc0838f0aec31041898166405405981030836124435281c70e023f04081807500c61ad43568cbf199e330c123828d03120cf430e84670bee45644639004838f02cc80a8103038e02cc248c6ff054a0d0c1758075198d071e0e3841b8d4a03b403a8cc2838f02cc0e3901500ea32fc1468cc2838f1a94081831b00ea330c6698cbf038e118c22b8d9519a9071e123807519a6025c08180b300c61bfc06290050f12199c660887705521ef485f8342832f11f47c0410380ea040c3528cc8820701d40818197223e1d7c15d81c70e023f0404f807501661ab435b841b0a46333a20dc7011f82027c05986ad0d6e14ac248807500c6106a295c07500c6403420dccc320ee33640768467018a1e2443b88070f2a40c47cb42bb88ee3e020cbc10300ea065c0e3c1c708ea1daa0cbc78d0e02040c7e0809f07ea01d405982bb0836333c68c80ed201a065c12381130a550aee08187011f82027c05986ad0d6e0aec291d00d0923065c017841508ea13ea15dc78d03120fd403a806319b2330c65f90bd08ce03b412382bb1f2e0dac66683c91ae21d94005822e857701d42358475092233520c4c7011f8201d4059806308ee41147cb802f06d6400c6668cc3199e32fc83b803d079203b412380810ee2221c3c280c508b21a1466a410382060aec081913303121a9403a8cd90cce330c6698ccf197e025c23185230356071c27b8c948a47091c076809d00ea018c062878910ee1ef42768c9505b220cc11641898206062415dd11f0d4a199a0c4c10322661a941d7907900ea1c0437f87090e1633646698cbf031241fc0e34189812e01d466180ed0bdd040e03a80b30206062415d8189020602cc80a85228a5732bc3b78c888a471e3403a8cd3199e32fc2728075199e236c66081e5219218d431d80971986091c07680630e021bdc37f81c719ae350c65680c510061e2443b87bd201e1b5416a8b4f0a56148c4454189816640540c4476f85b20574816476b80ea02cc38086ff1b3a071a0c4c10300ea334c7c08075198602cc38086ff1b3a01d465f824703120a8c66081e508be025c14780ed2192018c38086ff038e03143c28789110e21dc3e8881f0f7a1a1415c822d19aa) (ReplayFast.packedGroup 6 0x2ba05ac099016917ae36285ea89bb1b1c26e408980d602220c8c09b0321063e04d818e832b026c0ca45498e021522406c075218d05960b29126900f03ec7c6480380a23e123f7c07518911fb603a8c448fd701d462047e980ea30f23ecc07518711f1603a8c348f8301d461347bd80ea308a3dcc075183d1ea603a8c1a8f4b01d460a478f80ea30423c6c075181d1e2e03a8c168f0f01d461847858e921c923bac2a921ad1dbe32d87248ed701b40d9816902b11d7e3ba88770faa0ae23acc0ed213119a618b827e82df01b40d9816e8c6b197c13f4627a1161f122fac243056915de32f84488a57012c079806b20dd14a6843814f0aee1e640f483288a3306dc2d681d2882b42243f5440389b204fa1fec59d0976151a0f4c83f0fdd05fe38a872306b1043e3f88818810b43ec04240b380ea30b2042c0b3223e043c66988df0806333c034845f198633246638075182e03e488f8cc1052a41dc037817f0d4a021465e801b006a012c02882610c6e31446668c9501d2107c0d58522821f043c6b1810f016601d461880f900de05fc042804d00964474642410f8bea02cc03786b90d5a105408781e91f3a0bfc1fe852b1af10ff6153806f0d721ab417f860b047d07a607c817f011a075428c8314821f105407c85f50166447c3af81a720ee01bc3878709068a0d640bf86a5011a021400e801b009a012c31a86370c4e0b4c19187ef0fda1fa441f886b11121eac40b87c9021e322c0cc8c68821f069c38086ff0cd20ff47bc8529021e42ac8a3410f83d2357c67f81e1021d189e03783110c4e08f2334c1a7192214bc43091468c6f01bc0d982ef02b118d620a80b300de03e4384870f06b205fc042801d054e18da20ac5f50c6a1052333c1ed0ccd18d60598667003a18d220ac0750e021bfc384870b189241fc20a4635a23e18d407a80990e1e1c2c33381ed04fe02ba333c2a70c7701bc31bc60b047518d603a8c27187a1c3c38687010dfe1c2c1418c0f0cd2098c7bc8a6b14ca113c3b545f58166447c0378d2f00ea308c07c817f0bea0212295c52b1ad917d6026804b18f6066462b457b83da0872294c45708c636e2062c0c50f1621ac41d8578892343e4129440388f62ab2059c0b3197e331c6618075182e1c3c38586a5083632f4660827f04860fee13089cc879f02747b940b38e021bfc384870b0166360c1fd907f079d0fee38086ff079e06dc3c243cf9a2236242978d631a8e01d461886a519da090c20d8d4719da1c3c380870b1a6209fc13089d4849b0a8c33f410380d6013c04440b381661c2438587010dfe41fc08141898a6214a44454103816601d40818c3d1b6636bc3968189083635b20c4c075187a06243528d6c8207040c059807508060f3c1fd824d188a35d420dc0f900d602740bf86a508360212126c4630f1a069c35c86ad0a5e1cb43338637060a06cc0b48f9d0126093407a81d0849b1c0437f894f049a439406680c503b21e2c2cf886b107615ea1fdc0b3079e040c20184150922349469d83fb0be912460598103080614bc430441580ea3df44308c44879f356c248852f079e199a201c78d034e01d435c86ad1892357c6938dbb01f2019c89d852f0cce18dc0bf86a505a60c1467f81b303be090c0ec822d0b3e1f0441f883d0af1040e059878d034e024c03a870f0e120d141ac8103187a34746a98daf00d61a94033913b19ee090c31a840318d1062667b8d530e1e1bfc3858d3704fe439a081c7090e1e0d6405980750e021bfc0c481030c76307c692806b0a5e1cb44a78403082918ee08183cf00ce10543ca80751efa311439687010dfe28ec89190e2882b118c1e7809d0f1a069c049870f0e16093406c80cd082a05fc352828704b60074042463584d203a4805441580ea3df462290e5018a1e2c435883b2261040e1e783450f1a069c0498075189236ec035817f0d4a44ec20a810318e1105667f80e904d210521e7c09d00ea309c07c817f0d4a0f3c20dc01d009631d412d43cf80ea415461341898e121c3c1ac807509220f3c0c48c1f1a061dbc1fdc7a507f50f3e384870f06b202cc35c86ad0e16032c0d983050c6a106c352827f20e5062605984910eb2118c35c86ad03120f3c18287950835100e025863a879f118c0c480f5013202cc155806d01c60f3c20187a50be90f3e03a8c23079e11b42fa418980ce1244059878d034e024c31a83fb18ae03a40c480c48eb301d438787010e16312469e8dbb0d4a14bc13f8cff04c22992248c075184e341c69587b90be910566938cff00ce090c805424d813a1c3c385904b04b1065e237868a821f024c3e281e9049a098c63840b380ea1c3c3858197013a0a8c12c825d003a008c0f78287021e02cc61e863b1ad9043e385870f032e0274151825904ba07bc14380f503ba008c3c686ff01be19fc2f684150dee06cc03a8c1f21c63054033822f020e0b647de40b38e161c3c0cb809d0546096412e81ef050e03d4011801d0f1a069c049810f01c611c423e847b214612443ac863b0166199a3acc2a3013a09740f7825904be01d460f906921c64022248c075184e1d646ad44158046007403a85ef184d065e0d386ff032e037406f867f0bda105468e8d370366124465944158dfe065c06f80dd0cfe032c06b81b3036e18d437b84148c6b1e1c1fd84150f7218d23c3c70f0e16))))) (q (q (q (ReplayFast.packedGroup 6 0x3d47204d8189ca0dd439d8613078535f629783fe9af3016409d4d758c3209026b6c639080135a642388729ac703bc22b8d528cdb18e43364d5f813a0a840714d5b854a08e26abc101020e38b26a1c2d30d66355c0da83511a86075a6abc351036a0b4c06683389aa7019481c4d4f80ba352e2f4821c9a8f01740194d4386720cec15485871a7b1d2439d4d3b81f2022269cc3170cbe02ac141462785160acc31391089a6f0a2c0f08261049d34be2398d2e9a6b42140a64d3383760a8419c4d318b7a1762450c84711411d3e3a78724827f159c3924139827e006c09c4d2f86e20f0a695c84f10c5349e32a87249a4b196439243ad8df2209a1d1c3a3003e0eb23a6c74d0e49348641788729a3b15c42a685a2996719246594d198d3a175a68ac82b109a175c34d84ca9a2312d426e4d0787361372681c15319ff1b9c27d4cfd8dce0bfa67dc82710ca190a67bc39b0bd533ce089818e99db1a7c1664ce59f961baa29ac5710a6920de41b882d09993386150833e99af335c1664cdd8b92171c0194cd78d261baa66ac4b50a81333625d8542999319e40714cc7a2320d220cfc12f033d330e36f873e997b21944134cbb8e0e1a343754cb98b221cfa65bc1ef04ad32ce04b8095195932be2ac809301220672656c5bf0c8532a615090fe994f019c40590a7204e42b4005822e9947025c2318848993f026407a80e2993b006c10b4c998aca151a42cc8590bf9325602b80b0992710447c3836b1f1d324602c821c984f03f46134c8f876a08840404525836e03f4292486f80ca21bc7d8814e99171e443be4c898d8a0872642c0e9083e010c0524c7b809602c20b7c11702dd31e6010900098eb06e408b818e8a7b197c22841918a7a0642639c6df0e7931c60d582d9028d31be25d85610b021502636c1b1031d31a60758043084a0292632c18f2026047c2a04c5f809e0fcc0444c5d8076020230bc6130c2e1b021b9c37506e61b0262dd1250765124604a82950921315e2b4844898ab40ac1174c5388da0f0a628c6770e7505d60da817498930f7c0434c4587aa0f0a620c06d037e038a61ec6c5043130e62d781d8986b1b7c3a485870e7d30c62a68762985b03842554c278b5e075a611c74b0e79307e2b58724982b070c60a4c1b86ba0eca3bac1bf00da1dd260bc36d07510be617c82f50d8130561548f9a98230c642dc4c0f8bc61b025fec15b1f8d0fa61f48768973300c410e4b6183e60872344cfaf0ec11a1e23684aa84f71a24343872484f309ec13c8724969303dc22180b086a70d4c18a4b1190921ca43b8912501022bc600383b2957f1ce41a149ff93fe0ce20bac17503a12ab6867808094fb11ec1b483c29423013c82a49ff85521cea185c22d05a60c2a4b4c35d0769254612f80ae929f0d44185494d8dbe1cea482c11102b10a060d2810721b909f6140872104f923c61b483d50751237e02a80f504f202ba46dc5e90751231e1a28338913b03f40e9489b8e0e0dbe3fc834886db0dbc1b686c0912f1d2436f85870e7505ce07c8173009a415244ac0fd0955224e3df8faf029d224607b80ae86071b9c18242fb85f61acc181488fa14a0ed2446c107029d14a60d785288a470244291488b80ce32b2444c0672101221e0388faa8187117c061476580d21d9243fc3711f5921de077889c90eb025c855487188d244c2132c29904c921be230909a8def01ac37b45ef80d617ba1f0c07107c1094622c82508a5b0244296486d80ea3df2435c059042d219e37c8f6a8e671be4399408180c6020203ec06300f901fe031807e8107018c04146458df61912321c6fb0c8518fe37d863e8c7b1bec31e45358dfa14d2299c6fd0a6508b6033822c814b0244052424f812a093a0c6c09303190ede03483b6876b01a41da4401812e10021d9c06907650eee03483ba877301a41dc423380ce08ca117c067045d08c60338230829f01940a7414b80ca052a0a6c0650299051e032814687ff025c1ff4253812a094a202c09708091cbe37c872e8e631be4398463782d218da3cfc87f0f3d213e43f884e90c3223c43047ad911e1eb23aec8770eb91ed643b87b49093221c8b24757910e1d5a408c88710cd1fee44388108ff31fec3fc47e58ff61f923d9c7fb0f651e8e3fd87a2908f2124423482f909220ba40ec84910391ec642487b090cb21c4432485d90e2217240dc8711035214643888508d43226c350485f9136217a42bc89b10ad1fc63f8886e90831fc442048258fe22092400c7f1100120fe41f886c8f6f20fc3db44b190d612c241dc86b10751d6e444875a8fff22243ff4707912e1c1a439c8950e0d21864468706904f224c383476391221c1a350c8730d4112c641384b0802b1d8c00a47618ec200523aec75d00291d6e3ad80148eaf1d5c00a4323834e0a54191483d8542097241cc067215d20ce079804b20a9206637f8ffc902702747e74255813a0952206c09f081902de04c80b6847301bc11c440f813e103a209c09f082509060378240847b01bc11e423b80de08ea11fc06f047d097604e825c84af027412b4259813a096212dc09d04b51d0e37f87428e831bfc3a0473d8dfe1cf239dc6ff0e751cfe37f873e8a871c042a145458e0215122a3c7010a8d15063808540878701c41e1415980da0562043c06b010d0236035808c8163026405840af8132) (ReplayFast.packedGroup 6 0x37ac393806b00da378c0378df700c2024c0d282651c2a1ce4710829b16c944be0108017096a158c8aa84dca24f008400b8134a22b0d8c1ff4deba00237aa2f3c3cb0906121424383c5215601bc036806b222a147c0ad85e7224e37d47088de1115644042c88c791bd240ee0d2903aa24f445469ac3c51f4131e606b8c788bcf01ac2f38fa11c21179e8558025002e0ea436283a50bce449c06d80d901ae16742b287251a6a0d3c19f4d358a3e056c7d0806f00da01ac0308df51bc222ac703910103560b6469a50f79106211c87b5115a22a449e06d80d700d61bfc380859d0fd944561e285e709ae4454893912ea2631f7443d512fa15644b62818314a24f1b1c1ab8724a23b083432885dea22b0f1c1e586c7078a035c064806b0042005c0598e0909b6135c6ea91150ea6179c3928317015e063c6e281991bd1179e01280170cae179c1d3511981ae03240ad81d8a22b035c06491078a060762455c06b0122025c4558dc508723832882cd530a062292880c28d1bfd43e68728e0aa1ef15542d14c8f8026001464750f5879a3b6a875c06b1c1140fe038903f21cf0f2c1e68eaaa07f01c40358dd79bb20f1c6eb4143828a050c81f50e587960f347a550db8ee2411c1d950d98cba3ee2869c65d0e4908ae8a9877104562122864c07100de01ac6fc8ef504923c52863c90d0595430e8a882b4a183056c84f4893912608ca85fc021002e04ea85ec15d1da942ee06d80c90cae12aa76bce111dae057475248a38ff2228a85ac0170046196c859c65f043d42be7f982cca01b049c80650ab8a1e427a850c06f00d637d478982491de5427e06480d703a5427606b80c903b1426e12382451df9426600983ba915b091c456509780e201ac70582471e6d425600b80230439424e1f9808ca1231ddc40483cb0766001c03f508f851a329a845c28d11151d963b2822ea10b0a6c1174aad955a208a841c04b01e6021a1f4c05107d13ea67d483c2a10311ec1e1507f8c2236ca628c74718a141f621c907b86d6103283cc5ad03ad41de370873ca0e70a4407490aca0df3fc411c5063880219ac41f8816a0c314bc0c6488d834a223282cc065035a4442829c0f5015d412e25e83790d8140e60d5814ea06f03cc04442af80d217dc04b863903ca0abc1179015a02a1f0a157c2af049e1f3480ac7f10cd50abe15790150cd540ce1d080590bd540c666386f0a05711dc1bc840ea04b324c7cc5023824e04bc4da500d825e22c2801c06f047600a40714fed8ce21b7439d4fb789663eb637386c09ccf193c7334f818eaa3eda7a8c04d0ed13c2e1c28f078b7e175a348c6910d263fb2772c6e1065e3eb275fc4bb0a8234bc27d4e678706175a40dc1b51abd132634d84c90bb910b632980a3104e206c2164d199faa213c68c82cc98ab15342b8853292230c741a448e380ae02da46acf511c260f247ac48bf9bea3c641e48f1a91533c4478e86391e4517be481808e869b315404042258ab2245a047c34d11aa238c7c080d3018e026400c8029047222fc7338225044e24542f7861f1222086c1048df31cb6039c75f809b1dca027c78589151152238c06980d1011e0b647838343034a1c9c33890231e1d399e46a8099013a3c4473182631e25206636e88189ca709a47334e4fa006394c20c8e4ea007107420f8ede9f3b35a42d14e5d8ad239727bbc82f099524fe329893e9de3218443d86f09cc30b3472fc7e5110a3d9272ec6572019236632588d89cb3198439e4e558132006404e8029043a0a1248dc5d9121b21443f0434d869a2354481c31711fb026404e8f9c8b530afc09382cc869b1bd448f90031f02034c01488e3047216a41a6890d0ab23d9443d8861118b1bec48d45a98c9a246a1a6c09f069a3ddc48183570b5231bc48445a9918a1d5445f825f003200a481287250ad223f40518217040e027c04c809b1caa397c29785a91cc1231600c80290d8a3224462812f18ed0d363aa88bf04be026400c80290d8e3ef42b38909204a1c941a68217040e3bc472e900d11fa028c72382d91cb1409645f825f013e026400c80290caa195c48d8911043623f410480a307f2397a811c4631241405641f91109de302741a88ef0a01f07341884e5d9cba098c77f48c5840e0834462500d813e026424f844ea00b16fc2ec500381a6034404f86ff0686021249fc64d127d3bc677d8ebb05b23bc27dec09f0136158c7de4ffd87f2190a7f6c4cd1f9f0b347e3c7e510613ef625a85469f6300dc03e4fad8e961cfa300c6010d813eae18b8099003202740148fb919120a127cec65905053e6e41388510bad3e4e432863e9f1b17143604f8b803200a410e4f85813e026c7c1c4bb0b2215227c0c02701a23df60b581589eef009c00c813c9ee712ec2a34f6b9a42132a782c64f122d36ee14f81f50475283e5148a190706283a137cff310c209bc1684db983f607f43604db7812a0a2c8884db383da08ea202c45f06c60eec82f84048eaf019c0ef8756988b0da46224daf88c60d8c6d6c5f7077536a62fb83b89b4f103c7c38da38aca33326cfc299035e42b26cec0ed01de3c126ccc1bb031d36560da80e29b230d4479f493d809e021a495cf6f0dd9249e4958927070a24f2495c387070224aa6c7c41d083238ea6c4cd890625362e43e8f649b1306d428381d89b0f11ec39d4d8381fa)) (q (ReplayFast.packedGroup 6 0x42c232807300e201bc035806102ee06b4084912f1e321a1446a8f350bee03b4123908f2285042608485091bd5042603983c9079604246f5849f099f2524757417d8af221043cd417780da3b3c8318e7682130f2c1e48073078a036c06480710212449c0be8509095644ba084ce9d1d5e03162da8dea80e70f14012801700e60e942818017078a009403981770dea0e9426a810b0ade01c403684fb0dce0c42039c1770042005c26785a5021201ac039849f1bb901ce0bb86f5021603142d28109119606b4232806f1186250c22084391d1e323474c8eb7012e0d8c03949438b6a3902461c465082e232c0d6849f11863a62465c06d0b6a39ea084cdeb02ed01ce146824701da01848a190ad02b601cc85381090776003c11490869187039c01b806f1d1e018400b8023048e0a3475a85231d0e097c2f4821a8b4b042c062846502ee0f141e585a50736230c2cf8fa0918701ac461895300da37340d6841700c23a5c0788dd29187024404b8dbd0872376a2d2c177078a009400b83a9030613f484f40c582ee042c03888c30b4a3acc062859f1bd50316038806b1bb2250c37a806d1cf206b422d80ef00de3a341e28061004a005c06288cb215a1ca486790e9104a3a141d3841709193a162f48e85048a077c8a9822d02b60b4c16c830f06a23aa274bc729104a1232062c52100e201ac6ec894300da39e40d6845b01de018474b80c49d630d5c0e84e97819201c400b8091012e38f475884390161250e03780711d1a0a3474b48cb81b601c404880971c7a41f475845a58b4a05da461c5b5078a01c40bb810b01b6032403684ab085e169473c8eb1035a11848a3807101b6032425585a5088238f437a806b00e23764048806d1cf201bc74680610a3e056c8a18e9682ef01c48a48177128523063f282d082ef01ac46081771ba9230679883c5004a005c8a483a906fa236c85f8629212e230446588c30de2155489d50bf8a1242fa798cf31078a009400b9149074a110420b810b00de01b40308e751d1638dc0d6803701ce236c74182451d6a3a528a4cf310b6a451e281909e9e6301c40358f3109b645166ea8e9f07963a8a798cf3102ee3a8a798d14500d60f2c7988dd4a28b01c44a1cf311d3d05de0bb8942a28703b4123828d1092354c3b8800300f945066d083cd1b1944fe0f2888aa27b194410682d10bbf24342ef4ef5852642da732d10b01da01c40378ef51cca00ec134852d222e01f2885c24721914286064801701613ad614681df04d23ad284ac0c9002e02ba75ac523014a0ec43c08e93a1d208ba713c2432115372e06c806b0046097c12b8dcb1b7e09846e0449b89363f826e5c26304d237ba4abd1750f7922ce713841f1b95042e08588b312ad252627e90be9287136c85f45a589b61692459c4fd1e6116960be90be899f136c885410b821642ac4ad85a51166255436686eb10f63fcc41589490792427c281894319da133a4a4c9570042005c8aa810b2156256c45989550d9a1bac43c8f6710f620ac2d2895700de01ac6fa8e110bee384c3428e0f078e382426d894309a6153c39789490b22257a459c10b12ae1694459806f00d63a4c6fa861f1bfe230c12190951be53a4e831895691670f1401280171166136c30f83a891670f2403788c300f622cc0be90a11e3116964ab8f310b4a042c2818e928b4b255c038806b0b49377e43d8ff31fc1255e6ef895700e216b475a513b90f620ac2694ddf8216255c03580711bb201bc7468eb91d2d255e4ab810b1bbe01bc6f58e8b1d2a3ae612388c29d2722cc03d88c29bbf255c1e585ad0b6a3ae24abc06b1bbe255c2848dd5078a140c7d049578b5a427a4a9c06b00de37441468dd28f3f1bac35088788bf30df42dd85e112a6255c32485d6821701ac2cf8e93021637ac6ea45f19012429c7d790ad00124372085c59f021516968318e0a828716fc32485d882173a4c4a890ab0b4a2114889879f02c205dc37888b682130a3403091212222422c3ad90270bf217c4084810b045a1a840a188790dd622da89cc53f2001418e0be91269d433fcc1684e939bd63a4a4b3c0d70192259a749c951078a036c06c80c900e201bc01191351d463a7c74584ab0792105c74e842f0d0a3a84753845f06c60a6c2fb90630c720974749513582ee427a897cf55220f0f247a750a1848e3cd246dc025002e236a84bd09b2141423e847800d07753d26038806f212e3c6a798c021002e04f24a8c3c5215601c403585e71bd6382c87289511d3e136c7c849519bd601c42f3806b1c1643940368ed100de3c6c242848702ba040488387710ee61de43c8877f0fae31c47a48f311cda01c40378f1b0192005c79b9097051a254415a4f3180d601c470580230a5a097c12a8f3104c63cda883c06b00e2382c0368ed102ba01bc78d91531e1243de2f490949a4f1b14693509d8aca31e2710c8a71091341e259856b1a0d387e365872e9bef1bc444188471ff537ae0c1909e8ecf1d9c1dd4d3586a207624a3c18303a5179e1e585e70ea61a0c1e28deb128e34d26f5c0d7019201bc0358df512cf060c0ec4947a156009400b909d0a060ea430f806b128e17dc0c18e12928f259c4a390f70de134d61e383cb01ae03240358e09220e34d25b2c6f10c9a21f22f3c3c70796120c24380db01ae01ac01085e71c12387c69a912f0b3a) (q (ReplayFast.packedGroup 6 0x57400b806b00c2056c06290eb078e008c707401780c2056c06b80c903a2036c1a2806b00c201cc0ae80b302b630a40118e0f002e37cc062845900de37d42d68e11028e06b46e28dff0486254a06dd0c100c1008e2da909e802f01841e288db002e13f488c4017802e0f1401285e9074e236c26b8023216601ac030807302ba30a40ad80b3213e005c0118f81043d01860628073078a01b403582291bc204040308e0f078e116470480db035a37fc035806d1bc201bc6fa8025002e0a340788d53220a22ac20b83a481b708a403580c500c2383c1e38e0900de37d4038806d1c2216b42f390ab12b6036c47682fb06363f8c4af87390e6e384c18085f70d7a18744aa40dba156256c0358e1100da37840378df500e20b6416f8e071fc61bac4af887b0e721cdc4268e130bee25542fc861c80c308a41ff80610f364494062806b1c120d740378df500e21a1446a84671b5901861e280db019216d4255806b045216d4064806f1bea01b46f08073020231c47038c290166035c0ed8dc500c210c413d834f03ad076e22185b504f60d3c0ed4061818a01ac1148e0d08be025c20b807307fe3824023835d00da3784080806f1bea30a405983c500c202843ab84cf08a21c8c8808dcd1bfe37a407481a522410ffe039806b00da08a46f08101018a111c6e2803f07fe105c2178e0d06c61d5c3c98481034a250c6f4475780de01ac6fa80d900c2008c3bf89491bfa095c12f80a501d237fa240c22900d601cc03688af1bc10ffe1e280db0192009400b8480845308a407680e7018a0f2c1e48f3b1e6a111c734422980e608a406283c900de0ffc78c87591e690ffe0398039045201f487b90968453229411483ff00e603141e580d700421fec85087568ff7035c01084390eaf39c40cc818f1ddd0ffe03980c5079601b476a810100de3c7c3b9877100720f140308025002e3d6c04b83630eae25247868f3311b617a426b83a7169242d42274229914a1dcc3bf8771102201cc01c80c5078a036c06c80c900de01b4011844704523b0472685b509561a1420b842f1db202947698ec908ce17dc148866b0c72097c12b8ec684530f143b8879100e600e406280db019204042da84ab085e43740a580bd0182069411489431dd908a620b87710ff6411c3b9806f00c20d8c1ff83bb0eb614841148c791dcd22be08090dc915b06b486e48a5818a0f240378f1907963d3c3bc87d70ee2415c06c807100d6008c34288d51e6a17dc1488247056a42dc12f82571e5d031603980d7019201c4037806d1186031478d8ed102ba22948728f550b6a1a147a48f591e6e0a4407687590ef21f5c15c834503ad2296039806d00e2031476888c302ba01bc78d8039078a005c01188a51eaa03bc456877122a6352c78448ad818a230c039806d00e23b440ae83c5007222947aa80ef115a16b47ab81ad08b63cdc038806f1e360184123828d1c4122b646180c500e20f14039803900da3b440ae88a51eaa03bc0378f1b00c222b47ab81ad08b63cdc7a4828d0eb238843b848ad818a22b40388f36915b230c039806d00e20314768815d078a00e44528f550ade25440378eb91e35229603680711da2036c06b80c900c216d422384ab0d0a39b42178f491eb202440738f5300fa3cdc14884630ee21de442487d7035a0ae47ab8345184d120680e84aa888f032400b84410161031603981270189051e06b80c9002e07440e980af016216c42238f80818b230c0398071116243dc64686f5030600e403680c501de01f43b88791090222b4765810118e2364479f8967116a16b41698f47035a051a240c07121ee1bd401c806f00da3b0c78a810100da01c40378ec301de060c4528061191a01f43b88791116e3c9414781ab1092120422b88af1cca10e479348b780da01c40378ec303060d4445a896705a616b40a381ad1e5522d61a8830e818b230c03880c5030601bc79488ad1e8922c606b80c90306074c4618071018a060c8a0806b0fb2035c06485b10b6e22c475887249163230c03980c50dea060c6f5815d116e22d427e88b0916b1bc443d8647078a195c32a8927115e22d42ad8d149bd701c403690f51dc1379e2da81d29bb3060c18a4dcda13a09ea6e5c44304f5323688580712192091478048c380d601c44618e0a9693032400b8273015d252604a81e50eb5230e0c1806f00e201ac6fc806d1bca035c06480210a3207440e98e2506a216d47018e171c4603c422d82651185250e06b8021031d230e0c78dec855f1aec26e42758c9a245a039c9431bd601ca085c51f021315ac25984dc80e7036c4a180c9078a230c255810900e6042c038806f00da01ac0308017016630a47058df51bc2382423281ad06ba1a1488088d51bfe17dc1dd9125129237145a4843304f6383484a82af04ea37f2461c10900e601c403588c31c1638241e38e0e918701cc08488c292a70244030828d01d2372c8054943821201cc4a185b51187418c461494981220a34074872892870424039807100d6382c70483c70b6a383a0bbc28d02ed232e1e38de6918701ac81f8ddc82ef0a4c6fd410982ee16d46f5810900e244d474f417782ee0f3408480711eaa418c75945a58dc613ea2bcc2690149133e2da90ba82ef01c403981091e96418c755410982ee04240ad83cb079201cc26785b502ef4304084c3cb0792) (ReplayFast.packedGroup 6 0x45fe0a98302874b007401883a49f1b1b147c64c018df6300265dccbb0fca0b2c34c8693122d45f634c82caa2f71bf437d8bdaa2f31b3c3668ae6868f0ab41a351778aaa134a580c6cb0d9e1b3458050b788ea11dc85b517589663cd26b1c0971ac507fe2e481fe9977221465d4f379e6e1142011c6c50caa008a8b9c36b081d3fae7f5864b0c9a2a227f5cab10ca62f42256c4ad0d3e3faa8b8c20705953ea62e485c51f513fae7f584dca2df07cc10b516d84162772600c6f90dfa30028b5c2072139440637e9100a2d31fcc1a55157a2ae06828b3c26905a145961b58412a16f1d1485b51638d961b3c58151619d8e1a3434c910ea2bf42f47f350c78d26431a8adceb10de1456652b85a912fd455e3d787b31faa1c1c34c82cc93af083410589d697ef049c3ef4bc3978615442a68bc697872fdc2ab8bc28b9b1b942e686c0a2ab083410589dea2a715642a98bf68d6301ec0b042358d761ac411a4a9d8c9a2a7211ac2350c39453e2ac8b7ca29b081c51e4f719ee21a4c765491b92360b428a5c55f0ab22f1a8a4c5590abe2f128a3c563096a450602e805909b9036e32a80daa277192c3248bb49cf71954208846b1cf544e632c88aa97af154c2ac8bd6a26b16847f34da98ab236a2495c64912563c1a810caa720424412898c65110c13dde7bb8852939f083410589cea25f3e9c78344cd8256133287ac46b21e9449e42787f4a23301741d4510b8d9a245a882c6630da21cba880c4af1ed51e7e15f879ea1ef04ac76850f5893e1042875c20d0ca22302864c55d1fd93f3e7e784d2a183082c4f0485790ae21e285fc2bf0daa1a8285ec87b1fe60b2c34e8f709f1b1b9c7c650bb841a3d5e7ab8f64a16f1b5c39d50b5857e42ce85987e1059542ce2df88510bb142ae330868aa143083484ec2bf059523064608706a12f08341684bc98c92425a06dc031003e036a553c5c30cc618f2543caa70ca2193c5434aa7954e194c5e450978c9a192c54140db86f20dac06d50958bd618ac1d250918aba15642af8bb2a11f015405850858abe2ee283ec6491b5141ce42988550fca20bc83982ce8fbf0c743ef50738d3e1342831c64b0c922f2a830c3790b9d411609786911e7d40fe207903788d611dc345501d841634c2808c46b081d4036050828699db33b42684fed825e3b42690cd2109a53b463488ed09faf0dc4239840e9f97082c7dbc6fb0b7e19247accfa70bb13d5e15f91309ea70aa43454f4b8c9236b27a4c5c50dc61b0279ac6ff1e693d1e16682bf15853cfe75886ea9e770af47654f379f0e12542294ce599ca168a79ac6df0d811d3e18b874e9e67218c4278f069e631d1c6614f2f8e8a37e2499c017126524be00b892e9e570c746634f2983760cfa793c0fb01113c96017801f027532b63248cac9e2b0c5467347318da60c743984f0b86f23e1a780c74b0e753bb641788529db311dc151825d00623e1a769c1b920213b46375887b1b9b3fcc4158dcc9d9f1a7c2664ecba2621bc23efc7df1fc13b2688986f09d8f21843b1887b1faa335a761c50f02713ae63ed82ca9d6b082c758cea110f53aae25f86c09d5312fc0aa8cfe9d331aec0aa81209d2f0554747c4bf02413a3607881488ddf1bbc1a5474d8d861d32743c01f04393a1624a8e7b88ee22aa3a7c6c30e9d39e67e586f09cef170c33186449ccb0364019436f86de20c26efcddf1ec9398615f812f1cc1331e6638f649c9b0e7c713c2150bd538960d880e29c4704bc1684e21825e134c7e382d09c230334065825d005a063a6fcc6d70e7d37b6089813c9bd706c40eb4de196a6198c5ac4cfb8df6192467d4dcd99da133267dc5bf19f536b637c8da98d96245a216c55f085936062758d808923069c2484d9f81de42426c8c09120e536260338d9e90df06b44374d75852a0ca2061c0ef018515e602085789ad306a48304d4b8c923c2a66cc6c71f6d334e2338da88a6b153429a417581ea05d2667c295221121d6231887490e306bc438495583ee255244cc18111311fee0de87fa998306f489c4cbf854e35d2399c31d0e65309e0db8c268def03cc37b452d81ce14b2638c0930e02025c6698fc1199e0254660911f197e411466c86b50d5a31c2506c74b1419236632988d89a2b1d1c7f6404b809640da0c8c1bd0321323e3a28fd6991b104420784b506d6137263dc5f70ec931e623e82a301c531c62fb861d1225308e09182d0969307b411c4a0d865e41da4b3c2090ca234c24afc02d003608724adc6df18452556173823c92a707b411e495186a236224a4c0f701691d966478764924f11f40e187390b3923b62c88ccc91b7016409e48d5870e0e1450648c381e631ea45bc4b50a8522d60de8cf29163173401942df8d960b7a455c7530d1522963049080902707d4409489981f2424a3fdc4750a7e16723dac03901da01f23acc01f02691d5e0df83408bf3015c05745e786ba11646348781099f429c1d943eb80a20fac04344cb83a63e040e844818bee4212223c7810f6a0842039c56b09b9005e00b909f002e13f403943ff8a9e12bc2654073a01a01ca16fc8990e5d08a60ef8e26802f060c00b41db9ad2169a0a3c6a90d4613ea06dc2170bd5031688487cb1b6d01ae1698d3280c315642d340238e8e1c9200bc07300c2056c03580c500da005c6f083cb004642f200bc07300c2)))) (q (q (ReplayFast.packedGroup 6 0x82c85e528d81f2074a755ceab00654a2e36f859b0e7d0dde25d837685830b0416646f38e1e1c2c13f895686a71bcc1a9528983da3242943d26904920aca8afc6cb0ca2457a942c1c5065e41dc0e58cc8a5071b1c38085630e494a062b88e1ea4ff1c7c3918282a4fb29a410589cca4f747641b5808498af127c62b4c7b88ce31ea93cc0e7010149de151825ca4eb1d2c90a873e9147228c48852738aba2182223c04104d2111c2bc5269807649a2938cc9d02691efe12387bea4df08fc11d82f11fe1095e6dc8256a4db07d431d42b3a2a20aca935c6050d8149a6124807ca4cf43ec3c5526585322122931c03700fd49862359172a36f06f40c74e57812a024c72b462783c20984313500b806200bc8db4801812a0a2c130900a8f0720043c1525f83ea0a7c11c525d81f2076292dc00d0026222a344c36b23090b8e032806705c519a632c866885c30b8c17080650d1149662b085850a85495e153823ea18f158c47650bda17a1a3c86350bda17a1bb292ac55d1da1430e07690c30101494e22b848a843f017410f52518ab23e72170c2e105c606ac86e524f88ea1032926c55310c1492e2af8daca44316fc428886524421762924c05d23c9491e603864f17a102ee03180baa48b3fc411e52438c223112920c1ad115d48fe04e829f01c548f622f83630765330608b8cc0a47706cc0b481d2a4730d541a78724a46f06b40a7523581ee11ac21980b1003e103245bc563116d48ce32c8fb8a4630c6c8c1522f81da0202916c55710c1223e23381df111d48ae0978fe0a4530afc90b52278246443a912c4bb0b2213ea269c55d09a5488e35e86af0601382e6fa85f71c15488631f8201243f092c13f521d8d7a0c1290dc2af0bd547ee208865721ea324a8fbc619238d367e22c8d9e9aeb069c6ba463d8c9218f231fc6490c7d008e37f802297af15745eb4e4d8cbe3932783c6491e0d33de32d8cf68af303a42bc417586a205d26fcc7451bf145a62b091faa14b1be48fb422b80ce08aa832c6fd031114a603285288be30194832444d80ca17c2225c44d0e3e112a118c5f71b5e4294118488f8bee223c2405167879a00f403f47bf8f7e1ddc03e8005045d40ee049903a84df459c136c70304da09bc8b4516790c21d8c3f98fd522ce0d2a7e4c5510ec504de7e481369bf31b5c39d82a91bf1486602680868cfb1b7433e873ca1af03f486b5217824e443a664c6771991102620485408b17162c628521586660cc4071521380a21da2908c099013e1142907c09b013e151a906c15506013aae06c8eaaa4171afc67e51018a9e4402732c0d31cc948260e1833ea40f11ac25552058ed202ca901c67504b9480620880849df3172477c51ff8caa0a1a8c5c6e7231547f68de868aa3f71604666408b8f82022c3c651f98736114a8fbc6fb16d147d61ca84b709b94786329864d16613be632a91e09ca73cb47298ef8a3cb027c8f251f18e0247c24abc7c1010a255c3d451f385fa45fc18a51f181b23eb625d8fac87fb0ff42a251ef81b6103a8c7c0cb231d47b606d8f868117406c04582630f7947ae0dc811702b147a606680e109561a2a8f3c1bb200132760168c9ca3cb0dac01951e38826171c1b585eaa3c300740189094a3bf40dc7c351dda37a22aa4abd01b12ad476e31c824ea3b33e5c042437786ee10328ebc2fd02e20c127fcc1531ff233f47a2c2a504753d0e154867e9c0b38147a183c91e8947568c28546a3a740dc2084a478bee291a8e8ca171482121451146e58dca036436051b5a36a2c4a84dc03900fd076e2ab81da9bff37fc6f9909b1de528ee51883ff1475473e06680cb067d139e26f84e703e53aae3738eaaa3972c0448b40d9858a472a06bc06f01b2035a8e6c2e90d8146f606680cf0cfd37fe8de8dfea3970b1c01951c988de12aa8e3c2a70475450e0339142a38b0c5405951c38aae470624285a69bc337845aa51bf96ce198c5b151bd8492090c6fa51bb8dce12fc16386c08607249c2ce81c106053fe63738ff8a373054c17d4d039a06147a6ffcf13213637fa8dbc2c906d904ee02d813aa36b0c7456351b3897a0dea76fc2bf1581300e52082271805035e03680d7067e0bea76dc4c1081d246e106891a880f3e6464984071f45378e76f8de307963b6a8afc20d22bd46c606680cb068118f62df863ca35f1be437d8bf089430e1c25051ad8b0e3452250c3851715124e250849301c5467e6c58dad15fd431e86385d891631b8c36085cb11610e461c884dc909f19441068763109e3f5416882cb02461a748cf84dc9edf19247b751ab8cae114a558c6510c922ac28d4c0f10915469e3a3873ea34b1d1c39e51a38e8e41da799cf330c7d031614580c4a3431bf46c5479f8d9e1e7a802c6510c922a527b7c6eb1ede40127eec7471fb90c9604f8324a18308348604ecf8ec63e944168ecea33f0df42ee519d8cae1d3231fc5bf0c7d42d610590b4a25f1bec897519b870a0ffa859c20d21653e4e41385bf1f25466616891979fe61e728cac2270bf9464e3a28c8f08fa37e2214c3f908512f2607c808c950f2f24543519182563f3a8c7c0df0955463623a8410a31712f4360518988d610428c3c3f506fa11220edc48503b5302e37c86fb1815461623a840e8f8f07843ae87c72211460e2b7873ea3034604329864b152946065dc864d14fd) (q (ReplayFast.packedGroup 6 0x47dc2f68e3d246e119498e414d8196037411c801d03da4c7c0ad905502994c7e44c807981ba36f403c8db3264101e603c92f3836638aa03cc60b1c8a184471e84671b7a01e406e823903da0536717931f1b7901e671e8e450bda068c169814d0f3644941dc83bb00f2003400885f1053a0a5c9798e38a647037431d53219c5e4c7e1248e34a63b1e6c89283b8a63720ec40447f1a61206cc0d881b51c5638b471c87f11c624c5c132531989da38f23f8c0650fe24c5e0768e348fe306d471c829d036e390c3968469036238b404981a301ba1e2439491370fe219bc2f6823f1b760b4c6ba8e32a62b003471983bb0bda36ea989d25f012a38ca988c2d304714c3e07780baa5e74bcc719530d8d0a39027ddce4508ba03c42f6828909da38ac03281ab112638c414f8e331b6e20fc337872d260d224e0d5806505b20024856908721d2003c11940098012002c44945f581e20a2415282a11c6238cc97592ed1c5e3bd47dd85f4a61702540f28229211638bc12381031b7940be119902f11194c2623384691c7a4c1e2728e4285ef38ac17b8e3883f30a2c13082b483ef07dc0fc8c4f18963af2943c1591c55231e1458261118e4a1a0b7c1ad035238ac716816f0317062c6de530587b63902981c3cb0b5639026a3c18f1c590a5604a829521590db61b68d46a60306ac97fce3705de38aa936c28905160a341488e331c6249b47225261a4c21da297ec24303be0a34078847d08ee390c71f809708b201a469b923d1016429c81390ad045a06b40d482d31c5605bc716418b9a6e38d40788249007602043b89047031638c414d92fc831734dc71a80f1049200ec04087790fae1dc4823818b0bda4bec97ece4508ee48f471f52fb9c6a092407882911b760ad41308e328317062c71f84770cda391297cc0f91b0636f469b824900764bd297bc01b1a754bd607780809a6f0f2c1e38dbd100638ea2fac2610be921a69758e3103da03c443490a7107e119c034866d0bda36ec6d98e33054a36dc71c81ab1c5608f43e9c2ef1c6d19b61e5846707710ade31c828b012a34dc13087cd21721fc43e991210cda0c8415b52f3a4be4bc61758e3687af0d8c1af8e3d1c760f5c028513f812a44fa977cd331c594bb612182471c5e36f497588071c814bae14d8dbd0d4a38da930c1851c6d0a6e078829b048e0f2c63d4cc1885e4982408c42f1c7509561468067111640240ee81e504be095471947579c5613dc721434d8002002c1a64437886e38e40d381ab1c5a330471544378346313c625873924720cfa1a0c459068221a440890a7103e0ed48d4835b082e46121a0c475013e01bc0d1829101e21164337872706820ed485388232352123c20b859f230a1fec0178e2d034e069471c8e2b054a0bdc0718757039605621a0c1a3189e312c1ad835d230a3e8c71d8565086e14fc71681a7034a38e471582a524720bdc1a0416982d238da8d8c1711c6d05a63b58169022e38b40d481a71c8638e41a889512362161c0ea52e982da38da973c5f706ba119c1dd46018c0e18021eac3d511494b963a380e31992065c6284eff8df63bfa545c6510c9e2a2a586cb0d063a2b0a75ec4eb09c21b02725d1b516d52bfe7b28afe9c8f391c13382611c95391e72382631d7926f609789bca5c7036467e497b824e04bc4bd52e18e8e4a2a77fc6fd16953bee6c78eae9d6f3bec75b841f1c813bee21284191c7d3bde77f8ef7051e3bea77fc28b052a3bfa556c0ef155a494a2bdc6c50af54b7e0b88c28a5bb187431752db80ba0eaa78ac6c31e2920861af8820a543015c36286c72541208620c92530c72208482e8400a5b3016c09e52a186d64a82929c41924a54b5e0ad8138a5ab04bc4b852d38d860c3461452d1a236122a967c5b50a3d19b614b866ca59b354c2268011076514de0de8537202520de25788370a654b2e18e8ac0a59304740c752c781f64862962c31d1571281e4e78a0680a30144044421f875200c410f52c38aba157c5db5295825e335a4a5c0d1018e240c0eb4945825e4a5249cc65b127124de2ae855f0ab224dc72e89449277049c8b049398ad60e6c90849098dfa2422451c8a31276153449c48a38aa2155c4a5473391461cca1fec70101aa034404f809b07f94b0604c809d0e261c5c14252bf84ce098c7404dfb865e30d26f8c5591135370e3c090a7247937067f9909c9b7f37046f88dbf04c2370a6f8c26304ce37c26f7c4db075137066e08def04d237ea95ec4bb0a913ac61058eb11fcd4aee018802f05914ae632c874c855f15ac1cd82af19ed4ade37d864b0abe218285ac649216946de2ac855d1671326601784c1193246dc2a052b58e0a4a3a959c5530aba2cda3c2c6ff0f094ac62a9855916892de62ac855316f1389e32e83a11c4d25362c8894c824b0b0c09282cca55f156443052ada22e14b2955c71d0e32027404c8283011d1f763ee869d0bb54aa632790bca54f03bc0768d54829704040a541e783be079c165514d887232525ccc05d17320ea24ebc9d7229a2a82952c69d059526ee09789ba8443088491e52918ca24a42951c0ab050d4a8621c83aaa53f110464a529d835622ba94dc5bd1f35459e0779166a53307bc924512f8c9244ba94bc59918a1465636a9194a52b15747d25293916a1502948c20d21790bce360861d1fe20a941798238a51f) (ReplayFast.packedGroup 6 0x19c08b8e2d055238e497f8119076a024c08d80ff005a313c625814d02da06343d590670f961e24667846504be390c10d84f9181d05b600d8151019a0f5c72282a71c6238d430d82a31c66180471b81e507f608bc0b68dbd00ce4bfc1da81171c5a024c290863b0ee6448422f8459076238fc72091db1eea4c9a31dc52102a20f5c72282a9054638e4719801b019a38d41538e310c36053471b81e507f605b46de80e1005e00b485c87ff199e094c12f821b1f0e17442f48e3f1c760d8c1fc83c9007a0e2a0b6c16d20a9186e12392e91b7918060a883d71c8a0a9c7188067022e38b471a92ff076a038404983fb01fe00bc3dd90e920a242b4278c18d08be13c21ebc3d71c6913c629083e19f0e38fa1ebc3d71c6238dc08c811b005a0bbc935823c87af0544066801b07ae091c9768dbd07c238f21ebd2ff09d2390c23491f7076a019c08b8e2d01260fec85690a72222409c1eb8e3d0bee120684c848087af0ed408b8e2d01260fec0a880e1023604640178c4f18960f5c248c3c5110d0f5e6b880bb0bda00f499743b5822e0b6e71681a9038f13a47214151a632054472282db004e008403c81c701c6186c71883fb01ca22646c18d3718f636f216dc1c7023604640178c4f18960b6c71e83dd110d0b6e30d8e3102a20f5c7224151805e045c08c811b038e009c010807901c6313c625861b1c62180431d80e502a238e40338e2d01260fec1da87391c8606a43c4883b05b61f2471f43b580f20d0c1768e3685b706a42978f430e4e15fa0e3c1511c72186c7188067022e38b404983fb004e033c22a8233038e0ed471e83d71c8a1dd423e847705b639021ebd2ed1c690ed60e3861b1c6208cc9918e3308aa033c03381171c5a024c1fd847908e611ec7218e3f1c8a06a42978729021e21d41eb82d5a65a36f20e3d3231c66045c716811b038e38f423c847308f6390c2a48e3f20e239120e3c2d51c82186c7188233264638cc22a8067022e38b404983fb038e391423e847705b7390c71f81a91a6e1caa0e3c1e508aa045c71683fb003612042fb87c3227e44940d481c71c860d8c23a8e3e85ab08cc9918e3308aa033c0a88e390c3638c408b8e2d07f6009c236877508de38f47228e430bee06a489f423391324c5c6de41c788aa033c1da8251078a071c6de4151822e38b407f815109e2419c119847d08ee21c4721423382a2046c08c8c4f189618042789067022e38b40d380ff005e271c1198e3f1f4614840c64233805e05444e38233022e38b404983fb034e186c71880670232046c013802100f2038c31d91110f9613c489b906701fe00b46278c4b04ba19fc71987270e6a07946ba8ccf0d8212440c682db05aa16ec3269064938f045c716802f023613c483380ff1c861f24438cd691c7d1f267c3840f0aca150a31dc63b1c8611849798e3e8c77313c62584f71c7a1164720863b08be38fa31dc4a3205613e436044f182a208cc08b8e2d034e186c71880670126046c08c83fb005e1e242788e430c76116427b8e3c8c77054408b8e2d034e024c1fd861b1c62019c1198789004e008403c84550c2f360c07144f1989e312c22d84651c7a185c982908084670084013807901ca4c9407184711c81054608b8e2d0c3638c4010802700f239140a880e5264a038c720846d08de11ac71e8e431c7e14bc119436784ba38ca119cdaf263621c20a8ce45022e38b40d3861b1c62019c04983fb189a18ec2789111215a409c853815109da38f42fb92e719a60eec71d83c500260d9c1b2888b04660b6c16a92131c6e1a846de887900f61bac37a89c68c771b8c2f68e45022e38b40d3831b0c3638c40338093023604641fd80ff005e006c0168c4f18961b042e2825d1c66079431d8ccf04a6097c31c8e3f09e21e2489f9067031a086c2908e2f1f46082472187430e5a2d7a278c119022e11a42338e4309e238f231dc09307f603fc3e490b920ce44840c6846708c6148471e8fc11c7d186e3e9863a8c2b185430d86c0a4d7312c62786e324d518ee016823887f74cc4144802d04724cc431d8e45053a0fea31dd331051200b431d53319c620a4c7198289264700b412e52f388ee369a11ac2c5046a1732917c45d053a42b28edc247245d42a60b590d49b1f0f1c85447f1852e476a226c44d076501e68fb8079264639049798e3d01be0f3471d8c450c121fc47224079a646390403c845b1c864bcc14cc4e51c7901e69918e41264a363c03c8e31034622640d881b51b7a38b471c8093053235c4996c2471c694c9607791f69b1f17b49798e3d2646390403c8e3100ce068c06f9325265a0f0c69783691c7e025c6c78148a64b01e4718829926494cbe6228e3aa65b4bcc995c3dd1c794c9e01e8e3aa5e74c9c9795329878e306a993d3231c82116403c8e31113206c40da8dbd1c5a38e40778264a6474c8c8fb5325836a38e2991c7f1263f1a14722531d9b72097297fc0ed23ef22646de4d5781da49a203cc89900f10fee9788e3880f301e472287f11b7901e699181ed03ea01e40a6ce331c5e38d413e83fa80f3032c06e814d1c56355c03c91f704720074974d2e920a947de0a692fe9aaf053471580cb01ba056c6ab8dbd20aa00743e982389aaf053471580dd1c6e4c841778b48829b03740a682d3113236f403c87f100f6391499081b1036e07b46d98d571c86))) (q (ReplayFast.packedGroup 6 0x23221d8c03d079a2ab20b4c2d302d238aa1b3c4d707450bde1e592f485ab118c1e6882084ab08840404211848a077c01d92f504221edc3bc424180e2038c01583c28447056c0ac41f59fe208ea0c5c459078e25a20b6ce3d1c6205b4717818b1c8a0a6c8fb416d851a01a4992845525d6391423b847d1c7e390c04b83631a6e410c0108079035a38ac44c8dbd247a202c89290270ef6020c1d8815b02d9062e97e818a82df391423b8e3f08fa390c69b8363012e01a4992845503da07d47178e330516410c0b781f7835a06bc17b418da64a0a9414f82a71c7238cc72281ab012a48ba0b6c2d302b105460b8815909c613bc8e6411b9b3238b208bc36907a903fe30881f70475008601782551c7a046c716802108aa119422f8e431c7e14fc7c340218042009c03c81511c8603fc1118e4508fa038c6c182d501fe09040a88e43031a05b471882551c7a045c715806507f6226469b8dbd1c6a2c441b3880b224a409c3bd83b5028a020a1b3c2551c7a34dc1118e4502a2390c16a88991b7a045c71583fb00ca03fc0c6824116221a0423e811b1c5a00bc91e83b31c7e0d7429f840d1c7610d421b42d582da38c4119c89905a9088e71a82551c7a05b471881511c8603fc0108027113214946de829b1c8103fe0b68e3104aa38f408b8e2b07f6088c11980ff1c8a17dc4498e39054238d471992ed0bea3bd472087c3224a36bc9738e3f1eea38ea07fc16d1c62045c71583fb01fe0aa41518e391c6606ac16c8632844705b471881511c86046c71681171c560fec07f853f1c7e025c11983671c8a0aa471c81ab04450d9e119811b1c5a0544721853f1c7e14840b68e3104aa38f408b8e2b07f617dc44984051c7218e41508e3282db05b408d8e2d023e0474935416d86ce38d497f81171c560a9471c81ab053e38cc04a816c86cf046c716811f005e006c0108027005a313c62582390476181437242958b3e12220c6c021004e01e4072932501c611bc7204151805a06347188295054a4c440c68e31052a0a9408b8e2b035a0fec07f8151210e025488f8e3282a300b40a885ed04750a5671c82551c7a03fc08b8e2b06ce48dc3cd91252112063471881ad00ca0fec1199087052a4c521b3c18d1c620b4c08b82550ade046c716811f005a169411e418d831a38d2120c02d012a0d9a0c6c1171c5606b41fd80ff00364bfc0c68dbd07c239141208bfd1aa50906016824087c34bfc08b8e2b035a095471e83fb07af17dc976814c831b4bfc08b8e2b035a095471e83fb005a091c0a685f71c8a0634120c09524ee38ca0c6c1171c560fec0d68e3701fe354c843815b05a60b644a78e38829b329c92d83ba8237063472281171c56069404982551c7a01941fd8e3525fe0f5c3949125023611dc2388e3f1c820d8c69b83b2823738d497f81171c5606941fd809300ca0f5c3948841029a38c412082d91c720b4c08d818d1c8a01e455f8e430686045c71581a5005e1c9c2bf85210a5e0f821ebc1171c560534718824105b238e41698e350236063472282551c7a01e42328abf1c85090671a811b04aa38f4010802700f2090471a92ff07ad090622a84590c2d046e97f818d1c8a053471881171c56069412a8e3d07f603fc01780e105520a8c71c8e3305b2046c27883d6831b08cc12a8e3d08ce053471885f7022e38ac0d2809300ca0fec8888729204e449471a92ed0901054612a8e3d022e38ac07f8021004e01e4072932501c63904237846b1c8621bc71f414d8466061c0c6814d005a05441eb414d84aa38f408b802d08ce3914153814d0481063611985ed0c16063412a8e3d1c8a119c1ebc1171c56024c0d280ff07f6421a0c6c2551c7a391423381171c560694049806507f603fc017802d05a638d497f823922421ca40709051224a06342908f871c7e0d8c1dd42558c3636f427c85ed07ae0b4c08b8e2b07f600bc6278c4b0c7638c416c8e391c6e095405c81ad034a05147218e2d08f20d4408e811f1a6638cc71a81e5048e08bc82b87710922020a12ac63b1c6238d41fd92ff0c3213e42f6861b1b7a091c89f8e33022e38ac1eb82d91c720b4c12a872b01260d14977472ba5fe095415c800b1d261f5231dc61109f1186e27c83bd0036498230cc3d705a6045c715802d00f24c2471b8e45197e38c416c8e3905520d4419c46019c72357c71944f9805e13e41ee83c289f30f5c16981171c560fec07f802d01c2033c22a847908e611b41208e431c7e390471881ad012e4c9416c8e391c6e354c0ad895087af045c71583fb01fe0f5c22a847908e611b47218e3f1c8206b404b9325210d0f5e00d83dd07ae390427c8f271b7913e671a83d71c8200bc1ee84bf0786045c71580ff00f2139472181ad029e3ebc27c815b1b06379a27cd2ff0bda045c71583fb189e312c3df8e310c2a186408e8e451c5a11a481d43d7a60e4c9401783dd078617b425f81171c560fec07f8c4f189606b422d9087012600247168e31023a18521d8c3b101010ed612391db07630014116416d87f603fc016908702a30b4c11e414d858e3a3a08dc7ab03d21f2c3d390e903ca0b64667822d055a0c8a08bc3fb01fe00bc08b8e2d012605441da83d71c8a0a9c71a8e3125fe019c08d8e3d09ee390c9798e3f1ad21184820411b82a20f5c72282a71c620a8c71981e507f6006c0668e350c36) (q (ReplayFast.packedGroup 6 0x39040368e3d00e238d403c816d04460f0c6af80e31c720a8c7dd42239c6a030c718828d25fe22646de806302d201b471e84731c7e025c123900904be03840fc8e33189e312c27084eb04ad07e601a8e4102d201b471e8e35018638c414688991b7a091c97f8063012a079489f8db7215a17b43e590cf01fe38ec1b4816d1a5e420471f8e450c72094a0b6c8991b7a38d40618e31048e00d472090cf01fe38ec03683d31c7903fe01e83cd25e900d6342806d1c7a11b403888991b7a38d40618e31048e4bfc03c80ff03f2357c71982230bda0f4471d803d006a205486790e900fa051441c403582da01b471e846d044617b41e1835b006a38fc722807900e203fc0fc8d5f1c6618e40b4802110ea100429084170d0e16bc72181a9200238b2111c0351c7e39140368e3d08da01e403880ff03f2357c7198639018638c40b48e35051a22646de8247202a3bd207fc0351c7e025c0368e3d08da05a40388e35018638c414688991b7a091c97f807901fe44fc111860081ff38d40618e31051a4bfc01a8e3f012e22646de806302d2391465187d100da38f412380790bda0f4471d803d01fe2aca111c1691c6a030c718828d113236f412392ff00c6008403c888b1112001416982d91566088c71541f99c7206ac0d7875682db01b415b403580da38f40b6806d1c7a17b41de80c300f201b471e807120d638d472281f9055638e41b8809f08da05a4718828d25fe00846278c4b1f66224c71584f509ee36e43a18033006a07e471c806d1c7a05a471a92ff018638c414688931c5613dc721872d035e13d41b8846d113236f41238063189e312c4438231119e2aca118c02100f2056c0ac82e91c6d07e60368e3d08da05a40388e35018638c497f80791abe38cc1ed8d2f0bda4c2c0fbc4ed03b3139471581ad1c8505b61ed8d2e82d301b471e807100f24c2472281691c86116c2308e411c7e0f6483586751a5d05a614c806d82da008403c81d905a601b41924151a3620562036c16903b2054471c88991b7a38d40618e31048e0a340368e41031a4bfc3b28079035a390c71b9303030634d20a2c2d3004201e40ad8145250d07660368e41113236f471a92ff018638c41468247031a1a147228765079238ec1188404831b17dc98f416d88be119471f8e4300da390423788991b7a05b41e283c926062044255416d80da390471a80c31c620a3444c8dbd048e4bfc63d931e82d338d40618e31051a4bfc0b48e4508ce0f5a0b4d30d00db0ebc71a80c31c620a3444c8dbd048e4bfc03c829b02da0f2c22c8e4502d238cc04e82a301c601b4715818d114e05ba0c6c1ab03b238e20b4c0c31c6222646de8e35048e0a6c72283af02da05a471c82a9031a07647158c4101360b6a0ecc2a900f20694716809b1286038a0c6c0c31c62025422c88991b7a0f2c71a828d048e4bfc0b7c063162105a60618e3103ca025422c88991b7a0f2c71a828d048e4bfc0318b1108b222646de83cb1c6a030c718828d048e054411687c320ae1dc48ed800718b505460d58168818738d497f88991b7a018c0618289054e0a7c1528e451c6638e404a816f1c8211740c68e3d079607e471781ed10d205442f6866f0cd61cb431c8e431c7e353c1a08d8f1c75054606182a702de054403c8e370dea060c317865511561a2c2db81d8831b05440b78e4101860a7c71982a71c8a038471a92ff113236f492186111c7634bc16a8e3e82a3030c1538e451c6a05bc720829f1c6602541528e390512034c97f88991b7a0f140fc8e2f02a24cac1e2845d25fe22646de818d0bda254c0fb81ed00de22646de8021006a00f40198e3b071e08720c6c3e107f5054671a83dd1c7a103471d88991b7a38d471b92ff01860a9c722829f1c660f140fc8e2f02de390422e806306ba05444a982ef1c56133c0c64151913236f4031802100f2313c62585ed0c0a09440a890a7031a38aa0b7c3ed02dd0ade1ed8e3c83f300ec12480810ef21f5c0fc416f81860a7c71982a71c8a38d46278c4b056e38f43088c531a5e0dd471f863902de254c8c589551c6d05be71988991b7a38bc13e824902dd0ade1ea82b7080b330471f42b781860a7c71982a71c8a0f5423382a51c7238d497f88991b7a018c20282b71c5d103644c8dbd049238bc202c1ed1a9d0f5606180e11c6e1bd42da8183021612aa0fbd301017505be13089dc818701bc71a92ff113236f40318079018639048358e3f012e07dc71e816f08be0d8c12486851c5e38dc7228db320da2d2417782910bda38e471581ab0ecd07de0618e4100de01e423680e3005618441ed8c5282df030c720806f00f205bc721846f247e038c719868507a905be0618e411c6a008403c86851c8a05bc0fb81ad064b3df4715416f85220d8c22f809725fe22646de8063215a429c1dd829125fe22646de806319461f443b880790bda36cc717926901ff056c14890ef21a9030e71a88991b7a01e46278c4b01fe38f422c816f0bda182c30786051c8a0a441f083fb049238bc71b886920da2d24177866f1c720b9c715872d0d8206ac72180c31c7e11d429d832487f74bfc44c8dbd05ee00d4003803d0076094471d8e2f101617a40f687d720ea086a1f0c8991b7a1dc4823866c82df03fc71e8e35113236f403c8db31c5e00ec12482f70ef21f5c97d823b02de400a1eace450c72) (ReplayFast.packedGroup 6 0x198c2fe448198ca1512138c0a30abe1f3c138411982320b22185c4db061511e62da889488e3016c6f742f185e2391c7244455a5760dca09bc05b09b604da17fc6db06123b94506832f0c4613a417f82fb058a471a21bc45d1d19103617f8301054a07d2202c20b07c10fee22c848a87c3209c38388510fca0f5a1edc651041a21347f983d7a54a17621ead28f13e50ef610c821d0cb244a21dcc6c51c9a47c21dbc4830ae644d21dad21525c233221cec60b24ad0e3e33d873a86db1b34865434d8e960d620a8c47502a10d060c78195037a1502001c46300050c9670e841d1c350b6e7278edc85b30b6416d8a1e8617016c79283a885e302847238ebb04d23b12174c0a104c6394a16dca0f05b20e0450942d991aa283a16ac12f024e26da15bc0f501690aae2ae8e208537114c2b28f8708950a664ff873e84cb11846be425385ee116486d42518ec61a542eb4233862e19649414231a5263dca117c0f500a602c2115c6df2349088e30e866105bd0636105818d05a1086e0bd92c683f300b400d821a83ef013c3b441dd838620620ecc6570ea23db209fc751027d071e3248f9280e70e74039418d921a176a0c5c6f102be1e84441416d8cbe09f414387231db2113a0b4c453089e05461b58f86828b1a34778411b863640c207fc02f0eb103261ee86111a5d030e389872106b102f676a8ea302ba383a03cc1b1251901b60de900080d7024414582632011013625a86cb09ba0df449540358cba17aa010c55d0ab22f82009c6bd0d5e0bf2007c45b035e2122005c2a91b29002621c9164800f260c4cf831d131500160268c4880070d7c6b64001800249b471a4001806a00040018e3d1b06116c9834003806a11646c14001801e0004718800325e222646de880f2641000e0008e31001e000c0ad8e3705d6253a001c003000e38ac0d28e2d001e00846cc4003801e00047188005000e38ac01a80e5113236f40318ab3000600ec2f88e2f05a60542002c021000900060078e3706a20002002c0930235000644c8dbd00f2000471781df006a0394066800f046600143b89057045a0b4c0048e35118e38cc11780071c56004c699822b034a38b2004c0011c5e077c11980050ee2415c1168e37001e00d407288991b7a018c0a2884906a2002a002c0011c5e077c44c8dbd007608cc00780071c5600d407280cf189e312c04083c51c6e360c07f82f71c6a38ec71e81f706d2311427085ed110e422c6a18008800308cc01a80c9113236f40108d8300d61dc407f8e3b00021f0c8139125000a025404b8e33253238fa002c8991b7a00d40038e2b1b06039482c8e4309ca38f41e58af105ed00061198035113236f40008d8300d61dc407f8e3b00ba00140078e3706a2056c1854005913236f407f8e3b006a0324063802103ba001401982f706d238f2035c00f113236f40038e2b1c6e0d44119803501ca018c0109057001621240d2811a80170254049800b1c6638b4035822c800308cc01a80e51c6a030c1a2875f046600d407288991b7a01f405e800100d9030e71a8233001e001c7158035019a22646de8079002601b40d68e431b0607dc71e829b1c8a1ce419f40bd806a001c7158d83035a390c07288991b7a020c69b829880db38d40038e2b1132450c6de4013800e38ac01a80e5113236f404a8093017a38cc716806b2059003e71a8013113236f40078249048e05a471781ed1c61003e01a80e5113236f403180071c5638e40d5806d215a43a484480c31c620b640b6800f207105460f68035019a08e2061c013000e38ac71c81ab113236f4031803501ca01b4424877102a238ec0668b49018638ba036c0131c72001c7158035019a03240108095012e002c7198e3f00da38bc0f792491c7605a40a8877120ae05b45a48e3082db0b641164169806a033444c8dbd048e08e47184151806a22646de80ff1b0501b600980071c5638e444c8dbd049201b471882d9117501b698980139c72004c0368e30818700d406780c280db01b40498e2d004201e40c7406d800e38ac0d5803501ca033444c8dbd00c621248568771214e05440368e351c7603fc1248e2f20fe36cc71e85ed031505466c1803480db001c71581ab113236f4031803501ca21243b880cf0192031c0108c4f189638d471b82e705e201b471780c3a5f2490c71e406d83da0db2009c035000e38ac71c80e5004201e41328d46800f4c6471a80c31c620a3444c8dbd048e001c3b8904720ae01b40a8818d045e004c1db4151800e1dc4823806d1c6a030c718828d113236f412390570042390422c83b3002608b4169876b1c6d01b60038771018638c444c8dbd079639040c684e900da390a003c02100f2054471a80c31c620b4c0e3828d113236f4123803508ca360c69b82f7076a001c62d87c28187008403c91b10fa60562036c465208e00d444c8dbd07720f2c6c14035806a01b471e81d900da4c6201ac0351c8205a40368e3d00e238d40618e31051a22646de824725fe008403c81f91c6605b471d803d079a03fc05d834d0ee2025c00585ed20ae38fc697822d08e60b4c6af8e3905b238ac286815882db07e4719809d006a39040b4806d1c7a01c471a80c31c620a3444c8dbd25fe018c03c836902da42b404b8e3f08e6357c0718e3905463eec0368e3d012e38fc2398c4482db07e4719809d006a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bac90b8883057a1e847c6815f062a05044384071804a36b2010c025004222d403880c91b5a1c8c2ac855f0d9612ec8db8b2d09ba341c1be8b5112562d52064c31706f203242ac855d10822f8a064c07105ba0c5c1bc802511122482038c2dd062e0de45b58021009b15bc16e80250df249445ab40218042143441c4021809a12ec391854118ea13ec1b8847300e20094907871d0e1e221c06482bd01b20084378887b1fe60b34091888b1b5a46dc2af807311271564596488b85ba0c5c1bc802516b224842ac8889927621d6281899e80430c5c38e84bb0e1e221c1bc82bd05ba0094010887516d5008616e8317225a008243ac6f91f4a2514093899d0a062d0241dc55916ad1f4e9478a048f87322c05246e58e3a1c3c45340c986e211cc63a80c9110e204417d404d897631d427d83dd0e4631d475f861f062e0de485282dd004a01345ae8b510ab2467a026c379214a1b945ab8b591dbe1c8c6d686cb221e048c8db804d16a91efe28189c28dcb0de42ac87070ec61fe488986f10b272b1c5b58911162512462ac8dac86f31c8c38b859111da1b7c39f837910e90b7618b895083774b247e8818e804b0094316883b0f86222c012849d092206ec2b782dd06f220ec38b87210b26192437290ab05bd1b968648bf08b2718ac24e856f0e2e1c8485582df0fa5124601281bb0b0215bc16e83790c4a12421dcc373110d0b9e4da8649137101be0748522804b01bc012883b05ce143c3df864916cd0b9e4a781ba846f420c90990f108a501be037802504471ba4317406f804a1c8c40581bb0ade0b741bc86e710761f0c111806f0d7a08dc7f1831b0c0a0c1211bc7d30c922da2111c6e90f7e1924598406f837613942c9858f0ade0b7437384bb0e46483c38b872105ce0b7c111866100de08dc7ec80e285cf1c8c205831710761ba40dd85810a3e202c2c982dd06f212ec907871d0e1e1c8406b801703061b9444980ad04fa0174613845281af43245c940258376139439185810ade0b741bc86e710761f0c25d920f0e1e18a406b8025111622244508f8d0b8a0b9c1dc8223126522864508df721922f8a450c2df1fce220c4238ffb1bc1222639187c310760b741bc81bb004a222c2c0856f0976483c49783b90b8a12465ab8b6b16ce2d8c7fd88a12209009616e84bb0e461c740188025005e007c2e3834123ca124433740d7907606ec31487231016164c16e83790dce1f0c25d920f062e1c7438780d711121af49648f7309220dac1dc888b9666432459444918d7a0b743e184bb0e46483c38e870f0e2e1c842f5820104f2085406c84911e762cca444cf8d0819184e8648b708377184c16e84bb0e46333463a854119fe06ec06482fa90ff231c16646158e3a1c3c30a83048c27060c37a888a83770b7425d8723199a31d467f85410e3a1c3c0dd92c907ba21fa1bcc6e709761c8c38e87170b222534476873f10420cdc2a0847718ea0de40c78cff005a3604309862b0b9d0b7618b87230e2e0b742c8888911d90b7641d831705b9254628788c8929f0c5c2c081d4928704bc4d046d3a1922b3216ec72310161c1416e8b15156e2c1c369812f1286143c7688b1292870afc4c592171626232628381d485bb1c1416e870503aa143c464812f1da2250c5b548c991922af24a1c7df157a3b445634921968643245b542dd8676141c284830f05ba2af456388d51da10b7609c82bf11aa39d474d82dd063a443c5b548d5825e049c4c848c996863cac5a048c7825e2cfa45dd22b1675229e30a83009127338488f82fa91170c5c18a48898dbe1cfc43ac1bb053121c638e870f0d820c04302906090df13f40ea486989fa210628181d48f871f0c41dc4fd0a0620e618b81d48f871f0c314864b10722cfc3828fec9073192c5b3483787ba13ea410c4bb0b2223b436f873f1e6a20460dd92c88f9f202c75f47c38c9e1f0c3e7850920461c14283864b16ba3b445f247cf8f86193c32587cf062e203e28781d4901713a463a8ccc8fa743245f447d1961a2d7a3e7cc070f9343245f247c38c9e105c3e18b5f0976164486386df07de31d47eb84fa8f87140427f84fd0c9e2d745a8864f0e0a3f9c441884723822c7a3dfcb3b21922d723ddc6b30d561ae435f931c8a8f16646c343418682151a241c6d109051ede1bc92f28a9f153c41b440b881632623d5c1b718711e9e22e91a8833f15740cf419d8ab206723bac45f222908ce3a9823282f71164994400582f600123b5c1b321510e462b583908117413c04547678cae315a3b2c0e724c51d7e01b92788eb3196433643ef8ac6335210dc3ef04351d5e36f92968e87024472b473581ee4a7a2f3c3c70bcd1cb632c8286860711f4181472b8caa4252340c55d208919ee32690b28cdf1c047d6466d862e0a1a31dc6491e6518ce2e38fa88b9b0b142e6461b8cae3a120bec17d115d186610c821d03de49fa30bc0f51929183e02c8fe48c03015c1b58439074d17d61518cb68be306bc39689208bb743e47aa45b7854a08fa2d2c3dd114915fe3388a0c8ae7165462843bd8cb20ef4143453b8ab21d8a292c5690f0913e62e28cf689ef1b1486944f58cb23e02278c5bd0c9e3e9c73344ef80ae414a09fc6c7027d101e055840689a70c5c3a98358899f04bc269421f80ba087a248c5650cb6102c1c984508917047463644838b86) (ReplayFast.packedGroup 6 0xe20b800291b7462c75548d5809e07b4315821c85b7393c16d8e51084a3b8a247c45d091d22d6027821c914f236c96c85ea9143111464a488b80aa0872444c4a90d15093e0f28293049d20c62ae812f11811fd623b840e8fbf027463c47c382fe072c00547318d8e307a2fccf651ed21cc22c1c7470d161cec07d83f1239114ce95f80008a5315842c18544888f025414590ac87ef1dd482f923c85bb113c2fc84488317062c5e586531551062e328864f151101365588aa90c9a301a010c0ff1919001e026800705ba2d5c003802105ba2d341fb812f032a062c00382dd07ee04bc38b8fe1158e1b9c7ef883110561fe4421834906363fec68e856f0e7e2daa1fbc04d062e210400382dd1681062e02683171616008418b8b09000e062c18b8b1283170c5c0c58501160d062e12f8317004201340038b7903161e7442183f705a6111c2878b12888f1bf42238831105e1ecc3f28873025e0b443e1898a888f04bc7ef43f78fea1a440cacfc71fbd062e41587f51fbd047e0ca90131da6047c01780df078613ea0b4c7230e4205a2064c1bd202501068cb86b0804b1b7c1b485470785001e003804d00424ac40128b450dfa3b1c012804d0082032458e4041804a001c026804081930c5c026802516160084958800703162d4432786f122b621ec10590310f5a03240d0828f058315e484690b083171f7c18b804d004a2c2c0108b452562001c2e8890b0a061bc48ad899510f6220c818818b0f5a3fcc41a87a10192066c0d0828f034a3f8416682c1024a0584074869f00f614a4843844707ee14ca3efc04d000e009401092b11da22ce2020c6250c562d4c5a889fb1d6a3fda012c0410fbe008402692b1000e0c5c01247df800e0c5c02087df1bbe2ada3efc021009a4ac400383170082458412f82d311122c3c3668f3f0dd621ec44187ad0f42211c3ef87c382c2057c0cd81a10b4e03bc01d888d084e1f0a444c3170042010458488890ade37da444cdf71a2a15c458a4041804201349588007008203261a586ef0fe61a4c857404181920a3c8b087170e42097c378915b10f6220c10087ad108e066c0d08ffb0b4e069c050804101d211fc22d84270a4623e40b6c16d0d15221e9628b2690eb1cfc423856f1ff521c60da928a8b4703e4081458790861fcc1a492310b45001e02685870a06001c414c1271329001e010804d25620c5c3fa85870a06001c38b81271306264c37388290ade15c44cf811b0e7d20a673c85a28f47049c4c64587825e0c5c3fa80070c2a1e8c0108b37009a2ce438b86f1110640c4423831b1a3a41dc2c347a38cc2008459b83170fea013459c80070c2a1b9c38b86f110f2220c8188f67108e0c6c9408ffb2306161a003c12f062e1fd4169804d0e2e049c3d189951eca331c441831b1052001a3d1c6cf0a061bb438b83170fea21ec44088851fe621743fc834912220c6c2c386df0e7a198440c8b3d118e1e8c41cc5c3232920a6423928b0dbe3fec2b782988feb04bc0938b070fbf140c4c547bf836a0a623d1d22b13ed1cbe04c827c8dcb3d4c19f46e389fa04e2364c6bd1d311a469158ab6809b1424026448b81a603642454615825e2af22c3c12f1685124602e85e911e1122e373905b25c50dbe0738fb0863f049c09789b28587049c4a141638c063112026c36f009a141c27e850500421244093848b17ee4acc18f83210b0e2d044808b370d961bac0b186ef10f621e4441869f05861eb441a8f670f4206840af80e90a52421c70f84630a65161e190831f17ee049c7688691123a2c945a68fdf105220c47b387a30fca05840af812500ee14a4843872f08c6153a245c127091603241a48b4d0fe620ac7ef449191aa26442ae8ed113390dbe02684fd0a0e1c5c248855d025e3b445b586df0b0e1cfc18d812f0aba3b44010836f1699164e0b0807b14710dbe097836f1fbd1246248831b186a2d0a248c9910917049c5a080c986921fcc3fa8ff32226335a026c31709fa01348648b06809b141c58940259da22c1a010c317004a0b74010804d019213f41bc848b0922157458344919b5a2c4a245cb7716d6268c2ae893a81931424010404d8042142427e88d5009a0084282916918ea0c5c1bc80250e4613f42c084bb22c215745a18fe70fbe058c4428abd057a1fe43738cff06923afc18d8614809b0b74391802109fa1424282916918ea160418b837909762dac02686e719fe3afc18a80c8861f049c4dd40c998ea122c372404d82720cec18791b51d3626ec74d8c751d9a057463692f71c0d008618b82dd004a0084373804d0192164c2488593062e0084373804d16162b045fb85031329164e01086e7062e0de401282dd0d9201340648ac9057e485c43a40c986f22dac0648b7d15ee2fdc3df40c9a36a2c4c37c8df0809b008437386e305ba0c5c012804d06f2248437c83790ab221843f991cb0b25013601086e7062e0b74012837912421be476f89451671008616e8317004201341bc892080e3049c4de404d80420b7418b8379004a01342818b590ab224ec4cf404d86f22daa010c02100e21c8c25d804d0a8501c603886cb004a1be4112407180e20c5c585407180e2156439184bb0042150c2b780c925963f8a064c723097600842a1856f05ba0c5c0128f7307ea01c45aa902116a646dc365871d0e1e140c2e68995024e)) (q (ReplayFast.packedGroup 6 0x1b7c2a3440b8aca102a2e0c0fd0f5512de3a48c9e872312dc1c8406b81d201aa21bc291086d094e1e58252838f1bec0e3437f86fe17042eb476d8cb204fa350cef10eda45ea118c231081e037c6798b9e898f16fc49584c70d4105460428fc102a213ea6f7c55d0aa62b82529c55914a537869398ae48b33256c2cc8bf69ba7157c5e64dc98e261c5c13f45f98cc617e25d8c5531761371e2ae908495e715645794dbd857e35c26dbcfed15c936be14690c295f71b3c3668afa997f0c5c32c8cbf0cd136663a3928b17c608aa6cac6fb1401303e2ae8c0e9b1f15642af8ada977b15742af8bbc9b0f15742ac8ae29b07157c2ac8a1c8be311a42f84c098c9a30225f2d005152219345f24d7d8aba157c56b4ccd8aba33326bac5590aba2f7a6b8c55d025e3f3a6b6cbf71e852e2607a828294e72e24539864b14f12e263268653171135a632f87309abf211c8e14d4f81ee0a0a458c6c71161351e07b908e9a87140c1884d3d8abe154c56c4d378d8a196c2924d358272000261acc35039e2fda688ccbf04fd337615f894499af1bec5354cd59b7609fa669c3350cf2468a667c65d1f0133362af8a189993022c04241c383861672660d18f1fdd32fe84782829973036466c4ca7894612540714ca3819e037c0eb4c9f8dc20cdc2c6873e979f193c3248bce98f73fec9188348989b193c9164c498ac21c92607c55f17692eb68648a90974b482c0fa4ba1896613ea5cfc8b708ea08c625a856304612e6e63a92bc877b0c5c1de4497892e129c07144c3866a038a260c4c10986103c6368544911709fc4458282970f055409a4b819dca11f450642718ca609c25b7c4c520463b42591c6f90df6302258bc6fb16b50cb619680e2960b03643604ad58aba157c5c04acd87aa2c924d5c02f18d90f561ea89ab159a2c7c56a823318992b5663d8f4b16452b3655c89ab1fce21ec7f9922b163126ae55c86cf069a2ab45d28acd15aa2e7c2ac89ab122d2b561a686cf0a2648a44d74acd869a39845c949ab8c922eb2496c64f24950f5655c834d07aa24b47958b04925b331c5b748878c9248821eac88716090086010918486f30a0c0f9888a869b0d342808b25125a0f545788379125a0f5437f834d0e8e0c5c4f68b1687ab0f54496436d857e0db2496c92d13562b3453b49ab8dfe0d343a38379125a191c18b8731170e192c5d0492d925a0de45568c49173615644d58b9d1b162b525cec747181d26ae5cd8559127626aa5cac0f5211d0de65928c490e8e0d3437f8b9d0ab2154c63c8b950cae0de43984b9d98920d3458f8b050e8e1bfc64f86590dbe001c5ce8731162d327e36f8af1173b1d1c5568861113621ec18d8ff710321cfc5ce856f1f39326636f8cb8991b2de413e463f9096217c31f48b1896622c25c1c5530abe2e0a645c55915a504862ac8b1c80e70484039803298f7154c58d4c798abe15645c24b158b222c52632c0cd1f11316e2cc80e298af315c459c8b3083a106473548b39e9a10947374325864a22cc20c84251b91315e7388f5b083e3d3a1c7c6df0b320e3a627c4ad0f3d313655c90bb14bd312e0df84fa989313f41a64c41903218ba1dac75707691f7e3309194802f005c3ef48f1802e23c246dc01711b51f0e00b87c28c1f005c307448b802e122a458c01711610ed600b83b49873005c924400b802e002a60fc01725c9305600b8cdc981f005c9424bfd802e49d25fbc01724292fc600b90d697c7005c6644ba3802e4792249c0170925036600b80d89037005c40d4b7d802e357a5bcc017193d2dde00b8c1481c7005c0714033802e00ca5b8c8610ec621ec7ea929496d315944764b498b0a496476d8544965b15942c88b2c968b3f5c2a44b2d9a2a2c5258bc64f0c922e2258ac6df0f9d2b2632f8fb8957f1644772434d963e2b241a68abf162e188c59085bd0dfe15948ce8b190a0e2c742aa8b150ca2001c52f4b15955a209c42885d9161b082c4f94abf9632156c3278aad080a27ca257cff324550d3658c801715922c3455f8747155a2c7c58d89f30c4612bc5908b1515720c241978a0d23260d3433c868502d221c464f4b15841616f415f90bf1d712c468248dfe961b2c345eb8b1f13e62c3e1058fb716452c3600b8ac90dae1b0c55f8657093e15a43c2858b0632101c6fc8f2f161a0cdc64f8168880f005c72e849f0cae1d1c2c6868b080e3322586c6d70e8e1efe3df8f2e95932b2458c4b0984ba49dc150873c95e319443248a78959b19345d04ac9a1922c9255fcabf162d2b061fc8920957f2c7c58d8b19070e193c88048a7825e229c0004abd874240cc26e44a1972212845d14ab38b0a34f2558c6df199a47ac75f4aad8df62c8a509cfe90b4d283e32b8f8e864b0c946e34a0586ba0e22447c35d111d1db634686970ed927fe1008f5693db195c39849c78d9e48a200bc9c7002d10561218c1c864f105419349c78a0a143484f49c39d12374c1228e809377158c68848f78c96245a00bc01711ed26de37e8fc8936b197c14349a3817201fa4d0cf090bee3c3a4b4c751094a1a2a4aac6cd0d9e27b24a8c2a10f75253e901862e9287171c80383950bd524ce19b92e0876b0ed490a822a925f107429649219e0e242e695863c91f318e479c48f18136389246ac2611cb5113602788d5011203346d981ed21bd0036966800d0899) (q (ReplayFast.packedGroup 6 0x1afc1bd44c9904e34847b58851099124fe49f864f0ca229fa548cbe917962f9a49fca910ca62ed246cc55d0aa62f7246bc93f11b2235a5e5c381070a2f2a5f4c383070a2eea5a2c4e516892efe3808c488817154c2ac8bbe87fb102c2b283fd00652f7e32a85ea9253027c04c8c5712512f165ef838117892ece1c183851765244638687010e16021493d8910976f128c07a844a91f323e44544bb18bd218ba4d3c9a7135e15c44d446038c063af2565cbb115960f241e68f6297633d8470a83cb1ebd2d268738eaf07923aca5a1c3cd07963d0259ecdd71bb92bce75b8efb1d592bae6e782431ba12b7601783a895b710448c68c5095b3438c3dc4ad18caa17242f54acb9c2e0f1c70c48e5959637d2465cde311ca232c6f24acfa61e02ec0738e7095973c6c1e58f1e9567073c5f1489d8b722272218c431240d26de78483cb1e1924e61988c1e91f323e41238af291f33cb447c8f3c926b03b4123807d8572454403e491188a61042485c0cd01ba074a475c90b028523a601c80370001239e70083c71c0523961e683c91dc11f1e3f587c5078e1f622edc5db0f8e441c70748798cb61cc242bc0fb01190dee35e837a8fbf197c26547c7a1ca0f1c704479f81c24332180cf4506011b4e60a8cb88d37215c376463da56e2ec2291c55f0aa62caa194c4b70dc215842c28ab3090211dc2078b49005e063a102c84d203e3c1c8c3863c825b1b848d34015802a04b410290c90a062ba2096c12d0a120812158c62b009504ce2a98aea825b0ca409682b1002a361c00a8205073604c4100855922b6154c09189bb15d504c649c82af19ee04c40998c14865304b400a87050f3d04b63e38015025a4324571412d8f8e1bec0968ef1002a19340ced0c9149d04b600a82b10f8e1f7c86486d30de222143fc8883108e21ec3d6825f082e23a4475862b06923fec56885a706960a3c0d7856f08b6121c3c49121226e1dfc34d812d0a4606740c38da306522b823efc7c7002a1bec378887b10c219246db42b1802a363c00a82b10df63bc432590c915ad0ac600a86fb0562313c77842b184be005437d8ef10de2192c43d8883110a2b2c56d88e711ca1eb442387f91ff60d241a585a70ade116c4f281af051e0ac43c4800f226e1df434d812d0a4606740c388b715b20ca668e83288d371bc443d87ad22b615e40d046918df63bc22ffc6490c962b72257c12f15290d969158a2c84a31bb443d9113109a094200ac0150d9e1bb443d8ff31fc21f1c46342e18d361342142c123136d005610283650d9e1bb443d8015095e140c36786ed110a1fe4142891116850a1628186cf0dda220442e861f198e0c6c1158b3d05c227da101c09d01320a1200ac2050406142436786ed10f63fcc37d8503002a245c9158be484070814284820504060d9436786ed10f63fcc28180152456001c1b086570d9e1bb444287f90df6362c3248f5706920804488831b17d24a8c6cc4015802a35d21b2c2050d9e140c376887b1fe61a445834203840a142410143618cb23952170c5c30fbd080e36783610df608140ad87c72122245c3258f6510f2220442e887b1fe61b3c7ab8fe1008a187c86482bf0fce1bec49a8a19176e2b3c09282030b8642fc2ff836505c11f1e281820486c31b3c1b086fb212226f448b43618df60d848a48d8b0c92192c5974297996618f465682970f8d3606359927712a21cf264fc64b14c11c86391872124352fd67de88a2973f154c5fa4b6f953245ac5184af39c1a384c31c8dfc959f2edc1138a18956f012c14349bda19244ea4dbc37d1375262637d8b9e8ec312d48ea88b68bf30df489744c78c9a192c4bc4205840a17e44c489ef098e2b3a2fcc205138e266a189ca21136e28da161c20b2139081616189830bf20b0c1028313098f1bc444287f911061e8443d8ff306960586093816105a10c4e378887b0df6272c326876109fa0c4a102c2c3040a131c2fc86f1110a1fe444187a105862adc38290f713ce0d2c09389bc956f0b0c37d8ef10a96361c6f787510e02001c27b44c7898e1c143248b6f15c9131e378887b0df637842638313a4e6279a102c6e90626075432c8204937b456c0b0c24902c11e7e37d8ef115e6131c3b0c2e313d517e61618ab6898f16fc324820b1ee10b0e26382c303aa1b3c375887b1fe63f842fc916b09fa25ea2fccff3213a08047f081230b5248ac95b8971055e25ba161c1d50dd20c4c16186cf0dd6220442e887b1fe63f8430f876109fa0b542e191950bf219842d4889713791d867f984fd0b5248ac4b842c38d9e1bac43d8ff30caa0b0c102c00704090b0e1618fe08ba7495c34544b1848e36ba102c567027e12c410245278cb203343dd827e898f1b3c375887b1fe6005443790231fc112c61f480b286c31b3c375887b109a3c1c3248ff30df6174a171c5591de1005636786eb10f621340a18f07203e192443c87e71fe61bec48b90a1020a0052102c13f0d6e02cc26e85111ea104163248f6510f21bec36782bf098e245a00ac049196616fc37d86cf057e3f84102879f05c60d8408280150ec21f2c25885270c7a32b414b910898b7166c62d4c4f8c9a192c5264b9f8c9a4aba2e9cd8b0a96174a507d1e114d5174e7ab837d0ba6313a2a3c5471b01222632b8fd8880f161420347ab8ea22222247c0f1091d175e24f8a0e8a8f) (ReplayFast.packedGroup 6 0xb544344427884e068217acb3f0c962ca20a2c6b50bd5046e17a84fa806b36dc13f40138d423be408d86e905aa0c5424d80070cba1cb404c88c30166004c01a88c711ed004e0038cd5002620f413f411b8d42001c24d86e70cba3be408d8747161209fa08dc5092122051416a86a10a124244309849b0236001c32e8cd522fe1af4293872d192a00d247bc6c5006a015c46d48c78a4e3252309c6130c963fb45ba46a1918e195436282d511ee228c31ec6f10c7a1a8247bc319177d228e38288a2918f23dc84888c6804715b418c8022918f3bc437d88c722c11a863508ef1025e45ea47bd09111473fb48c04145828a245c7f691ae8e4318ac28f465381c23ffa16ac62b05a9189e1d083950da50e961d28ad085ab187c16a4231846226ea16ac2d50936194c32e831704fe0a1c3138a0d1dca2e0415186c9836e2de2313c4fd0d92197418b827f09a6189c568883c8d930c1c32e87531249194e16a849b0ca61c84364832f1dca13f448584e919fa0bec162823a8d931d4c39086c90caa2492390c50305a9194e24d830705aa19543a986530d9224d437f8cd3065e1b8477288f70e461c8477f849b0d8a12cc93784e9060a1af45ef8abd072a03644518dd091ef3b94370832f19a61bfc36283070ea612cc93788f709d248745ef47218e461c3c3628231096a0d0439085e1237524d624d83070caa1d4c364892592163ed444a8bca91ef484c26b89571a4d1b2627e82d48ca7195481b91ee8b1f478c04245899216097216ac6e909360b542c4851f1df2195436281c51ff21afc35e92c90bd6163c2b68ff90d72072c91c91b90476471c07084ab1155163e3a98abf03962d1468186892392163c7b9868b1e8605fa2c4c6e905aa126c183851e85ab195416a87550d8a17ac35a85c90b120c5c13f8f8124ee16cc34545898d8a126c16a85eb0d7a1abc35a86bb0b1210340aa82d50bd61ad435786c50d76126c35e8589081a054c47b45898ca60b5424d85eb060e04e447b86af0d92404c2c4811e91ef0b5424d87551bf604e42f585c70b922f04579808d00be00cc49b88d71b5a2492329c58109350b5632a849b1bf62bcc64a8759093637ec32a858118020e941be88f70ca62ef4284921305aa1b34375887b105628ec6ff91c70b6a22aa47bc49b0eaa160473d83072426255c2d887cf86ae349a16ac2d51da22fb2329c6cb1fce21ec4158a9e8b031b9c2b085810f9d189e18b8617050d126e24d861f0ca645e43138d7d15ae2ba437d88f68c4f0054313866904961d6446183170c3e126c32991790dd621ec80f8ff31df208f432a86c51fc216a449d89350df6192c17189791456289c2e18bbf0c860fe45124979847a1ba46ff896f83060c4249aca19126a26c249dca2d206a24d60c18dfe8c4f187c24d865322f224d42af86eb2302444c31349359432307c53f4653893639846be8fec8c4f1d8c37d8b3e893718ac313801509361ba43ac86690096497c6a18dfe8c4f187c4aa86ed10f6189c24d8015046613f46c1893b0ca6468450d46539276194c27e89351c0924ee30f89550dda21ec7f9893b0b52140c4b7493b8ca6192c50a89358c3e25543768d5f1105194e27e89eb143a1b3c376887b256e28fa313c9e5256e27ba263c6ed10f63fcc8b591711b1e1a6448b449b802a19543a9849b098e189c32982e31f861bf49418a808ca7131c31385570936131c66b8ef08c4f13f453344c78936131c27e86f11fea189a24dc4c70de221ec7f986530c3e24d45428a4d0d9a126c2818978926b131c378887b1fe6194c3258a570de2131c43d8ff30ca6192c4e3850312fd194e329916b1575189e103916b1b1e32ea263c4fd0c3e25546c186ed10f63fcc26389170d32443c1658503008a13f46c18015068a1ba41888bc91a8230ac07686271a5a497c685828d127624d2263c503098e271c62789ee95670724559423181fe08c24bcc12712f10dbe956836e9c0f1c8c1434e05955a31e47784e03837a038a60fc2071ead2efe3a88bbe978302d48de8bc6953f307c5e0918107fe2a043258a9e9c031d545df4dfd8c9e19445264df78c9e19444e84de5965e194c5344c9f8d961be47f3891710f62764898864f13a1283e50791e1193d378e2b0854293b327643298a1e82fb06b40be48938abe224a263c4c712e9378641990f1089537762b28dc6805300a401585ce89870cdc2614dd79a8e49fa6e8c8d71de1373e51180a313bd28f66fb8a3c9b8f1bfc7ee463f8c7e050a4c3c227130d36e683192469b6f1bfc6dc8b088cfb1d2c198867c9b5f072c62d4da38cb203341508d110506110c345420984123d626ccc1231a0d2f862a9855d14492f1e4a4868a831f037c0c74bc1a302194c32683ff17812e7e2ac8b9e96872f841c38bc691cf38145a188e68927124c7cc4d8789763cd26bac5591545021e063808689432a44250429989d20a62690c6fb16cd331e1e7901b0e7932e60da873e98a3479c80081bd0e81224679b8053112202bc22480cf1e15312660f86cd2585307e48b86eb0c7b371c2ae863d10f50bde01d82f697d714cc73f4a8b95e602ba192ca8b06492fa62ae855315192f9e2b184ff16292f364c7864f132d2bce8de87aa864b2f343298aaa85b72bcc192815d05b50bc6178815d1b7d2f2e33f868a976b2fbc5f5866317e5209e8df8b6a86f7)))) (q (q (ReplayFast.packedGroup 6 0x1f26163920c87232d2459e40ff81fe0e423b0c6fb13351a5e5bc82828993132434a86971eee17722afc657194e038c30d82dc8817157c2054337866e329a397c1cb197d1b261fa837d124112b600c802b07524842213c0dd01be19fa204c09d0e5d0d96125863a864b165420442e380623a1a127d29114c507f610c81fc841319441044105820a0052102c7cb049d0416213832506ca1bec32481050d8e15ac10286c90cbe3ee425686cf05c512b610283250d92197c082856b0d8e3ee421383650b7e192437d892b06fa1bb443d8ff3064a15ac256915d057e0b8e1718af88d9308141b286490df64a4436486cf14a63bc2364c365040a4a4432486fb044a299a348c37d0c75081627e8104833b1984102410586ca192437d819d0d221b3c11290b5020a289a348c19d06ca192437d90c905c62b8a288c3170cbe1274496419d864a067428883650d2242d42138a3106ca0414348c6490df61a4494789e68d2315745b8419d86ca192437d86912522067436782bf044a25145474691811e1a443ab8c348d230d9421386490df64a4454c8cdd14b50d9621383250d22197c1b2856b0d8e3ee458182bf22c6485c28189c886cb1bc443d8ff3158a0b0c1b245118cbe15a47d58ab30a211a469488a5722da3d5a268d0c91529109e7f3887b109a1a440a182010c92134418b83250cbe407c44085d10ea619a43ac86c9110e092c0558661195a44e41fa8495093a110c1ea8d4b084e27b440d8084884f3f9c43d86f9084e0c5c365870104f61aa42a0856f236e339459c46c9862e197c24f892c8d233f9c43d8ff3158a0b0c500468da01e134a268c4d11fce21ec37c915f14d6299c2a9c649255d134619285530cc213422a9c325093e15a432b8fe710f63fcc1029291039a4562268c49f0cae22aa099c5590265125e2a985591535109e5eb88608653134c3128903036a242c7da84970cfe44e2192c325006a080485e86491eae2b7a192c03504024aa201ac035064a126c5974325806a126c192832909fa45248b08127084e1bec28189c4884f0c9419484fd093600d48a48ef0865300d424d8426864b00d424d8c0f064a1a443e44325806a126c1924297800e0c62142c3f5052d09461c384d0806b1b244448329006a224c3b08251050a458201ac3290d8e1b24346849b0c8e192449d8a8717a61d1c37084b3000e00d249dc3290d921d047f3887b0f5a126c3828647000e0a1c05085030342049c5e6488989fa0ca23b0c5231de21bf459543298d920ca484888888c7b1bec3248ef086531a343b0893b0e0a2ef4194863c92771b24444c889251e45840978a18911319247f68bb88ec31b243b08705127d1d867f3887b10563fcc6d686491772175609782d10baa33b23a0c65114c11b262af864f251e09441c389f704a20df48b0812313764a3c77886fd13f11a866008ef08d1f17b4317468d83fa0052128c2510d1e1a347cd4693825e45822f8c81b1919030e3aa8741018616bc4554511920619643aa91390f5612645fb85af0e8107ee0fd8d80898f158c3b044758ea622220ddd0fb037501ce1c88072804311d40104257a1fa095a1b6c29d0be109b6382826c86271b7c78041fd898e0c4c3ac81fd1dca2e0466986c883fb0c4c26386690eb21ba424d851106da360c0fe824b0d26198433881c71b2a25547828a2086db0c4c2638669049607f410586a10cc219c431f928f0c9e2f3c1b68ade8d431a8418941fd8dd20c4c26386690936144435086790ce249dc3dd8afb03fa126c58b9149122e0c9449bc6c722e91a863ac8693920644e407b83b48a23240c55989030cb244e43d58499094a2fdc62044c78626126c26386930d4215fc54385111b063654948910b13b51a4e26389370d264a3a49bd29113991f4e15f89e28d2724dc72f8dfc898f0c4c24d86a1098e3b942b7857f147a45245438b17122e1c1c34986cd0fca45c455244c789361a844fe849b098e1b3c56144c789362a1c2638a688d430c4c8d6849b0dd21414317431386261a8459a864f0fa51a86189849b16bd0c4e18986a1127636b49478d8292771a84324864f16611a86189849b229236b42138b2e864b26f43e44313864a142449d831312ae1a844fa49578d96263c594812b1e7e082c4fa431392760c947f3911310f6193c4ab82330d424adc18949578c9e24fe9478ccd1b5924ee1928509093624ec35089fc9277303c4cb90f7167524b689c8661110d1a8618b86590cd21d6409f911f11862b643e044278c962d6a192c49b084e1a841929291251e2782350c4270936457c49689d10a232a1c94744278936109c5558a45040e0c946e98cba884f126c21385111fce21ec37c893f1bca13f449d45119fce220c42385110c4a25e4541451195061a8492544278936109c4ab8fe710f61be44bd8de50a2224ea4bdc49b0445255e24d893f92ae3f9c43d8ff30d961be46078917127e081c7114427975a25ec54185111542155c7f38883108e21ec3d686f91276140c4be8127084e169a4bdcbad15063f9c441884712f329dc27e91c315412436486911c92af287c514855b193d24ee8a48860926f0b0c6fe493597662f12494d023041a25ea492c2a9068523de6fb89d8918f4aec82545458136027c2a246a1a19224fa309c5db1251046e33784bb0235126e30f801285ab055420640138026) (q (ReplayFast.packedGroup 6 0x3607e8f1f001a117422c844d1e45043612b8f10801b01cc07e8f1f001a13942748f1b1d82043407c8df51b3e3ebc1b6410d82b60fa40ad80731bea0574745811502190db614088111dcd003678b8f13051e03d473180f91bea00dc031809100e601ac07284e509d23c6c76081ab001a1ca405d815d224a37fc745923d03e2045461c8f1c80e703e407a8e6301fa3c7c1dc8f1b06da01ac06780cb018e342468685ad0bea0f541fd8f1907ce01cc2f48f1d069a167429083f687f703f478f80e507f6208c853817a87ab3c4c7798163222e15e2039c36b07ce16b402e85e9223211c41a683d5074e1fec27484e700e517d620b836d01ea398c07e8f1f083a3c7421286891e3114f62f48dfe877313941b6c0cf1a12343417b8f1b06d30f7427584e107710bde06580cd019e3c845bc8e6306da3c7417b80cb019a033c5bc8e631e260da406580cd019e03f478f8b791cc603e46fa845b00d60394968852c86db03f478f8f13019603340678b791cc603e46fa806b06da370c497436d819a0da612f8269023b098c08e8ef285ef03f478f80cf082e10948b98f1883df07bc93b4205882e10943fa836b1e31058e6fa8dff05ee3bca08eccb71e2101ae29e80fd019e01ac30480f9040901ae29e80cf1a1234342fa86211e3231141b481630bda180c30684ed09c23b0407c8f1300d603d4731406b81fa3c7c79182911e4206b4032845d01ca033c6848d0d012241641b6883f1e2e19ac4a88f11115201ac6d3811d1bfd188607e8f1f079a03e46fa45f589ca14f607e80f911c9113608b8f1a867b17d478842bb8d0a3c8a158c4e91d8108166fa8f1f11ca0f346228f1883cb449c4b340c5a09a0d6204eccd301c501be09781271349010e093897080131c3438084170cba097c062911f0012084c2f48273107a49dc29e845322660fd47e0847f100e203485187c524ce1f043c687ef08ce010c3fe806e8013031487d8c710e1e1ae435a86ad0d6e19743e6839707262adc9338287223e1ee4033809d0e02105c00480ab088202143f487eb0f82115c078828d21561fbc4528b770fb21fb41b1826503524312062c70f0c6a1c3c32e82830bd21c0437f841704be031481488071ef202143e292670f7a1fa43f686850c420d7c132833d0f72205c31c8204818b02ac32e870d0bd2484412f8449089a0aec15887011f82428c1fa92670f7a1f043f5880d20d21ee43f7845903ca11dc0058787034e0312226c65d21550aee15d844d0fdd1ece3d9900d034121f690087248fe30b3c83987e30bba0b8641782e083831d4c88f8cd303f62e047728b09198e0c140e081ef16f21d623e6c6c50bd61c2c36046f3a046041418745f78c520d322aac62b0c3e291c539887c89ab14fc92743d589aa0ea2178c2f1000300045f542399e1e3cf41348e72821f455452182071551022e6048aaa8007007c01580310dfe24441ea82390f72022c04287e90676227c3cf883d0f7a1bcc0f282e3200e002c12f87bd0fde1fc42f487cd0f8a043c0018cbe81171ee403387010dfe007c017803107ea3f045d1880d0f8e48d43c6868501221f0404587ef21a21e1c2fb836d1ef21fb211cc7010dfe1c24385911f047a356c11c87bd0bda1e1c04287c1206e0374153809507ea474c86887ef0d16203424f80690b3a0db43f643d587aa007c48880310aaa2b34311823d0f722ae44f982271641244637f804b0112033c07d885b122115563148b2487ab0f5437f8ab9164e15546ef8201025e1e8c24d81311631161e30f91bc8aab3f9c43d8dc115710b362aa812b0b0e3fcc41582cc947b20ac7f992730bab15742ea44cd947a134a166c2cd0d3e1332043c019010d294e3258aa6949b18a43158a4d09362c92138c27116d929362f482010c5628a4314861f07ea2c845928ff710f63fcc1688123025e1e8c58c89bb0a263fcc41a82cb0d3e2c7458d8c55164d291e3768fe70d9a2ea251ec31103960c3251dc215042600ca038c6f900e231fa474c8e900fd046636081f10231047636081f3023a30e2518cf0d1c1e3c7c7aa8f5d048a291a514cf310b224632513c31712f528865d38baf0cc62eaa50fc61f0c5634ba50ec069012e117c8564a07a2360fea4e7c9cf140e081c53842998dae1d1427482991e5d1a0e3418fd2943719cc30e4a198132027c2274a1597f62bbc1138a38833b127c3a885690cae067434549db8d8a276a14cc1bf053121de22b841910ed03ce07d80f308950fee1e383fa93cf06d40db8f2e93cb16b46368de293c319644f049e380362b724f0c833050d27760668c2c93b7196c7b649d98b6e495c64749c99cda37141e48e6a938b37a477783cb1dd526f67368dc5079639c24d8c2c71fa1004e1578012855b3c6c2328f2084e329ec156827093032de4143497f8cba36ec11d80cd1a2124ee49d85ea8cdb197410a80ad0cd90b5637380d905aa00ca245c1550f92122c11d497d8cba172410985ea92f72e2468847c98dce1f224bcc6e10dfe248636285e11241255e1638e9692ab329c22749458262126a49fc4b50e021b1c8a3916e9277017c60a492d994e46aa495c393073e0362490c3a109aa0e545824893893e05a2444c12f17dd221e2ac8a408db71be45374533841614ca264c385099114ce10689dc85f71b6c3618ba505f50006000853304d23a423e5c1271301) (ReplayFast.packedGroup 6 0x304239837109ca13b44788f211d820a2408081ad1aa611a42d28f22818337d40058f19000a3a2c02d8f1b117e23a43b890470f22306c06082ad115e0ac201fc18121e1002e01f800b1cc5044e110807e80d713947908051800a3a2c02d84ed02b900fe006914c80170f9c0028e8b00b6002c02884e509da3c8476081ad115e3ebc3bb87650021002e0058f1f08d610bc23c400b801600464018df480170014745803706d63c6c03580eb00b60014745803f00fe1dec41284590ee2411c1d9801102263b040dc84e91e42138c0348091013e00340b591eb02c611dc071800b0512003c78b41639e36116402d80051d1600fc075807f0ee201a40488f2302c63c5c14e800e82c7016c0028e8b007e03ac03f877b104a433c6848d0d05f23c4c2f0848f1b220d342ba89ae8227016c6cf8faf08b20a044568ee71e4215f426a406b88fe200c472405189ca3c840b183c508e634bc00680511efe14840358f1f0956187c27e83a280d70014745805b001a116c2768ec102fa121c0c9806a80a30f14239800d085e10e478f8e6301d6116c0c98ec100a2044a0c9c091000a3a2c02d800d020206b46a9828911e1058e27283c5000a3a2c77381630872066473141639a5e3dfc45b861f074505769208ec0823b0f7c0c0808c822b459c0f58876800b001428486e2822713b447241119e4604361488f12819b11f40714005819a14340028138819b03340028ec2819b00147c840bf8a7a18ba035cc951cc5001627f806b1e3e00142808503017d0016281806b1e3e136c78c8005098a016c00689a9243237d401e91670ee21dcc3c887ff140a0e241c68f1b002217441a684e5135e13b4790857521ba3b02002c00d078e0f3478d80051be902fe26d8f190246016c21084250846398c8418df5079a45844d6406b80b6003403584db017e13fc34384ab23923c841f7821b117e140c3ab89a6817f01ac006846b09fe12aa05cc26906dd01ae006850309b615ac32b81d303aa14640d881b509a622dc07f8ce91e6d016e0358e63019a37d407380630122016c78f815b001a16d40e98519034606d478b80b9078a0f641f18f1b055a3c641ae83b3214e42b41478f12817303346fa800d02b6016c78f85b503a606d40ea890b00d6398c8c7841709a63c4c05c852d0af2047205cc00d02b6016c78f85b503a606d478b80cd1bea3c4c14785191e42068c0358e6301ce018c048877d109211a415d406b80b63c7c0ad800d1bce14ac6fa806300b63c7c39a8f19034606c40db81b503663b9c7908f171d82024c0ae8e8b045e3c4c20b843301da0a3c78e835f08c24314132405b80b6056c006806b0b62074a035c05b02b606d40c9817f03a9016e0868f1b08b2016c23f815b001a342468681130b3e064c0e881150222239405c806b02b60034089819303a2044405c80bf0eaa0d146868d0900b604540868f1b04be09e47898dff0566058a0c9c05b02b620cc0d98ec102b637d40ae86e31d150446089859f021a3c6c22c805b08fe056c0068d091a1a072408a8df511ca03bc088806b856e414c20b805709123c64035882282233434684800d02b6016c08981c9022a37d40778755068a043478d845900d209e42658ef304ee044208ac8c30fbe40f2089c05b02b620cc006815b03a606cc76081b503aa016c6fa815d1d16134c67441119e2637fc4008f10821b016c0ad883300b611fc0ad800d1a1234346fa8111021a3a2c1178ce90cbe14640898371087611cc26581b11b4d044e6748053045e100c2bb410d821a37d2088c1111d1604360ae80e589da3b0202dc10d00b63b040728f191bea0574745811189b64b5a086c0e51e32056c00683ea80b7398c0d9815b00b6241474591eb006d016e731805b1d161f24636803680b7039478c805b1f7d03960ad800d01ca0f141e6808d1be903960668df51e26398c07284250f02208c29685790f4e097c1318ef3067a3c8a072cf131bea1094048815b214e433c3af8dff01ca3a2c02c81351d16018c017811102263b0477381a5086e3c8c2d2817b1e3503960ae8ec102f613b478d40cd82b6003484940a5801a0fac78c84ed07e643cc78d90831de63c4c73182690bcd01ce4198e6280d7429c60d400d819e032c0668b791cc63c4c0398e8b001a043401bc1991dcd00360068781019603340678b791cc603e46fa803704ae03f478f80e518d224bc0528f191e3a105c83d400d80e63a2c06580cd019e2de473180f91bea003403590cf0eca057476084ed05ee3c6a039c0cb019a033c5bc8e6301f237d401b8257001a3c8403986b30d7e01ac07e8f1f018e3424686811503263b9c0d4836d040a07c4307835b043a085c2e885e904be3c642128c690f060e2a102c0cb019a033c5bc8e63012203e46fa80371e2603f478f800d1e42116c03580e51bfe3bcc3af8acf04d21dcc148877f1e4624bc05282051e390db678980cb019a033c5bc8e6301f237d403580fd1e3e016402d8dff1de63c643af8269222e31a212bc00d00e61afc07e8f1f04ae3b9c2a1871f0e46159407a8e6303323a2c07c8f1306da016402d8dff1de60a1c78c8269084a27421b6c07304ae3b9c07a8e6303323a2c08a800d116e04f212bc07301964b22086c0730d661afc0668d0904be098c086400d801a3c6407e8f1f09ca3c6c06780cb019a2de4731842507f5))) (q (ReplayFast.packedGroup 6 0x59a0c4c1830bb5059e315816715aa1552008c6290021044e62983d102250046284801082270dd42f5410d8b8e17aa051c5b30b5e126424f84c11bc500de4de89c503324512008c6550d8a18ac05181c9039e04340468011093600dc72e849f0312134c089855f05ba17ac2eb80e10d763c2c829801b13c9062605992388227028c315810d0ea2004424d839b0272195424f868b006e39740e7808d03920d64269855f079e13bc07082a7112637fc405896d05e22732086c6550d8a1d441a88357177e04342d88d270d6a02142f59165087240dc649410d8d8a19545df8751093e12642d9887c802318ac05181cf011a187c5b186550ea2030c008868b093e16cc05980ef178e04344138f3d1e1e0924709410d9492292c4ef866304710046051862b039e023400882a7016b37fc50140118146072430f80c3026e2fc432a862b0b6219fc3a89037039e023405980ef022602d427e86e3061e04340088dce826f034c06a867e8187030c5598dfb0bdd030e37f86550d8a1d4434580c30b6648e2051c7510caa028c34590f10d8a0c5405982970b71028e30f86c50ea205f437f86790cee028c24d8037002a39744ed84b716f224b444985e11041028e30f817d0cf219540c484a901ea03e418a80a30bd62b442eb902b0476315c6ff8a228147195430f817d0dfe1d4436281890b621c9407a86770bc2028c41088928147187c0be862b14fa062425485b101f203d43a886550bc20c5437f86c50e4a18ac09b800709fa0c3c8a280a28313187c0be875110e207420bec65515e6109c0e8416782fa285a051cb8b14f6028c5c8865502ce229a0becaad04e22e2a0b3c01b005e327439541638dce47ca0aec6c51e91052e24f86570bd2187c8d58055151504764f88dbd145d04568608a45040e2aaa089c65723fa0b72088c2010c7d04361878d3481df1b1466740eba0621bc418d8875110503966698933194d029666987470cae1a2c19b907680ff089c00240798d76179426e40738d9a1a6c2fe406b9c16384a02dc1271ba901464ff849a808f134c18881cb076900fe32c8317065e2e0477286e119a606dc0e08696806f15a401a4017847e1b7483740119d063a541248dd4801b001c8ff400b8b320c4a002c005078a005c6fa801100163c7402d83d907a63c7c78c80ef22ce1dec4129252800b005c6fa801100163c7404b80051d16016c0068f19006e3c84230803f079a3c7c2768ec1020206b403580ea807f00dc79080051d16005c6fa801100b601447d7877700f2426a01bc4e5002100360028e8b002e37d4008800b1e3a016c08b8f23001a3c7c27284ed1e423b0408081ad021a358a006c01101ca0034008929f1cc611b40058f1d022e3c8c23180171bea00dc79085af00e500de00b8df501ce00147458193006d005e08e801180223c6c0058f1d000a3a2c02d803f1e3e005c7ca8df511ca00e40778112802f00fc78f80110b3e005c0b380a4802f00fc78f800b1e3a3c6c22f8df511ca005a01fc5b5002206cc006816b03a5005e0058f1d000a3a2c02d803901de045403f8f190ef620942448417083a185c73140118022002c78e8f1b008e1e4c82e87750a42005c790852f1dce06c480940179e36002c78e836308be3b0400881110776011c3c9905d0802170c3ba85210f3207a42f6800d036e00fc00b8f1102ba011478b814b01923b9a0a5c3450cc2002c78e8d0b0a620c8c36a82d710b1011623e87391e8500fe78d800b1e3a0d8c22f8ec1002204441dd80470f26417420085c30eea48f41e2803f000a3a2c0808069012e00346858f230be618c40818ef3008a1d6c0f1814b03123b9a0aec1b7001a41e20a5c00b1e3a06dc82e87750a42404a023c00b1e3a3c6c7608011022248f41e2836308be00fc0028e8b020201a404b805b001a22bc0a588ad05024a740d182d31e423b9c78b81031de601140238401102a1d740f08f11103632a42ca9012808f003404d8b77001634240234111800a3a2c080800b1e3a0d8c22f805b001a3424402880920ba3ebc200814b115a0a0494e82d31e423b9c78b809b16ee011e45481911a6632a41aa87371b6d00fe7608f1b00163c740028e8b00b637d401c8047007e48f2023c047000a3a2c6fa80111d8204040058f1d1e360d8c22f809700b60f1447285b50d0a3c8c0398f21035a22b43c9879b20ba449420083bb0cca03ae6a9807981da3c4a039c0051d1604040058f1d012e016c0068d091a1a0304220843d087e01ac73180e71aa640ec0d58ee71e2e48e46f54047800a3a2c6fa8ec100163c7478d845f00b6011c78c4011800a3a2c760800b1e3a3c6c22f805b082e004478c841f1cc6230c6fa8047917e011c60d803f901244947d7877b134622ba008cec100e63c7c20b8f1b007e398c03c8010818316bc8e4407981ce0014745810100163c7422f809700b600341f185b523923c840d6806b1aa500fe01f8073882e002c78e841d0832398c30b8f1880d71a14088403f8e6a3c7a005c03f1cc6002c235843307da11e2005cf1f00163c6402d806b0ee2459c6fa818100e501ae0058f19208e1e440bd806b1e3501ce039803f80163c640028e8b018206040ae8f1b007e3c7c075842502f611641e38199214e3b9c411829500f10576060811d801a0472060c0a101220014745805b001a37d407381991dce) (q (ReplayFast.packedGroup 6 0x2b4201bc17f01fa0272012c17f013a187c32a87570e8e18ac37086ff0d8a00941e18031003e171c1b985eb042e001c01b81fb1a9d00de3a3861f0c561d5c1e18031003e195401285c70bd6085c00386ff09ee24cc669868b24ee2de493f400182fe027430f86551266334c3ab87470c56329c0008025078634bc018801f0b8e112c2f580ab042d0006669893300021d5c5bc4001800205fc6698933194e02743ab862b0dfe1b1406d839f0736178449591bb0cde04f480080f91f4200da000c17f19a624cc65386550eae1d1c31586ff0d8a1a2c06d839f073617a42f0800d237604f41e78a5f000204bc58c40db8caa334c37086ff0d8a0a6c229844b0e46412c06d81db8f760a0a0bfc1db018e195437f86c504ee0cbc5068ee50d0a28640bf830706a909de47a86e104ee1d1c075816084ef18a448f41db918a3e14315837b0c52187c13b895d1282076c498437b91ae001c47e427784ee242448b86cd12290dd638387e505a2280c1038a6c81b31bfc36291bb0dc2036401986c103da47cc18284f31dc906de63e8c810e4903360db80cc86db2434850435f87460ea402b89b480cf019c93240af815e02c4003863486ab0d5c7bd43478ab6082c32783870fe10cf68db8f58866f20cc5088286864b0a1c02786188647257c6bc4313862e4ae2180c6c30b6213d2117c40f068105ce32c8753018a05cc11780b30e6103fe07f889085ef1d242c68cb885eb2f8c34542f193862bac12482471cf902e612480b885c337fc2ed89f285bb11146e342bb94aa041452c42b18c961bec2a88cbd0c81042e028896d0c52265c316898d0a020aea039d0b7081d0146085899700a2267c4ce899b00e608960088160821701444cf899d1fce21ec37c8a3d1322042c4ce8051133e1b2c37c8225048713f40b04051933a01444cb82b1048502763ab89330139090e85e810b8c92266a028c99d1d92267412180510022260c15f86cf021643244c8410ba44e042a028c243130601444ce424385ba090c4bb42dd85ba264c4cd876103720584326853a85bb1bf400881610a9a090c4bb87630c9a266a121c011007e0752039c2dd0c96263c16e8649132e44347f9898912ee1b2c2cf896d05c20bc4683861f1316266409186ef0b86198c039824305a10bc6374859f0e410b86374831700121d4c43c872085bb1bec6d441e583ca0d1a16bc83d06090aee4c883850aba0ace097818d84160b440c682e10fc50ac6105896c855f0c5c0048878855b193c2ab84048253213410587dc808704a402142ab8ca20f82153c6fd10610a761c08d70852b080409182af0935042e1cd84ff021509462ad825085030fa46f042718aa209c2060c0fd018109e62b2832484ef2fd48db411b8dce046a08fc2a91b450326064811e84e3192c214426b8ab209a4135915684cb04a46e6425780222c7a004c709001108e610087b281af035c5d7420598062bda02dc6290c3e016c57b8b631482089c4b78204844317a4450875880b7016c28181d080b71d4c37483170622187c3158205043602cc27b805b15ea271c4e0405b80b6261c4b9405b8d9a18ac02d922913d5016e374822715a601ec28f84d900b5086e0fb89e0840b134c2db800483e3192c7fe41eb936e37ca0f4c71700a647fa0e0c6c521b105860b081c10c5a2d5a0e0c1c10c4a05820e0cb530d9a05840f4862b03822d420f4c6ed10f63fcc0f48e23167107a627f816083c71bd4751416183c605840e8d1b71fda2ce20b0c161163a07445ab89fb03d22d4c36686eb11061e840f582010936004c09881230d6226520f5c1d116ae07a45a986cd0dd621ec7f982d10a0620a20f4c61f02c1078e5ab81d18c5205860e88b570de221ec0b081e316a105860b08995025e140c59c41e383823a820b0c1d116ae078c58586f110f622143fc88830f423fcc1a5816113f5078e0e88b5716a204144fd820b03c6299c01f8b590d963dbc5aa41e3a2be0f6c5ac887b0afe1bac3668b5283a3188c58e8b5113f62d4c28085bd16720e14097818c83930e0c327820b0bbe0b0a0e0c20b13f506e62c28d150a1206e42c285610a0a2ac20dcc5050b0106c618a8300835333dc24d41a5807e08620ccc7051891064e41e8d1083231854168417d8d020bd20b3c61f0cce3be48e3414b87020aaa089c5e906f628ea077c113200e314a061cae7145645ac54940a397d22f8460f8dee802319543628751002217a405185690bae237c3928d370012052a051c5b1002218ac2d187510146073c847817d1a4e0d5c06187510caa028c31580110b46073c847817d01de401c81f8d2706ae17a430f816703260f0c63785b518ae06420c9c0a3002218ac2d181cf211e05f407781670ea21954803903f193a31b469383570bd21264294868b18ae22940c8c5db14e62e0c6d68b8c82fb1c0473d8cc882cf18a4051862b0caa00442d185e90ea2401c2da868b114a2c942ed87c70f9d028e362865502ce0644008862b0b46028c0be8cc9182105f624c91ee8147059c0c880a302f906466a38010814743d480889ab014505f6362801102ce18ac2d186551992001c2dc41678022187c32a87510d16059c109927702fa2bcc0038d1082fb059c3628655000e1e120b3c6550d8a059c18c878482cf1d4432a868b002218ac2d185e90c3e18a4100817d200e22940c48aad0a26) (ReplayFast.packedGroup 6 0x5de082805b02eb23bc36786ed02b905ce30f80939fee244a02dc8f300b621ec487901f19662462048c61f23f9016e43d88350f5a024c04b809100b61d4c32a801102c205d418b803f124614d4483928302ed016e41a87ad02e605d404980970122248c008805b0a6a241c1198177833e24020bac8d3002205844c4891882e73fcc0b988d311c245ac45e41738e961b1480f8093012e02540e081730d7616ec3578db71232190c322864b0cc23c0429b87431dd210ec47d41739fe61eb40ae80930122238484e819f040206a44804167828634ac659416590ca0eb20aec15d0a0e24720aec91d02c2025c04a89190ab233ec314890e82af1b1c28f415586560cb20a8c0351665053e2b28ac8827f0ccc32c89388277195c8814107800e1db2080c37904fd029e28186ff000e21bc3a58d690dbe12cc3638db7010f19644bd4079800e1cb203ad129050d019632c8a26804b13fc011c01900ca140c01180190dce001c25986c7004a07cc03a84fd22821c7c2c4888a80eb12cc363802500321b9c5b08022804b140c01180190dce12cc35a870d00ea009450d810125121372012c0230a0612cc386801903ee02cc012928905d649ec26e40258046140c259870d00ea009400c8079005e07dc01887010d6a1bfc38586e7000e187493b8c91050613f426e86010606021c5d040798966029c08084fd00f1040638086b50dce033c49e80b314360bac1778150814f1c3435a86e7096613f426e80792512286a03cc7010dfe1b9c8ec8f9703863aa45d081f7010d01d638687010a06008c25983bf07823f048ec807509ba07dc0598175199101d625980230e1a450400c83a723b21c047e083af00ea1bfc28182d309fa070c18584ed03ee1e94406878f01661fb4080809705d606b42308cc90f7209cc22081770f8241a484340238a0613fc01180190a02001c25980790e161c3426e8287014e420c8e240a78e160a1c841860101660d4404240798cb2001c13f8007040601e40128cd90c0a12cc36385cd019222c4003802509fa1b9c14380a7107a0c1491d82fc81931b9c0aa82d680f30064032c5010c5d008e32c802300ca01e437384b3004a1b1c66c80191fe218142e7407980f21b9c01283050046336491180070d8e13641a9872480cb00940118cd900f2001c36385cb09b21c9403292230dce009400380c880cb001c011802519b2172c66a402380f2001c01184db09fa0b4c3d487c50f4a0124032813b06b64384638878b111a041c3c9875b03be07843dc911f0f7904ee38086ff0e1212cc09d813f1f4602140e18045032d04fe05987010dce12cc27d8fc121da021209dc7a501661c0437382d30bda04ec27d8fc1010a0bac80c87b90f16077c3e0828d205d04ee38086b50dce13947d1808505d6249c30e408781661e5c0424079800e2e1c02982868033009409d8cd90a0601e432e8007040600640aa85c70da613f40ab8087050d032666a83530609006601284b30276057466c850300f2001c32e80190b921404373831519aa0b5c3344079804a04ec66c85e50c5600642e384b302ba140418a8079137603244818a3a81931b9c064895680f3006428083150276001c26c875309ed006627f8025027633642e484b302ba001c7fc80790ace00640b981d48033001c012813b19b21724259815d1ff2171c36386e7081a055403c85670ad6006416a821b1476189c0ab865d1276021e05381d28033197400c80c701aa021c10186330956179430940798d8e1b9c01284b302760574206815519b21974003813f09ba01e41018626827f04ec00384f70d8e1b9c01284b302ba10340aa8cd90b923fe409a805903d104ee35a8e2709fe140c902850309fe1ad47138501027e1da409d413f8e1a0024380865d0dce12cc20991e306e245948c4918d23ea1a943e384fb02ca293209dc0b32256021206cc2c50dce001c584888a804b009428184fd0d7a389c32c80d8804b13f44208007058a009432c850312161eec10e827e81b30b1435c86e7000e12cc363888b12164c72012c0d90d72001c0128d69058e1af432e86270bd62e5409d83071216076a09dc6bd0cba036416386b90c4e17ac00380251ad22e5406240d992961ae400380250d8e159c69240258d72001c389813f0ea62102011d083050d000600087570dc2009401b91730046013e2c88b9b2449008e000803702fe027437f86c5004603dc06c86850bc2283402740d98bd20032011c037000205fc3a386ff0046001c27b89790ad9008e000817f006e17a424d86550e8e1bfc362868b0c5217848dd862702ce008c5ce83e902760c3c06c40238dfe1b1401b85e1237600040bf802281b30bc4501404fa376008e3138022806f00940008277145207ec09685910c5605fc01b8629036202743a386ff0d8a178c8dd80d9147601540278059029e15b469383190396147a0a7c5911dfe102c2b7872705a6140c0ea84e9068a0b6c4738acb11960e44147810103560c9c0a742db931a29cc16d8f9d170909de0d8861f006e009400086550e8e1b8437f86c5065e0a5c693868b0bc6011408d856d09660be45d041fb8b8e46ca0d8c001004a187c32a85eb0c5207ec19787470dc22b4435e86ff052e349c13b92250362140c2b6427782a607520fdc6e10caa17ac35e8cd30c3e036c096813d89d20c1206dc23b1b66))))) (q (q (q (ReplayFast.packedGroup 6 0x197405a8dbb1b92174a05ac629008e005418680b4801b1d1c00080090c56197436280070dbe080c00682dd01562f7c35d854701de372c17a40878b2e04b2035c7470d15000605f806b0c3e011c008865d0d8a001c000802503aa054c66a808717be1aec35a86bd0e4a45fc2b6811f0ca63ca4904836904ee1522043c06b0022000400380bf0c3e19743968735010d02fe00880470c3e01ac6e48dbb004a075477c80bf17be1af441e917e817f01ac32e8717050e009477c92c10e121b142f08057192a149c46d4089804a19bc2b64087a3fa3252035c629008e0c3432e80110c3e18ac043806b00960032043cdbb073a08fc6e491e880d718ac24d86290c3e01ac00280bf06fa021c053811c810f126c00886292296187c102862b008e27c450591d114960c74509406b8c3e18a424d8b630c56011c00885d104be25f45ef823d0b8e0c34002800d0096330404480871a5e26842ed806b042228c2043c62b0c3e25f411e8bdf0b8e18a4023830d001a012c008849b1982022435d865d010e1a2c38a87470a8237fc2b789f114161ccc52540878c56187c4be823d17be171c3148047061a0034025801109363304044800516c6285404387471b9237fc1258a491446292c33182b08113229417040878cba1a2a023c0110cba1b1448183170ea6021c0a7808901ae011c0aa822110f9011e32e80c51156011c2c34221804a15b206bc65d018a22ac04380d71a7202ac76c87590bd2112a06bc753029e240c31582af011200440aa80908113197406288ab0cc2053c31580470c521d4c18b80110d8a033c23d818900120abc33687250112088406b83070535035e26985db06362c9443380d68313344493b80b1803a02c403a40c58c560c5c008865d031225f406289dd0616033c12e8d10818b053c3a983170cba1b1400483151b960c1c0624315831225f418b80110cba1b140048dcb0b120a0a185c62b00222252139c0f72099053e314814f02e725bc269414f829e0a848248173227206244be814f002218ac18b865d0d8a1d642f586b51b96277412e41898bd21cd43ac41738c52187c0a78087008e1d4c18b82a306160c440b985e90312349c213901704e506260b980470c52088442d84cc82e718a41858311030a18ac314830b062205cc34286c50312229400184eb08a90c2e023814f0546134c0da8342860b012c3ac41738cc2053c30f8dbb0c5218ac02389f3157205cc26980050636089c5b18867175105ce314896e829f1974513865d0d8a18ac18b82830012372c4558011008e187c3a98427055e2494048cfa109a5021e31587530cba1b1418b87010e4a05cc0238087197e0c2c04840878ea6197436283170e021c94043811f046605cc1824087802208cc269862b1f41011e3a980471932011c362814f04660c5c198862b060a021a023c903076a029c00886c524660c5c32e856d1a7202ac03a8629107a011a185cdd70cd10c1641e904907490aae37e8c30843b083415541518eae1b0c0038ddd043903be2cd8c4b2515036e00b80111081005e259850301b60bf431485e10732187c5d881a924261bfc362891f12f2005c18880b481b7187c5f3801105fa036c33b91ed0002023c1da80cb01de18ac25986df0dfe1b142818501056e22541888c5702a2178c0f98c9d060903be6538fcc81b70c2c506808f0c52004417e861f01b619543a386c50dbe0ed425984750c56160c4558bc701de0c942f5849b06290c9637f916e862b178c2818311164a37fc6e789c886172834047862900220bf430f80db0caa0c2c35783b50a0611d418885830bc6126c05a430b941a007400d8305859224da181ca0f1de10bf6198867912b5019e32d91f880b7016c033416f80b605ba007c05b001d02ee02d80ba8453016c11442f180b6450a174c05b1b11052602d814885b7016c3c442d780b6212216ac05b21590b3e02d9110858b016c804406f961a13f40ad82c51fce21ec0378ea0858b17441a68b930256456a14dc0250a3d09de1bb8cfe8477399411d4251870e082c32783470d3a1a7c2ee8eed04a1011e01f8046832b04bc0ca82ce84e71974004858e83bb077468a426780ea1622117c6f50bb5087610e87450cb21bfc6328b79194e05a44f6828705c6446414d421d8dae162c20380951cba279c6fc80e28437012c19241e1969e078410d834d0c5a2ffc5fc8a390a0a454c7e5421b8c5617dc5cb41e183c20d3427f81b083f7432454641e9a1922f620f0c62b1635077e10c803483b743245ed419f8dda21ec7f981b105a236640cf41b1a1922cda0cfc6ed10f62d2c95b8b2a832f28f443d417f9ca60ba41338efc82ef01d445a41758416301a0b9c5650edd059e8038c9d045d05760e581c517c6256a04bc46f1c05025625486590156409202dc05b02ba24646598ec910c5016e0ae809500b625ac7f3887b0f5a258c0088caf12b1025602d815d012a218c8898fe70dda2594366817e812b016c04a89130c3e243a04ac15d012e02543668e770dda259443d80110f5a32bc4b0405b921e057402d8345002a024e008800080b7057402d81730126067c0ba409382ba05dc02d88f3020a059c7f3809312d505de0b9815d02ee065c0cfc15d00b63f9c0b988f312ca024e2bf8092832f082c106815d00b63f9c47988cf007e22e20b9c05b02e605720bfc61f1225) (ReplayFast.packedGroup 6 0x1a2c36286a30d861aa441b81470c1218ba0d4d2a701e230920cdc12f15c906667ab822d0de23fd40f34195832a066460c824719b506661248414832b309467182451a0901d6362871d0e3207b403a419382a601ba0c7c0fd1035063636186c70b6a3e7a0bfc17f1ab9061e6198c371832223c60e417f9a923534671888f1a09039e07680e718b101260bf8c330092306203ac88b0431017602e86c50e3a1b1c38c821905c632241d5844100e905fe01e803b19dd05f602c857a82eb392c08287d082cb09140024155821e31da0a7c14f00dd054e6b7814f8796359a090c6c50d8618ba037c06f029e2c82037c12100de27cc3148b0f163d0486382806f0c522c7c4f9901d041621543f282d1024214743d1414f8c4601ba0a5c5010a0e46da037cb250296053c12b8aad0de221ec430864900de263451e8513171d053e59281550022052e5928153163e05948db816702960094645414b82a62c7c0b291b7164a1bc443d8ff318f2053c683812302960b420b3cf57052a377a0b2cb2502ca054c55686f110f63fcc4308a7302ce193452f4167963e29e486489f3171e081c6118d0682cb054c0008b1e82a72c9455681050de221ec88981530ec62bc43248a3d004a2e3a0a9c1531649055658f8153a56a27ca0a7c55914e9052e10389f2808301042e8814b069a46dc1c282b31401052e04a862d11120f1402091b714921744393817504a20b445e887e30f6220bc0cd8fdf030e2da40f04041829602545f7814f206a142c0a789b90ba20d3404a8bef05fe28b457480410585053e04a850f17dd052e04a814b17de143c0a5809517de174481a89b9145a082c16887e30f421ac4316834c8297052c38180950dbe053c6028b7f147a1d1c3f9884318f5053e0a7850f2069053e3a285d1236e1b7c316834d070a063451f8a09059a143c4ba414ba36e052c500820b22fa10120a5c7e10fca214438386950bb204fe1058a0081d7024c05a4095812a005c36f813f16722c1c3a380ea827f02548db8fec823b22ec30a41198d321bec43f40d799ae4a4458b4095816a025425b86df0b16334c062ce5d0cae06e45bc91fb092502560dc8523006a080404a8011150e32ea04ac0170022025414b8360812b196405a8cd30dbe162c25b81b901c61eac04a86710de221ec0dc8eff0332218401a820102f902d600b8014814716f42e18c06811f06045e4402b9ca605fc46a8e68802f005c02380c4802f031404980170dbe023c01580338eae1a1401b402b818a005c047802b0dbe1b143ab80b500662edc1da4033818a005c047802b0dbe1b143ab80b51f9a028c77f874b198e196c37f837d07260e7c30f85d3006e035c2f085e90cc21bac43d88811fe620ac42e8033057a04640898ef080671b1436081ff097e00ca08cd17109a207ec1ff8a4f1072030a089c9cd0c9a133c51640ff88ee02d2009c65b09f206a4098856b00260e6c07f40ef8dfa493206bd0c922f1034e7ab8d3c802f0314008802b002e3bfc20588a31de1005e00b80c481a3168437840c581a600ac39380c5078a078437e80d10de200fc43d81610a9a218486480ef17c9034606b80d1020a2bec07781050dd21bcc375887b1fe63d1a077c4ff0189035e28680c481a7141406240d18c4a0312064d11906bd031611180c5019220642f786710cfa1b7401a81fd20920c5c32c91391a9e04fa064c0c5044617bc33886dd0e960e3c01b40c58afe088a05fc5a9158502d637f88c71f0d00de3a5873d08ea2fda015c591006e02fc7728105005606e401a9149016a08047ab85ff15f902fe3a585651592151435486a304f2150c39f8bf71c2234e205acb171b162b0a01bc02b03be15944768d150aca31d436f84bb09f60f7475f402b80561b143a58abf0a1a253464c8333015e00dc2b28b150b8a2082057c6df1f06013c96485471b0d00de36f86c50dfe231c3fa402b806e00ac0dc86e90a3e2afc2c884bb0dbe1b1437f85e3023220da01bc49b005606e43748037072e147a01bc49b0aca196c01586e90bd61aec35781b90a3e164440588368057158c0e08016804f158c25a9007193a059c0c784c6801b427455d40018012011c00085e90022003401b8014801b002400880470c3e18a400080c516c6254c186800d0009002631480470002187c0578011008e18a400480010bc6084c10a82010c3e009c05a83f500562d8c8a58b6716d62ccc529864b02c900ae10086c50de221ec7f982cb057a19bc6518410804f009c01580d101a608ec19f891f1d960af40b140b58c52002400082010c56187c01280b5057a0b1c08983af1d9602fc5ea8baf053a2fca05fcb6305961f8442e80bf1442198c5da814b17a102fe36885fb0b862d9a05ac61f00120004109800712fe18a4023865d02c6473c0c94009817e000410080b50012178c10982150d8a001c76582bd11fa236a062c5e9006d02fe3148001016a00242f485e30426085410080110d8a02fc01b8b6a817f247c39380252376236c5a083fd057a06545a640b58c52011c000861f015f254c1868005002a2d8c006cac7044e280a000c079001a02d400080ad01322f7c60a86bd12fa02ac30f865d000e02bc66a80c8801b001c0008445016a026449580470c520034004861f1a4e37246dd8163036a338205ac00100121b1405a80071b9502d6315804b0c3e)) (q (ReplayFast.packedGroup 6 0x319c146803b017309a486140a1807a01b412580550c4a003c38d86c50e221b1c38c80a106fa0f94345866108fa093404a80b9032a0b8c891844f25b502e636286c3149218ec52140a180aa1b0c02d806d0c4a30ec1e2800f0e361b1c38c8c33014206540c38c4708fa1a141268449187e025420c8a228143015402d8c37184a1b148918219181a097c0748c85083e281c1f68c3e807b003c0de871b0d8a1aa40508661007a02e4007856f0e3a1c6460c827f00b900f601e80bb07c6015205dc71d00aa189400787190142011433081bd0ade02ec13f80c100ba338a060c00f037a037406880c081bb00e401d8cf318ed0346146871d0e3209fc036819500aa4a9c1e2800f0ade1b0c040877120ae01740cc8a02818301b40ca8055078a343c680828f19b600ec13090c281771c6c36286a90173257c1a09000807b018c02a805b00da189400780a1008a19840de83c5007a02e495380bb0182345c6898d1f1a1e346c22c828f083205240d584e9193503060368055078a003c2b786c50d461aac3618247051a12c48ed825f0ef208643eb82b9068a280c02e801523ae3c5205dc05500b601b4312800f014201141e28d551a9a35246a28d291aa2341422c8293083205240d584e9194102e634280a0807b00e401e8cf3190d028602a87110e3201f61f6868a80eb1b14361817480db01541f6805b00aa0f14007856f0d8a1c7438886c70e321a2c31286670cc2471c2e98dbb04fe0074018805d183233e46718cf11b3a337c673806308b20a2c17782eb192e33ac0d584470292429c20b83ab02f633ba02ec6c50d861b1c087809500b901a61868d6080bb0b7c08a405780aa0f1402b8d490962344a02bd2a700aa0f140ef84b11a36494c68f405580aa30a402a805b186e01bc02b8c33078e063461f405782421b1436383a300aa015c02e8b99001e15bc362871d0e221b0c363871918320a1c0ca810f012a182c08a813b0d9646dc67289d680af17b436286c70746309400787110e32110402b92a10d1630fc1d48c3b08fa19d430581a908ae0b8c60e8c190452068c5bc405d8d8e1b141d1841700aa2e646068c250e3a1c6460c828705820a341458c1d1026308202dc4e5001d015600784e500de003c2b786c50d861b1c02a805b079a0f245488da10b5646dc068893480b701bc36286c70746003c06081e680ab01bc02d8055079a0f246d0818d1acd015603786c70d8a1c6438d84ad001e1b0c0f38d491b1a16ac25180ed0d0a147c6cd84e902b60a442338cab2076332c04b80550492091c6778d13053e01d202acd490d0a366c148815b001e0154024807d068a309a02acd490d0a366c148815b01da003c363805d18c2015461e825f056a37b43ea8c87219e1ed202ec4170e361b14388871901420dbc228825f0ff614fc0fc8c5080b7105c00786c50d861b1c02d8d4d00d216ac220851f18c6056c02e836f04be09a410f8cf080bb3534124805d19e101a603486c71b423e840a740698b5a003a02dc00f0b5a1b1c362806f0796105c00786c30a3e13a40ad805b1aaa32d40348dab06d64a8488c8c6b017233e2034c06f0796355438887190d16056c36286c713c60fd422f81210c1601a468f81a305e101a6007847d0e361aa433883410b39016e251800f0d861b1c36287190e3612b435386a30d0a016c1158c5b054a4b7202dc6850882039c217800f08de1b0c363851f02b613a403783cb0d8a278c2b780690b3a070c03680dd034602ec02d86c7236e1b1438e86c30e32017414382591dee043c4eb91350229016e1b1845f0d8a1b0c02d8a1c817735446d88cb119a20a44233903a80d310bc36386c513c61c6c3548340801f003c034818d07da003a034c00f00d21dac05d816b094a03f438e871106b206fc0e940bb8d8605ac2da815680fb03b403e4069801e051c1ec80691ae61b0c3638ca51a7e06b43428d77052211a405d815b259d02ee0318d3f01da0b5c3b882db1f5e1c6c38e87110e32355c45782f119ce06dc0be800480d301a4007814718520f640c64069801e1b0c36392df0b6a0fb428f405ba14e1a3c1dd400f801e30a400781c1182613b461b8069187e310c22d81a90d8605c402d8c3302f6429c18882ed05de080c617405b801e07046098171187e310c22d81a90d8a1b0c36383e70a3e0e8c4f1859f082e1e5c2468637185e207c60e81af00b5003e0e087110e321a2c36286c30d8e018c95381ed0326053405d83c507960f340ff83a313c6045c20b81531b4a353428f879708b6167c6bf800f091902ee03783dd00de0f9c05d8d671aca34fc1ae803d04a609241238ce70cce001205dc6c306220bb417780bb1b1a35246cb8d7b1a26116414781af02df091c0b740bb807a084c6d28d4d1afe345c22d81af051e091c05d4213807a018c22c817b06ba429c1298211040635641238d228423343c1238d44840706bc17482d5051e34120a6d2a70d8636d46b784ed1b4211940a6806f07ce0c446c982ed05de306c6c28d1f214e0ba20a6cdb508ca35bc6aa92a70d8a1b0c36383c50792364c4f186370f2e347c6c28247051a06bc347814c83271c4438c868b038207b428684ed02e2064a0ffc4ed03cd07b635186a9196a20dc0a3806f022e0f34655400f903e0a3c00741e79b1a364c1e58c3283bf355461283b11aa107060a087110e32) (q (ReplayFast.packedGroup 6 0xe637888850ff203bc9488a5d06920d2c147855911a204f444188470dd229bc19084ff00de140c1db805100720124162413da522025436d824f032e1bc209dc2850ecd035e2e8929101ae05846268a6081df058407786490ca229aa077c13b06321bc443d80ef0e020282077c0ef002504ee378887b1fe6213401a82010276193c1eb413b806a0804378887b1fe621343a083d682671bc443d882b1fe617542ae8692825706d44c041218632034208ed1c300dd046e08d826f22ad046e382826d03421ebc3d88fd50fee0b44135834a822f197c2b480688227086409c81eb12524512021c04325a9042e38f8e0681ff0e0c138400f801e03fa044c00f011102be00780ae8203003c46340fb801e0402078c00f08a903b6007868281d3003c4d840e7801e07d206ec00f0235034e0078e0081a3003c6e340c3801e2272060c00f246502fe00785248177003c17c40b9801e06ea050c00f03b1026e0078234812f003c3c24083801e0bca040c00f201501f6007924480eb003c60b406d801e3cd2034c00f1f010176007837280b7003c13d4057801e07ca02ac00f0b7100f600787248077003c3604027803a007c2e740158076004400a8001007a171404a86f1236e07448648027235e28b45b289d2808b1594009403d8076187c01d8001002a004432a80450bd6080404a8b010dd621ec7f9805503a2427401e89ee80ab025458086eb03a2009e8648026808b00ec008801506fa07440008095214a2c04375887b105600448db8ef10226009c0979176804f21ec7f980c3004e2ba44c48a4e804f220442e887b1fe602541138b6f1bbe45ac24184ae802b00ec02280db0c3e2c040088015004e15ac6838aaf00ce11fc3758883108e01840b040278076004402280db0936009c2058c010605005600a803b008a036c30f91bd08ea126c10080271802034c1814045800200ea01ec989139500ee0828019958600ec00b8105007a006443d403d9fce2bfa00cc10500323fcc37480bf00a100662818019020a1b3c375887b1fe604747a34019820a2b940cd92548027004c00880550032016c5fc40198026011402a80190a3a28e200cc019041600f402280550026144c28d88d917ba1324037403d80aa006402b803c80b71474022c0450026141c0284055836213f4009404580aa01bc27f805d0026011402d405d80b601540f0806f2192049c75884ff1449016e02a806f0c5a2d3202ac01309fa015202bc011002501560ad831f003206c446c8bdd04ca1e742c94045a19200445ec40198a0e004e00c810b00260154022806f13f20126093820b23321ac2022c62d00250066287801382c22d340228013002a1bc443d8b4b2192262459b801914c90116378887b1dfe2d2c2a98b46807b01145fc40138026058401e8049169a005c5a7801114ca457c5a3403d807a01245a680250361004e2cf8049169a005c5a7803d00ae1a848db8025092e004c8af8b9e80af01245a68017169e00f402b802500262d2c38286f920fa2a72009c049169a005c5a786cb033e0804009803480af1c140248b4d002e2d3c37c81db20fa193402b804703f5015e02481e916990126287804880ab18a45a340498a0204e401e83090c5a01bc08581271792375403d89f8808b19245ff403d807a01140828b46808b00f40228aef17f228e485a8bfe807b00f40228b4c807b005c5a786cb0df2011c00880491eae059c7f381fb040e00f443d40498266294413a8aec808b141c2878501236e0154316806f008a0124316806f13d2289415f838523210156280862d00de26cc4c282bf1ae20e1431489be809318a451a4045863e1ac43ce8ff304ca3f84570403d93aa28dc0088989146500ee1698014807303c42d3400f801e00e407d83f1001e02340c0800e807300e438887190d1500e601d800f007206140228039001e1b1438e86c30d8e1c640fb9083050e0c3c01e8154808b00e4007803b030a003c38d871903ee08dc01a403d801e1b1c0bc813880770fcc00740398d0a003c1f980391ace169400f8d3a8073003c1f9806f1ade0f1c4018d64801f0154388871900fa003c01c80550c4a011201cc03b00da1aac361803902c601a201cc03b1a8a01b4687828d185e03b41088055078a1b14363834505721f5486791db18ba020c01c8ceb02b60c8c641403b8d561c74036800f0d461c44024822b0cf200ec1ac813d001e1b0c18892ab1b5d00ee024800f0b2208ac342803d00aa00ec036805b078a1aac361816325a60c349538d6f1a7e33140028d671ad6115c14781a702dd0126351806d001e1aac09e871d0e221b0c03a896f06b100f61fa800f0e221c64345847d0cc201b4362871d0d861b1c04a8f8705c63b640ca827f1486292408788ea80771b1c02a850500760fd4007856f0a7e0f143fd872703c21b0c286809500a22d04095854e8077003c036805b00aa0f142b787110e32028405d80c1032a012404b868b254e1984040877b104a015c12f803d0076095402e8cf0807b025c01e800f037a1c4438c868b054611f45bc409780aa02ec060804900da0654050800f0136016c1e284a7093a025c34282890172252412f90c302fd02e6036819500b601541e280e7007609546a68cf10172318a060c055007a0fb4388871903de1a2a05dc3e700a900ee036819500aa0f146a88d1b19ea) (ReplayFast.packedGroup 6 0x6600c800b1bb100660008659001606d4016803100120064012803c809712e40744019803206d4005804b0cb2002c0da802d006200643a383350d1600d40eb8ca30cc21ce407a805504fa042c125869108a50156100904911d60a0c93f83f5090205a201ec019001606d401e804b98ca0cfa01ec0090cb2002c0da802d006200643a383350d1600d40bc81870cee2de401e8047840201e201ec5bf067900c619d83390e8e19e4345402d803206d40058fee8033002c00c802d0ea206d432c86e50ea2196434582a901f206d433b8c5f0be100b600c80f9094a126424f818f0206230c13e40198cb202cc00c800700a9006632c800b036a1d4437285b1000e025a005c00b003200b408b8031209e02b41a88d3b016500c600c802d022e196418b80d300061d4c2698085039a40dc8fd816d02721e543c7402d8032000c00580470cb205ec1d1802d09a601942d8806908361f12016c019039e1d4c32c802d0d161984023800b000605ec00483171a22092c31d8034805b006418b865909523444058883c8033002c0118003008e002418b87530cb200640bd83a30f8a00f42b6802d0d1619843178607097600d41b280fa805b006400580030ea60c5c32c80470746008c0bd87c5007a15b4342894d0006002c04886850016011c317801900061d4c18b86590746008c0bd87c5007a15b40168d1123921a1c2188031013620f2018cca9257900b618b865904e5006600c800300160c5c02387530cb20324018801f11160ef439a894f0d150066005802300de011c0048019070a000c01c91b7008e00247e5803480470c5c0238659005a0c1200cc00b0032011c18b89030ea619643e2803d0046110c055868b0c5e19d433981c501c5008e3a983170cb21f1401e8565008e1d64171802323be112a011c3170cb20a0c00c84a3092a060c40d84d28033000c005851e8007002c011831700061db4005868d209e012c1a880b2800708cc009800b062e011c3a9865902e6028434582a9124e18bc33886090ce6044401e90ff0006413c7cb801882230c5c10d8503019b01bc18884d70bb5028600583170ea608cc0b980a700261e7c42d81c3095635a487d904f20520066025886c801700d40238009062e1d4c32c800b093a1a2c33080191a72044495140198016006406f86590c3603341a883170a1a3ed419b80a0819b134c0428117128d00663a9865900161274345862512060064151824d019a1b7c5fe4019808e0024312800b093a1d4c32c868b120635b426985110fc213fc334820105c6476408b8175060e00620bac31103a60694213400b831244e425381751206002a0bac3170cb2062489c84a71a22092c4b481550c4a011c0048175038d062632c8199039606220ccc199036a0d443a98659062e240c0cd8be3066e02cc01e85b106510446125811083370c5c0e780f504ce25ea0ccc62509a606640e591bd007e0c420ccc65903130c5c0c4400980122d72051c0090145065e0048374832b0024102419380122d8a087c009021d064600491d0831b0024443418b80121f2a0c3c0091b7106160048b4282ff002441d417d801235d20bdc009094105e60048d2082ef00248a741758012209a0b8c009152105be004818a82db0024187416b80122daa0b3c0091815058e0048fea82b700245e141578012454a0aac0092295054e0048940829f00244ae414d80122c4a0a4c0091775051e0048a88827f00245b9413d8012233209dc009152d04ce0048aa28253002455a412580122372090c00917a904660048bf2820f00245994105801229b2077c009158d03ae0048b4081b7002448f40b58012296204ac0091405022e0048a22809b00244ef403b801227c201cc009145d00d60048b66805f0024049804c805b012c0bb4019a13a064200bc2c900750056016801b005e122a004c017003200d401c8015001218ac04590c914c6193459f408b80de1bc444187a10dd2341c09186b10a06014201cc001141d00d600b86f110f600d48528860806b00d42ac8160806b004400cc035012a006400b808a806b006404a8dad007200d204ac55904860252045c6f1222600e4591808b0ec5025686480391675006601c8019007243240128b3a806b2d6c3268a68802f03ac05a86e1012a005c37f80db0ace12dc0778035020e0862077c58b03721d1c32b80d1093e3974449831901560bd206dc161012a029c06d40878986021c07140db816a1bc488986e1012a03bc00982ab01b6025400b8a870ad60482077c095002e158c49f812100690056077862b02321bc443d8ff3002a08041688123020a220c423806f1a0e470c4fa4015820a046431580150de221ec2cf86e9128a0a6c50089891399046686489f6820b0894077c03913f901262b6803c8073041407781330092080401c92a91651012601a8039820a00e401281190de221ec80f81290e0a00e485e884d1e0e0df4024806f1a96083c1bf8ff304be46dc47f8125027504a631e8119820a1bc443d8ff30072009408c8a3d167d03be012803881af197c143871702d9012628684ff0de221ec06b819d0091028605980a081af13fc378887b110200e40ea8511009340d409f8ea080734a442e8927d007217440fe86f110f63a844e6812906fa048c097810914c500e609e83190de203bc2cf887b00721bfc3a389ed01ad)))) (q (q (ReplayFast.packedGroup 6 0x1c5408f400f801e13f40bf400f8aba03aa006c00d001d005e1c1806e801b0034049802f002e0bfc3174017804e1bfc00c80ed002e0c6200cc02f00de009c00b80930dc2003400c87470dfe283439d831901a22a1c014803700622d6c02085330096145c0108eff07c100c637f8019001a1b8400b8093005e1d1c39d9077004e283418c80d100de00a401b8a870ade0c6c01886fb11362dec37d8f9c80631bec37f8019001a1b8400b8093005e1d1c39d9077004e283418c80d100de00a401b8a87063600c47db4037a36e102c0258517004100c64eb8df1139d00a60c9800902f20554014402f802e024c00680190e8e18b40c980350012043c0179077141a3edc18d817d02ee07940c6402f802e009c37f80ed063218b400b80930012043c0068193005e34c442a87e501b62e740184027802e024c2a580270c5a0152018c2d1005b049c0284027806e00343708933002e024c0138757078612f405c8f830dfe017400f8cd30482311400c874709ca1cec772812d0d0a0c6c1728bb70059009e01b806f0e46024c00687470dfe00fc0098027008e27b427480310e7218bc669800d0dfe1bd417d403180322834407874720ee0c6c50680170126003400c8030808f00dc01f80190ada003404980130dfa01bc2a5850103260024014c4f1020d009e01b803f002601bc39186e100321bfc0968027005215b425980bb174100a6096831b1dca005c049800d00321d1c37f89ed005200c60c98009014600bc01840298e8e1b8439d8685002e024c28782810dea044a013c12d06361d1c370873b0d0a3b9401b803f00de1c8c00b8093001a006437f86bb0d7a00a40138cff013a0bb401689ed1a0601d4079822e805b004c37e854b150e15b405b83670a02315c016403f8dc2013a01bc00d0e8e34bc01b8c990b22253429c87b701b900de0068d2f013e1d5c04986e115b63e1c0728435003e01bc317850f0ed208ba00bc00f0002003400c80470df600fc0c980090c9200dc00b81550c5e0124032851504610196083929b030a0e1c1568038802f000400480db0aca334c32c80e5002e01ac06580ab0cc246ac364895480930df494d40378002012400c803f0012011c0ab8fb70402019434280d7015600da032c049000200fc006862f0cb212740354049803219643a386ff004a001c024403f8c5a00fc000865900321d1c37f8025000e24cc95c836101b205442b68089129a40ac0574047800200645ad80a7008100de0038361013900862b184b500420d0200bc6e10ae6334c043400f801e011c36b800d0e8e1bfc31687570066005c26f87be806703c41e14017808e1b5c0078037053213ec019800d0c5a01bc31486ff0dea17042ed8769003a006c00b4033808e18b401986d70c52003437f808113c60ea400e82c9004e01b201bc50f008d00ce2808046802f009c00b400f808e14043ab80470dae17bc03c80330dea18b432b807305fa18a437f8037001e01940ae87c306662fdc4aa8449015202041d440658dfe003402386d70c5a0194039800f0bde01e4019806f0dea195c3148281045e0ed4089808122320c5c9514079808e01e4041850f1791020e023862900f20e8c00689d900e600642b680c104321bd46ff82d90a1e01fe09c80431d3901ce023862d008e01fc03986d7001a1d1c37f894d00ca013a039c6d70dfe0404039407f965a01e6316804680cb03c48404047801a1d1c02392570b6e31ca023c00d0326011c005830d000a019404a40698c9200d2032c22701dd011e01a80950dbe041400681930b8603bc00681930e8e1b548b587e10fb621743f38fdb063639648ca402b840e01fc05a400d80321d1c3388d15103200ac30f8047065e189403780650c4605bc0048219021e253401a801302b646342df81431096214c42a885f103a1f94006838307f207c407f8f030856098c0c881c90575019602386230015011e01587470ce2187c03286590c4601a43458d15003218948e480f7001200d40238fb680d300640aa406580ca077400c806903024972034c6230432206468a86710dba1bfc04a8dff0c0a184426f808280cb188c6ec405b8bf200d202ac009021e3edc01a402b80aa195c40c81dd0ce200643a386ff0d16125425186230c3e2df400480350df619242df802b0e620a0c8db810f1eb100ae32b87470ce2188c30f800903ba1a2c01a85bf0df6189400c87230056329c0a784ad1f1604f47de8409002604942a682088057195c3a386710c46077434584951032128c5be80550c4a0cc4669830d00b6040c015827d0209016e32b87470ce2188c669881906620c3415281dd0d1612542518b7d0c3e01540038219005637fc02640558cae20640ee86710e8e1bfc04c861f0c46002437b80a50d16329c221843300b60cc415282a1061a00d447c87d30cf6001c026401980ca13f428380110012015400c8147041a141c0dc8149006a192415380128033141c00c8055020d00662838747080e006466140558a0e06e4009803507f2141c01a80110012141444b80550cc223aa02ac035040201bc2e881b9112e13f4009866100aa01940b88ac1041a051a032c8970cf21b7c3ab82f70189015603788970cc213f401a85d10cb2001c05f8171243e18ea01ec48500dd00c62e886fd236e1d8c7cd882d070a2ce4004919b1be22c1a016c89b027d) (q (ReplayFast.packedGroup 5 0x144001800909fe00540878bc91be600fc023803b06da0132001c0170026000c24f8840802f004c00b810902461404002800f00120034005810502ce43aa00bc0050a02003c02d80088027140400284ff09fa017400680130012003c02780170a0600b400d40038a06140400a83110a0221bc78680030a020014087401b80e644f40304013800a140402e816e800b140c00a850109fe009427e8d070002187c00285e924260c441be800d1216059c11f8dff0039001630f80010caa13fc280800d004a341c27e80150966140c26e87150e1a1c8c0148005018603348fe808c800b005428084ff004a13f468386550002187c28184b309ba006c01487230e1a0c4400684e509d6287c03e8005032a030c009831100a2226476b80bd056e15c445981208053032c06f918f212603344a183c28037009425984dd0a06341c27e84ff0a020054276801b0196463c84980cc80371c8c386865502b2006c3b480c301990096281802500b2000493840258a0200940008163001a059c0078076804b140430f81930caa003400784d9024613fc00a839b02622b440288311000200d40b38237047a01c401f802b1be500760c88054802b01bc314850300de0094028801507320e6c1ca921309fa238c014801d006200dc6644029801a031c06a861f029e054c09e81370956064c01e803f00e9007603786e712410056037865509660094373806f003a00a401a86fb00a2043400a84d909fe1da402f401580de12cc01286e7003a00a42f585c500a621a426e81350ea6349c1ab801480a71c2c0a24029993a085c09a80570e1a137200ec06f0c5601bc1d0801f00a221a401284b3001a059c00e8029207a014c02f84dc803b009400e800d02ce007c02884b3228207dc435805f8ad6004c0078035006e049c038803f006a01ac6ed4029801e0e8400e8051006a096c014885700be048c038803f1b7e0412038c04d0c9a065a014c3a10c3e1954007802902c601c402f80778246065a03ac0351c52198c0b54071801a4774046406f8a0201c42b5802502de002427f802500261bf42b585670a9621cc423806f026604740a3406f80261bf42a587631faa140c037805080e314040384073a27a04ca038c00d02ce003c01280090966213c082406f824e425a030c18b00c23464422406d825e03aa035c3f9020d019e28484fd0a0e05b2032c00f11810176001886880ab022c216804c809f051c09086f90439012e1e3806e80930f2c0374047879a01ba020c07700dd00fe03d806e806f148420940138ac6004a018c701002500be180800a80331c8c00c40298ad6019a013c3130015008609c80708033) (ReplayFast.packedGroup 4 0x1c4b682650f3a003c28380010006001c09c804300123a8c640896d00221b640af808f069e3ed44858141000a0bec019400f800200343148013000e000c021813904323a0c08a8c810042003c00a874d0c8e3b3a00ac96d04ca210c001804313ae347402288f71d9d004e0008629000e000c09c804319020c5c32c802309a61d3c0178dd5036a00647da80c302563a8c5cc804700fd00463118000801f141c000400b8002000c2879022801300042da80fd00060d14004808f0a1e04e4021896d03a614643428dd51d4e3a5475280410346018c14882b908d21f5c16740098002002418b88990166188c32c84d3004e23f40da80190186329c3978dbb1621002600086290002086428780010b6a03f40e9890b1792188c0d981b5016637fc17d823e800f143c00040059baa012474f4001800601b400680050016059c00391b70002065a003c00d000a019c008800b021e059c0008064800b0534006800f000a001c0b0810500da059c08d4007800e0014008810f0012003c097800d0002230437c8695123604a2003c005001e04ec000800d02321be443087f31f8a00e2002c00d02ce196400780010ec61c1c7ea806d05a2001c11c4001800201a400440018002041432680348007140402e80050432140c280801506221404437800b000a))) (q (ReplayFast.packedGroup 2 0x2c1738404801f0004316800f025e000400380030272001600280098012078a002c0010006001c09c8011002a375464086d9008e001474e84e1188a12440708e8301ce059200ad21321e202343b48e9d1d46033c00f804b07863a7a009c047000a311403f400f8002004c316800e8027052c000400f8002) (q (ReplayFast.packedGroup 1 0x1401f8fb50012000c0038139002200540098dd4800b0004316800b000e000c09c800512d9002e00086290006001c00781270086003403391b70042) (ReplayFast.packedGroup 0 0x428780011192000437a80010016001c00181390022141c31680151baa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36539 : (runProg 6 (evenMask 217) (s36539,get4 s36539 0) p36539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h29 h30 h64 h78 h80 h84 h88 h90 h93 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s36539 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),Z864,Z864⟩,⟨Z1894,(R Z5834 u117 117),Z1894,Z1894⟩,⟨(R u116 Z2640 116),(R Z6831 u88 88),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z164,Z3862,Z164,Z164⟩,⟨(R Z1125 u88 88),Z5260,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2031,(R Z6132 u28 28),Z2031,Z2031⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7084 u88 88),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4383 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,Z5502,Z1391,Z1391⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6402,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7515 u88 88),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u108 (R u80 Z590 80) 108),Z4782,(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨Z1723,Z5653,Z1723,Z1723⟩,⟨(R u107 Z2428 107),Z6576,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5144 u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1935,Z5982,Z1935,Z1935⟩,⟨(R u116 Z2695 116),Z6862,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨(R u71 Z1169 71),Z5292,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,(R Z6190 u88 88),Z2071,Z2071⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7131 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z436,(R (R Z4418 u29 29) u93 93),Z436,Z436⟩,⟨Z1563,(R (R Z5527 u29 29) u93 93),Z1563,Z1563⟩,⟨Z2295,Z6432,Z2295,Z2295⟩,⟨(R u126 Z3208 126),(R Z7594 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z4828,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1758,(R Z5694 u117 117),Z1758,Z1758⟩,⟨(R (R Z2475 u44 44) u64 64),Z6634,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3757,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R Z5176 u84 84),Z969,Z969⟩,⟨Z1963,Z6012,Z1963,Z1963⟩,⟨Z2743,Z6896,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z315 7),(R Z4150 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5424 u29 29) u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u121 Z2126 121),Z6248,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2964 121),(R Z7217 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z493,Z4548,Z493,Z493⟩,⟨Z1604,(R (R Z5549 u29 29) u93 93),Z1604,Z1604⟩,⟨Z2342,(R (R Z6495 u28 28) u88 88),Z2342,Z2342⟩,⟨Z3261,(R Z7705 u88 88),Z3261,Z3261⟩⟩,⟨⟨(R u71 Z749 71),Z4884,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1808 107),(R Z5728 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2515 57),Z6719,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3803,Z88,Z88⟩,⟨Z1077,(R (R Z5224 u29 29) u93 93),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z6070,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,Z6956,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4315 u29 29) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),Z5465,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6356,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u121 Z3057 121),Z7273,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4671,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u1 Z1668 1),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2377 126),(R Z6534 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3323,Z7771,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z817 1),(R Z5072 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1854 116),Z5772,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2589 116),(R Z6754 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,(R (R Z5123 u84 84) u117 117),Z877,Z877⟩,⟨Z1899,(R Z5859 u117 117),Z1899,Z1899⟩,⟨(R u116 Z2645 116),(R Z6840 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3868,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,Z5266,Z1129,Z1129⟩,⟨Z2052,Z6144,Z2052,Z2052⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z7096 u88 88),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4392 u29 29) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1427,(R (R Z5513 u29 29) u93 93),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6410 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3195 126),(R Z7524 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4809 u117 117),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1734,(R Z5659 u117 117),Z1734,Z1734⟩,⟨(R u107 Z2434 107),Z6592,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z932,(R Z5151 u84 84),Z932,Z932⟩,⟨Z1945,(R Z5990 u28 28),Z1945,Z1945⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6877,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z286,(R (R Z3918 u29 29) u93 93),Z286,Z286⟩,⟨(R u71 Z1175 71),Z5301,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2076 120),Z6200,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2952 121),Z7138,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4472,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1579 u29 29),(R (R Z5532 u29 29) u93 93),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2304,(R Z6450 u88 88),Z2304,Z2304⟩,⟨Z3229,Z7613,Z3229,Z3229⟩⟩,⟨⟨(R u7 Z720 7),Z4842,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,Z5701,Z1762,Z1762⟩,⟨(R u80 Z2484 80),Z6652,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R (R Z5188 u84 84) u117 117),Z982,Z982⟩,⟨Z1971,Z6028,Z1971,Z1971⟩,⟨(R u62 Z2777 62),Z6905,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4176 u84 84) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5430 u29 29) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2145,Z6260,Z2145,Z2145⟩,⟨Z3018,(R (R Z7238 u28 28) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z515 u43 43),Z4622,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5561 u29 29) u93 93),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2347,(R Z6502 u88 88),Z2347,Z2347⟩,⟨(R u126 Z3293 126),(R Z7734 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u80 Z794 80),(R Z4900 u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1822,(R Z5739 u117 117),Z1822,Z1822⟩,⟨(R u121 Z2542 121),Z6725,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3821,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z5229 u29 29) u93 93),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z6080,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2842,(R (R Z6982 u28 28) u88 88),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z337 7),Z4329,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,(R Z5469 u117 117),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6364 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3071,Z7337,Z3071,Z3071⟩⟩,⟨⟨(R u80 Z578 80),Z4707,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u65 Z1689 65),(R (R (R Z5583 u29 29) u93 93) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2388 126),(R Z6544 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3333⟩,⟨⟨(R u1 Z828 1),(R Z5094 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u108 Z1859 108),Z5778,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2602 116),(R Z6769 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z887,(R Z5130 u84 84),Z887,Z887⟩,⟨(R Z1921 u117 117),Z5960,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u116 Z2649 116),(R Z6845 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z5271,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2056 u56 56),Z6160,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2940 57),(R Z7107 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4400 u29 29) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5517 u29 29) u93 93) u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 Z2279 108),Z6416,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3200 126),(R Z7568 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4816 u29 29) u93 93),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1743,Z5670,Z1743,Z1743⟩,⟨(R u107 Z2439 107),Z6608,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3715,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,(R Z5156 u84 84),Z942,Z942⟩,⟨Z1952,Z5996,Z1952,Z1952⟩,⟨Z2722,Z6888,Z2722,Z2722⟩⟩,⟨⟨(R Z295 u78 78),Z4010,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1199,(R Z5308 u117 117),Z1199,Z1199⟩,⟨(R Z2105 u43 43),Z6210,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z2956 121),Z7152,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z470,Z4508,Z470,Z470⟩,⟨Z1588,(R (R (R Z5538 u29 29) u93 93) u117 117),Z1588,Z1588⟩,⟨Z2313,Z6460,Z2313,Z2313⟩,⟨(R Z3233 u64 64),(R Z7645 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4849,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1771,Z5709,Z1771,Z1771⟩,⟨(R u108 (R u80 Z2493 80) 108),Z6670,(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1047 u29 29),Z5214,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1975,Z6040,Z1975,Z1975⟩,⟨(R u62 Z2790 62),Z6911,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4197 u29 29) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5444,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2161 u58 58),Z6270,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z3029 57),(R Z7250 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 Z523 107),Z4648,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u80 Z1638 80),(R (R Z5566 u29 29) u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u62 Z2356 62),(R Z6510 u88 88),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7747 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u80 (R Z805 u78 78) 80),(R Z5062 u84 84),(R u80 (R Z805 u78 78) 80),(R u80 (R Z805 u78 78) 80)⟩,⟨Z1845,(R Z5748 u117 117),Z1845,Z1845⟩,⟨Z2560,Z6735,Z2560,Z2560⟩,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u30 30),Z5241,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2013 71),Z6100,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2856 120),(R Z6996 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4367,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1376,Z5487,Z1376,Z1376⟩,⟨(R u107 Z2226 107),Z6374,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7489,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4758 u84 84),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u65 Z1698 65),Z5598,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2404,(R Z6552 u28 28),Z2404,Z2404⟩,Z3351⟩,⟨⟨(R u65 Z845 65),(R Z5100 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1863 116),(R Z5785 u117 117),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2629,(R Z6795 u88 88),Z2629,Z2629⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5138 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1925,Z5974,Z1925,Z1925⟩,⟨Z2658,Z6851,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5276,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2064 120),Z6180,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2944 57),(R Z7123 u88 88),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R Z5522 u29 29) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u108 Z2285 108),Z6424,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 Z3204 126),(R Z7589 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4821 u29 29) u93 93),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1752,Z5686,Z1752,Z1752⟩,⟨(R u107 Z2444 107),Z6620,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3753,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R Z5170 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1957,Z6004,Z1957,Z1957⟩,⟨Z2735,Z6892,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z304 7),(R Z4123 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1207 u56 56),(R (R Z5419 u29 29) u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2119 121),Z6224,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2960 121),Z7164,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4524,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1600 u93 93),(R (R Z5544 u29 29) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2330,Z6476,Z2330,Z2330⟩,⟨Z3257,(R (R Z7691 u28 28) u88 88),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z742 71),(R Z4864 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1790 u43 43),(R Z5713 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u80 Z2500 80),Z6688,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5220,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1984 7),(R Z6058 u88 88),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6946,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4240 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,Z5456,Z1358,Z1358⟩,⟨(R u108 Z2175 108),Z6292,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7256 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z540,(R Z4659 u117 117),Z540,Z540⟩,⟨(R Z1654 u88 88),(R (R Z5571 u29 29) u93 93),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6522 u88 88),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3318,(R Z7753 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z809 80),(R Z5067 u84 84),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u108 Z1849 108),Z5762,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6741,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3551⟩⟩,⟨⟨⟨Z160,Z3858,Z160,Z160⟩,⟨Z1119,(R Z5254 u117 117),Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z6120,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2860 120),Z7046,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4377 u29 29) u93 93),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1386,Z5493,Z1386,Z1386⟩,⟨(R u107 Z2234 107),Z6382,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7502 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z586,Z4773,Z586,Z586⟩,⟨(R u65 Z1704 65),Z5625,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2423 u43 43),(R Z6568 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3357⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z5826,Z1879,Z1879⟩,⟨Z2633,Z6811,Z2633,Z2633⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z866 26),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1895,Z5845,Z1895,Z1895⟩,⟨(R u116 Z2642 116),(R Z6832 u88 88),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z166,Z3863,Z166,Z166⟩,⟨(R Z1126 u88 88),Z5262,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2035,Z6134,Z2035,Z2035⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7085 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4384 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R Z5505 u117 117),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6404,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u62 Z3181 62),(R Z7516 u88 88),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u108 (R u80 Z591 80) 108),(R (R Z4799 u29 29) u93 93),(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨Z1724,Z5655,Z1724,Z1724⟩,⟨Z2429,Z6580,Z2429,Z2429⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R Z5146 u84 84),Z917,Z917⟩,⟨Z1936,Z5984,Z1936,Z1936⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6864,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u14 Z267 14),Z3886,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1171 71),Z5296,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2072 120),(R Z6192 u88 88),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2949 121),(R Z7132 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,(R (R Z4419 u29 29) u93 93),Z440,Z440⟩,⟨(R Z1574 u29 29),(R (R (R Z5528 u29 29) u93 93) u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2297,Z6438,Z2297,Z2297⟩,⟨(R u126 Z3209 126),(R Z7596 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z705,Z4837,Z705,Z705⟩,⟨Z1759,Z5696,Z1759,Z1759⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),Z6636,(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,(R Z5181 u84 84),Z971,Z971⟩,⟨Z1965,Z6018,Z1965,Z1965⟩,⟨Z2744,Z6898,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z316 7),(R Z4162 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5425 u29 29) u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 Z2128 121),(R Z6252 u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7220,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z496,Z4562,Z496,Z496⟩,⟨(R Z1605 u93 93),(R (R Z5550 u29 29) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2344,(R (R Z6496 u28 28) u88 88),Z2344,Z2344⟩,⟨Z3263,(R Z7707 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u71 Z751 71),Z4887,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1814,Z5730,Z1814,Z1814⟩,⟨(R u57 Z2518 57),(R Z6720 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3805,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z5225 u29 29) u93 93),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z6074,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2836,(R Z6961 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4316 u29 29) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),Z5466,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6358 u88 88),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7278,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4679 u117 117),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u1 Z1672 1),(R (R Z5579 u29 29) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2380 126),(R Z6536 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3325,Z7777,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u108 Z1855 108),Z5773,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2590 116),Z6756,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z879 26),(R Z5125 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1902,(R Z5871 u117 117),Z1902,Z1902⟩,⟨(R u116 Z2646 116),(R Z6841 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z191 u84 84),Z3873,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1132 7),Z5267,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u56 56),Z6148,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R Z2928 u88 88) 120),(R Z7097 u28 28),(R u120 (R Z2928 u88 88) 120),(R u120 (R Z2928 u88 88) 120)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4395 u29 29) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5514 u29 29) u93 93),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6411 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3197 126),(R Z7525 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z4813 u29 29) u93 93),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1735,Z5661,Z1735,Z1735⟩,⟨Z2435,Z6600,Z2435,Z2435⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R Z5152 u84 84),Z935,Z935⟩,⟨Z1949,(R Z5991 u28 28),Z1949,Z1949⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6884,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z289,Z3931,Z289,Z289⟩,⟨(R Z1177 u88 88),Z5302,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2078,Z6202,Z2078,Z2078⟩,⟨(R u121 Z2953 121),Z7145,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4490,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1584,(R (R Z5534 u29 29) u93 93),Z1584,Z1584⟩,⟨Z2306,(R Z6452 u88 88),Z2306,Z2306⟩,⟨Z3230,Z7615,Z3230,Z3230⟩⟩,⟨⟨(R u7 Z722 7),Z4843,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,(R Z5703 u117 117),Z1763,Z1763⟩,⟨(R u108 Z2485 108),Z6654,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5192 u84 84),Z1023,Z1023⟩,⟨Z1972,Z6030,Z1972,Z1972⟩,⟨(R u62 Z2780 62),(R Z6906 u88 88),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4182 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5432,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2157 u44 44) u58 58),Z6262,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u57 Z3019 57),(R Z7241 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z517 u43 43),Z4624,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5562 u29 29) u93 93) u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2348,(R Z6504 u88 88),Z2348,Z2348⟩,⟨(R u126 Z3294 126),(R Z7741 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u80 Z801 80),(R Z5058 u84 84),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1825,Z5741,Z1825,Z1825⟩,⟨(R u121 Z2547 121),Z6726,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1089,(R (R (R Z5231 u29 29) u93 93) u117 117),Z1089,Z1089⟩,⟨(R u71 Z2007 71),Z6082,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2848 u56 56),(R Z6993 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4331,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,Z5481,Z1372,Z1372⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6366,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7355 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u108 (R u80 Z579 80) 108),(R Z4719 u117 117),(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨(R u65 Z1692 65),(R (R Z5586 u29 29) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2391 126),(R Z6546 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3335⟩,⟨⟨(R u1 Z830 1),(R Z5095 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u116 Z1860 116),Z5781,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2611,Z6771,Z2611,Z2611⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R Z5132 u84 84),Z897,Z897⟩,⟨(R Z1922 u117 117),Z5962,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2651,(R Z6847 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5272,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z6168,Z2058,Z2058⟩,⟨(R u57 Z2941 57),(R Z7108 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4403 u29 29) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1445 u84 84),(R (R Z5519 u29 29) u93 93),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 Z2281 108),Z6418,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 Z3201 126),(R (R Z7578 u28 28) u88 88),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4818 u29 29) u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1744,Z5671,Z1744,Z1744⟩,⟨(R u107 Z2440 107),Z6610,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R Z5165 u84 84),Z943,Z943⟩,⟨Z1954,Z5998,Z1954,Z1954⟩,⟨Z2723,Z6889,Z2723,Z2723⟩⟩,⟨⟨Z296,Z4022,Z296,Z296⟩,⟨Z1203,(R Z5309 u117 117),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6212,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2957 121),Z7153,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z481,Z4510,Z481,Z481⟩,⟨Z1589,(R (R Z5540 u29 29) u93 93),Z1589,Z1589⟩,⟨Z2316,Z6464,Z2316,Z2316⟩,⟨(R Z3234 u64 64),(R Z7647 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4860,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1787 u43 43),Z5710,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u80 Z2495 80),Z6672,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1049 u29 29),Z5215,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1976,Z6048,Z1976,Z1976⟩,⟨(R u62 Z2792 62),Z6912,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4199 u29 29) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,Z5447,Z1341,Z1341⟩,⟨(R (R Z2162 u44 44) u58 58),Z6272,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u57 Z3031 57),(R Z7251 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u107 Z529 107),Z4650,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1639,(R (R Z5567 u29 29) u93 93),Z1639,Z1639⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6512 u88 88),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7748 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R Z5063 u84 84),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨(R u108 Z1846 108),(R Z5749 u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2570,(R Z6737 u88 88),Z2570,Z2570⟩,Z3546⟩⟩,⟨⟨⟨Z156,Z3833,Z156,Z156⟩,⟨Z1108,Z5247,Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6104,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2857 120),(R Z7000 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4371 u29 29) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1378,Z5488,Z1378,Z1378⟩,⟨(R u107 Z2228 107),Z6376,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u108 Z3116 108),(R Z7491 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4761 u84 84),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u65 Z1700 65),Z5606,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2409,(R Z6558 u28 28),Z2409,Z2409⟩,Z3352⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5788,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2630,(R Z6796 u28 28),Z2630,Z2630⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R Z5140 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1926,Z5976,Z1926,Z1926⟩,⟨Z2659,Z6857,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z5285,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2067,Z6182,Z2067,Z2067⟩,⟨(R u57 Z2945 57),(R Z7128 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R (R Z5524 u29 29) u93 93),Z1553,Z1553⟩,⟨(R u108 Z2286 108),Z6426,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u126 Z3205 126),(R Z7590 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R Z4822 u29 29) u93 93) u117 117),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1755,Z5687,Z1755,Z1755⟩,⟨(R u107 Z2446 107),Z6626,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R Z5171 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1959,Z6006,Z1959,Z1959⟩,⟨Z2738,Z6893,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z306 7),(R Z4131 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1208 u56 56),(R (R Z5420 u29 29) u93 93),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6232,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2961 121),Z7203,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4528,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1601 u93 93),(R (R Z5545 u29 29) u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2332,Z6484,Z2332,Z2332⟩,⟨Z3258,(R (R Z7692 u28 28) u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u71 Z745 71),Z4866,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1791 u43 43),Z5715,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2507,Z6708,Z2507,Z2507⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5221,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),(R Z6060 u88 88),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2815 126),(R Z6949 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4246,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1359,Z5457,Z1359,Z1359⟩,⟨(R u108 Z2177 108),Z6350,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z3048 121),Z7265,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z546,Z4666,Z546,Z546⟩,⟨Z1659,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1659,Z1659⟩,⟨(R u62 Z2365 62),(R Z6524 u88 88),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3319,(R Z7754 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R Z810 u78 78) 80),(R Z5068 u84 84),(R u80 (R Z810 u78 78) 80),(R u80 (R Z810 u78 78) 80)⟩,⟨(R u116 Z1850 116),(R Z5764 u117 117),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6742,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3563⟩⟩,⟨⟨⟨Z161,Z3859,Z161,Z161⟩,⟨Z1121,Z5256,Z1121,Z1121⟩,⟨(R u71 Z2022 71),Z6124,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2868,Z7048,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4379 u29 29) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1388,Z5494,Z1388,Z1388⟩,⟨(R u107 Z2241 107),Z6384,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7503,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u108 Z587 108),Z4774,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1706,Z5632,Z1706,Z1706⟩,⟨Z2425,Z6570,Z2425,Z2425⟩,Z3359⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,Z5830,Z1885,Z1885⟩,⟨(R Z2634 u52 52),(R Z6818 u88 88),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z873 26),(R (R (R Z5114 u29 29) u84 84) u93 93),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1897,(R Z5848 u117 117),Z1897,Z1897⟩,⟨(R u116 Z2643 116),(R Z6834 u88 88),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R Z188 u84 84),Z3864,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1127,Z5263,Z1127,Z1127⟩,⟨Z2041,Z6136,Z2041,Z2041⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7088,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4390 u29 29) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1393,(R (R Z5509 u29 29) u93 93),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6406 u88 88),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u62 Z3191 62),(R Z7517 u88 88),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u108 Z592 108),Z4805,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1726,Z5656,Z1726,Z1726⟩,⟨Z2430,Z6582,Z2430,Z2430⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,(R Z5149 u84 84),Z922,Z922⟩,⟨Z1937,(R Z5986 u88 88),Z1937,Z1937⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6866,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨Z270,Z3895,Z270,Z270⟩,⟨(R u71 Z1172 71),Z5298,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2073 120),(R Z6194 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2950 121),(R Z7134 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R Z4420 u29 29) u93 93),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R Z1577 u29 29),(R (R Z5530 u29 29) u93 93),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2299,Z6440,Z2299,Z2299⟩,⟨(R u126 Z3210 126),Z7598,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4839,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1760,Z5697,Z1760,Z1760⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6642,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,(R Z5182 u84 84),Z973,Z973⟩,⟨Z1968,Z6020,Z1968,Z1968⟩,⟨Z2745,Z6900,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z317 7),(R Z4168 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R Z6254 u28 28),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7227 u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z499,Z4564,Z499,Z499⟩,⟨Z1606,(R (R Z5559 u29 29) u93 93),Z1606,Z1606⟩,⟨Z2345,(R Z6498 u88 88),Z2345,Z2345⟩,⟨(R u126 Z3291 126),(R Z7713 u88 88),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u80 Z790 80),(R Z4890 u117 117),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1818,Z5732,Z1818,Z1818⟩,⟨(R u121 Z2535 121),(R Z6721 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3806,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1080,(R (R Z5227 u29 29) u93 93),Z1080,Z1080⟩,⟨(R u7 Z1995 7),Z6076,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2838,Z6964,Z2838,Z2838⟩⟩,⟨⟨Z334,Z4325,Z334,Z334⟩,⟨Z1368,Z5467,Z1368,Z1368⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6360 u88 88),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u121 Z3059 121),(R Z7310 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z575,Z4691,Z575,Z575⟩,⟨(R u1 Z1674 1),(R (R Z5580 u29 29) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2382 126),(R Z6538 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3326⟩,⟨⟨(R u1 Z823 1),(R Z5091 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1856 116),(R Z5775 u117 117),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2596,Z6757,Z2596,Z2596⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 Z882 26),(R Z5127 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1919,Z5954,Z1919,Z1919⟩,⟨(R u116 Z2647 116),(R Z6842 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z192 u84 84),Z3874,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1135 7),Z5269,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2054 u56 56),Z6151,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2938 57),Z7100,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4396 u29 29) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5515 u29 29) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6412 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3198 126),(R Z7526 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4814 u29 29) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1738,Z5662,Z1738,Z1738⟩,⟨Z2437,Z6602,Z2437,Z2437⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z938,(R (R Z5153 u84 84) u117 117),Z938,Z938⟩,⟨Z1950,(R Z5992 u28 28),Z1950,Z1950⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6885,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z292,(R Z3978 u84 84),Z292,Z292⟩,⟨Z1193,Z5305,Z1193,Z1193⟩,⟨Z2083,Z6204,Z2083,Z2083⟩,⟨(R u121 Z2954 121),Z7146,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4492,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1585,(R (R Z5535 u29 29) u93 93),Z1585,Z1585⟩,⟨Z2308,(R Z6455 u28 28),Z2308,Z2308⟩,⟨Z3231,(R (R Z7633 u28 28) u88 88),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z723 7),Z4847,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1764,(R Z5704 u117 117),Z1764,Z1764⟩,⟨(R u108 (R u80 Z2487 80) 108),Z6656,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1044 u29 29),Z5211,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1973,Z6031,Z1973,Z1973⟩,⟨(R u62 Z2781 62),(R Z6907 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4184 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5433,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2159 u44 44) u58 58),Z6264,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u57 Z3020 57),(R Z7248 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4636 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1633,(R (R Z5564 u29 29) u93 93),Z1633,Z1633⟩,⟨(R u62 Z2351 62),(R Z6506 u88 88),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7742 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u80 Z803 80),(R (R (R Z5059 u29 29) u84 84) u93 93),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1831,Z5742,Z1831,Z1831⟩,⟨(R u121 Z2548 121),Z6731,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1092,(R (R Z5233 u29 29) u93 93),Z1092,Z1092⟩,⟨(R u71 Z2010 71),Z6084,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2849 u56 56),(R Z6994 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),Z4342,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,(R Z5484 u117 117),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6368,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7356 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z580,(R (R (R Z4754 u29 29) u84 84) u93 93),Z580,Z580⟩,⟨(R u65 Z1694 65),Z5596,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2396 u78 78),(R Z6548 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3337⟩,⟨⟨(R u65 Z840 65),(R Z5097 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5782,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2613,Z6772,Z2613,Z2613⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,(R (R Z5134 u84 84) u117 117),Z909,Z909⟩,⟨(R Z1923 u117 117),Z5964,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2655,Z6848,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5273 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2059 120),Z6172,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2942 57),(R (R Z7118 u28 28) u88 88),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4404 u29 29) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5520 u29 29) u93 93),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 Z2283 108),Z6420,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u126 Z3202 126),(R Z7581 u88 88),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4819 u29 29) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1746,Z5680,Z1746,Z1746⟩,⟨Z2441,Z6612,Z2441,Z2441⟩,Z3425⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨Z958,(R Z5166 u84 84),Z958,Z958⟩,⟨Z1955,Z6000,Z1955,Z1955⟩,⟨Z2729,(R Z6890 u88 88),Z2729,Z2729⟩⟩,⟨⟨(R Z297 u78 78),Z4026,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1205 u56 56),Z5312,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2115 121),Z6214,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2958 121),Z7155,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4515,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1597,(R (R Z5541 u29 29) u93 93),Z1597,Z1597⟩,⟨Z2319,Z6468,Z2319,Z2319⟩,⟨Z3254,(R (R Z7689 u28 28) u88 88),Z3254,Z3254⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4862,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1788,Z5711,Z1788,Z1788⟩,⟨(R u108 (R u80 Z2498 80) 108),Z6678,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1070 u93 93),Z5216,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1977,Z6052,Z1977,Z1977⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6918,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4200 u29 29) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1352,Z5448,Z1352,Z1352⟩,⟨(R u108 Z2164 108),Z6276,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3033 57),(R Z7252 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4654,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u80 Z1642 80),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u62 Z2360 62),(R Z6514 u88 88),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3306 126),(R Z7749 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R Z807 u78 78) 80),(R Z5065 u84 84),(R u80 (R Z807 u78 78) 80),(R u80 (R Z807 u78 78) 80)⟩,⟨(R u116 Z1847 116),Z5752,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2579,(R Z6738 u28 28),Z2579,Z2579⟩,Z3547⟩⟩,⟨⟨⟨Z158,Z3835,Z158,Z158⟩,⟨Z1110,Z5251,Z1110,Z1110⟩,⟨(R u71 Z2018 71),Z6108,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2858 120),(R Z7043 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4372 u29 29) u93 93),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1379,Z5489,Z1379,Z1379⟩,⟨(R u107 Z2230 107),Z6378,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7494,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u80 Z584 80),(R (R Z4764 u84 84) u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u65 Z1701 65),(R Z5613 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2411,(R Z6560 u28 28),Z2411,Z2411⟩,Z3353⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5817,Z1871,Z1871⟩,⟨Z2631,(R Z6808 u28 28),Z2631,Z2631⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5141 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1928,Z5978,Z1928,Z1928⟩,⟨Z2665,Z6858,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z5286,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2068 120),Z6184,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2946 57),(R Z7129 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4415 u29 29) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1560,(R (R Z5525 u29 29) u93 93),Z1560,Z1560⟩,⟨(R u108 Z2287 108),Z6428,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u126 Z3206 126),(R Z7591 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R Z4824 u29 29) u93 93),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1756,Z5688,Z1756,Z1756⟩,⟨Z2451,Z6628,Z2451,Z2451⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3755,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R Z5172 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1961,Z6008,Z1961,Z1961⟩,⟨Z2740,Z6894,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4135 u29 29) u84 84) u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1235,(R (R Z5421 u29 29) u93 93),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6240,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2962 121),(R Z7204 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4530,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1602 u93 93),(R (R Z5546 u29 29) u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2334,Z6492,Z2334,Z2334⟩,⟨Z3259,(R (R Z7696 u28 28) u88 88),Z3259,Z3259⟩⟩,⟨⟨(R u71 Z746 71),Z4867,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1799 107),Z5716,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u57 Z2509 57),Z6713,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5222 u29 29) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),(R Z6064 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2816 126),Z6950,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4248,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1360,Z5458,Z1360,Z1360⟩,⟨Z2187,Z6352,Z2187,Z2187⟩,⟨(R u121 Z3055 121),Z7266,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z548,Z4668,Z548,Z548⟩,⟨(R u1 Z1663 1),(R (R Z5575 u29 29) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6530 u88 88),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3321,(R Z7762 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z811,(R (R Z5069 u84 84) u117 117),Z811,Z811⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5766,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2585 u58 58),Z6743,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3564⟩⟩,⟨⟨⟨Z162,Z3860,Z162,Z162⟩,⟨(R Z1123 u88 88),Z5257,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u71 Z2023 71),(R Z6130 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2869,Z7082,Z2869,Z2869⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4380 u29 29) u93 93),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1389,(R Z5495 u117 117),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6392,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7512 u28 28) u88 88),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u108 Z588 108),Z4778,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1712,Z5636,Z1712,Z1712⟩,⟨(R Z2426 u43 43),Z6572,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3372⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,Z5831,Z1888,Z1888⟩,⟨(R Z2635 u52 52),(R Z6819 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z875 26),(R Z5121 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1898,(R Z5858 u117 117),Z1898,Z1898⟩,⟨(R u116 Z2644 116),(R Z6839 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z189,Z3866,Z189,Z189⟩,⟨(R Z1128 u88 88),(R Z5264 u117 117),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2048,Z6138,Z2048,Z2048⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7090,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4391 u29 29) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1426,(R (R Z5511 u29 29) u93 93),Z1426,Z1426⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6408 u88 88),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7522 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z599,Z4806,Z599,Z599⟩,⟨Z1729,Z5657,Z1729,Z1729⟩,⟨(R u107 Z2433 107),Z6584,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3703,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R Z5150 u84 84),Z926,Z926⟩,⟨Z1940,(R Z5988 u88 88),Z1940,Z1940⟩,⟨(R u116 Z2700 116),Z6869,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z285,(R Z3903 u84 84),Z285,Z285⟩,⟨(R u71 Z1174 71),(R Z5299 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2075 120),(R Z6196 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2951 121),(R Z7136 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4470,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1578,(R (R Z5531 u29 29) u93 93),Z1578,Z1578⟩,⟨Z2300,Z6448,Z2300,Z2300⟩,⟨Z3211,Z7612,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z719 7),Z4841,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,Z5700,Z1761,Z1761⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),Z6644,(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,(R Z5185 u84 84),Z976,Z976⟩,⟨Z1969,Z6026,Z1969,Z1969⟩,⟨Z2772,Z6903,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z318 71),(R Z4171 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R (R Z5429 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2141,(R Z6256 u28 28),Z2141,Z2141⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7228 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z514,Z4570,Z514,Z514⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5560 u29 29) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2346,(R Z6500 u88 88),Z2346,Z2346⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7715 u88 88),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u80 Z791 80),Z4896,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1819,Z5736,Z1819,Z1819⟩,⟨(R u121 Z2541 121),Z6723,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3818,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R Z5228 u29 29) u93 93),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6078,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2839,(R Z6972 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z335 7),Z4327,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,Z5468,Z1369,Z1369⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6362 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7322 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u80 Z577 80),Z4702,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u1 Z1675 1),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2386 126),(R Z6542 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3328⟩,⟨⟨(R u1 Z825 1),(R Z5092 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5777,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2598 116),Z6759,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3656,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z884 26),(R Z5128 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1920 u117 117),Z5956,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2648 116),(R Z6843 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R u7 Z1137 7),Z5270,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u56 56),Z6152,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2939 57),Z7102,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4399 u29 29) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1443 u90 90),(R (R Z5516 u29 29) u93 93),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6414,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 Z3199 126),(R Z7530 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4815 u29 29) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1741,(R Z5668 u117 117),Z1741,Z1741⟩,⟨(R u107 Z2438 107),Z6604,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R Z5155 u84 84),Z940,Z940⟩,⟨Z1951,Z5994,Z1951,Z1951⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6887,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R Z294 u78 78),Z4006,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1194,Z5306,Z1194,Z1194⟩,⟨(R u57 Z2089 57),Z6208,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z7147,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4506,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1586,(R (R Z5536 u29 29) u93 93),Z1586,Z1586⟩,⟨Z2310,(R Z6456 u28 28),Z2310,Z2310⟩,⟨(R Z3232 u64 64),(R Z7644 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4848,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,Z5707,Z1765,Z1765⟩,⟨(R u80 Z2489 80),Z6664,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,Z5212,Z1046,Z1046⟩,⟨Z1974,Z6032,Z1974,Z1974⟩,⟨(R u62 Z2789 62),Z6909,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4187 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5439 u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6268,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u57 Z3022 57),(R Z7249 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4645,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u80 Z1635 80),(R (R Z5565 u29 29) u93 93),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u62 Z2354 62),(R Z6508 u88 88),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3303 126),(R Z7743 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 Z804 80),(R Z5060 u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5743 u117 117),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2556 u117 117),Z6734,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1095,(R (R Z5234 u29 29) u93 93),Z1095,Z1095⟩,⟨(R u71 Z2012 71),Z6092,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2850 u56 56),(R Z6995 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4347,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,Z5486,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6370,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7357 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4757 u84 84),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u65 Z1695 65),Z5597,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,(R Z6550 u28 28),Z2401,Z2401⟩,Z3341⟩,⟨⟨(R u65 Z843 65),(R (R Z5098 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1862 108),(R Z5784 u117 117),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2626,Z6794,Z2626,Z2626⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5136 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,Z5968,Z1924,Z1924⟩,⟨Z2656,Z6849,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5275,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2062 120),Z6178,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2943 57),(R Z7121 u88 88),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4406 u29 29) u93 93) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1541 126),(R (R Z5521 u29 29) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2284 108),Z6422,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u126 Z3203 126),(R Z7588 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4820 u29 29) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1750,Z5685,Z1750,Z1750⟩,⟨Z2443,Z6618,Z2443,Z2443⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,(R (R Z5168 u84 84) u117 117),Z961,Z961⟩,⟨Z1956,Z6002,Z1956,Z1956⟩,⟨Z2732,(R Z6891 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R Z298 u78 78),Z4042,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1206 u56 56),(R (R Z5418 u29 29) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2117 121),Z6216,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2959 121),Z7158,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4516,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1598,(R (R Z5543 u29 29) u93 93),Z1598,Z1598⟩,⟨Z2325,Z6472,Z2325,Z2325⟩,⟨Z3256,(R (R Z7690 u28 28) u88 88),Z3256,Z3256⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4863,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1789 u43 43),Z5712,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u108 (R u80 Z2499 80) 108),Z6680,(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u117 117),(R Z5218 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),Z6056,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6920,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4212,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1353,Z5454,Z1353,Z1353⟩,⟨(R u108 Z2173 108),Z6284,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u121 Z3045 121),(R Z7254 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4658 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u80 Z1644 80),(R (R Z5570 u29 29) u93 93),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u62 Z2362 62),(R Z6516 u88 88),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3317,(R Z7751 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R Z808 u78 78) 80),(R Z5066 u84 84),(R u80 (R Z808 u78 78) 80),(R u80 (R Z808 u78 78) 80)⟩,⟨Z1848,Z5761,Z1848,Z1848⟩,⟨(R (R Z2581 u52 52) u58 58),Z6740,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3550⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,⟨Z1112,Z5252,Z1112,Z1112⟩,⟨(R u71 Z2019 71),Z6114,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2859 120),Z7045,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4374 u29 29) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1384,Z5492,Z1384,Z1384⟩,⟨(R u107 Z2233 107),Z6380,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3124,(R Z7501 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u108 (R u80 Z585 80) 108),(R (R Z4770 u29 29) u93 93),(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨(R u65 Z1703 65),Z5616,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2415,(R Z6566 u28 28),Z2415,Z2415⟩,Z3355⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1873,Z5821,Z1873,Z1873⟩,⟨Z2632,Z6810,Z2632,Z2632⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z915 u90 90),(R Z5142 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1931,Z5980,Z1931,Z1931⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6860,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5288 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2070 120),Z6188,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2947 57),(R Z7130 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4416 u29 29) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1562,(R (R Z5526 u29 29) u93 93),Z1562,Z1562⟩,⟨(R u108 Z2294 108),Z6430,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R u126 Z3207 126),(R Z7592 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z4825 u29 29) u93 93),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1757,Z5692,Z1757,Z1757⟩,⟨Z2454,Z6632,Z2454,Z2454⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R (R Z5174 u84 84) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1962,Z6010,Z1962,Z1962⟩,⟨Z2741,Z6895,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4136 u29 29) u84 84) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5423 u29 29) u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6244,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2963 121),(R Z7205 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4540 u117 117),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1603 u93 93),(R (R (R Z5547 u29 29) u93 93) u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2336,(R (R Z6494 u28 28) u88 88),Z2336,Z2336⟩,⟨Z3260,(R Z7698 u88 88),Z3260,Z3260⟩⟩,⟨⟨(R u71 Z748 71),Z4877,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1805 107),Z5725,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2512 57),Z6717,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3503⟩⟩,⟨⟨⟨Z87,Z3801,Z87,Z87⟩,⟨Z1076,(R (R Z5223 u29 29) u93 93),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z6068,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2818 126),Z6953,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4250,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1361,(R Z5460 u117 117),Z1361,Z1361⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6354,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7267,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4670,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u1 Z1666 1),(R (R Z5576 u29 29) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6532 u88 88),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3322,Z7769,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z814 1),(R Z5071 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1853 108),Z5768,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6745,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3566⟩⟩,⟨⟨⟨Z163,Z3861,Z163,Z163⟩,⟨(R Z1124 u88 88),Z5258,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2030,(R Z6131 u28 28),Z2030,Z2030⟩,⟨(R Z2877 u117 117),Z7083,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z387,(R (R Z4381 u29 29) u93 93),Z387,Z387⟩,⟨Z1390,Z5498,Z1390,Z1390⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6400,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7513 u88 88),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u80 Z589 80),(R Z4780 u117 117),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1715,(R Z5648 u117 117),Z1715,Z1715⟩,⟨(R Z2427 u43 43),Z6574,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3373⟩,⟨⟨Z859,(R (R (R Z5110 u29 29) u84 84) u93 93),Z859,Z859⟩,⟨Z1893,(R Z5833 u117 117),Z1893,Z1893⟩,⟨(R Z2637 u52 52),(R (R Z6829 u28 28) u88 88),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36539 ok36539)
