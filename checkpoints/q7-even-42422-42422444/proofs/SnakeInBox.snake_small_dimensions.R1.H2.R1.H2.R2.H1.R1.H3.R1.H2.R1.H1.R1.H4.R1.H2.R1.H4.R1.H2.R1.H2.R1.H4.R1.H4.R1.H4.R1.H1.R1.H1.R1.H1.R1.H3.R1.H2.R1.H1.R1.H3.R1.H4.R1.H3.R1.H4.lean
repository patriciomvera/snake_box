import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s29984 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112156226453515) (lf 90117) (lf 90117)) (node (lf 783720904639398026) (lf 1117009263874179112) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 1103489670777962516) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 8191327228716233981974) (lf 3195149) (lf 3195149))) (node (node (lf 9740061028098951421958) (lf 126454307012632) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1466515) (lf 1035953270164340836) (lf 1466515) (lf 1466515)) (node (lf 1008927826794610844) (lf 1103496270666399806) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3162443) (lf 8191264192615101841456) (lf 3162443) (lf 3162443))) (node (node (lf 10403094675) (lf 1026943867054456856) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 12885770330) (lf 1613893) (lf 1613893)) (node (lf 1612349146651181094) (lf 8191246156226359771144) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3375481)) (node (node (lf 12886179984) (lf 116558702395476) (lf 12886179984) (lf 12886179984)) (node (lf 121510062301387) (lf 1035951066443415642) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177937) (lf 7305649324896429572116) (lf 16175177937) (lf 16175177937)) (lf 12885229575))) (node (node (node (lf 1597573) (lf 1117009265149542484) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1080990361923141672) (lf 1433647) (lf 1433647)) (node (lf 1531272257522516036) (lf 1103473179177041956) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3522841) (lf 855785095276511268) (lf 3522841) (lf 3522841))) (node (node (lf 112710479093893) (lf 12886310936) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802102669479) (lf 1080969475899916342) (lf 135802102669479) (lf 135802102669479)) (node (lf 15034212558) (lf 1103512764549021776) (lf 15034212558) (lf 15034212558)) (node (lf 3490133) (lf 999910180299456586) (lf 3490133) (lf 3490133))) (node (node (lf 10182981044251920580612) (lf 12886179880) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15369674949) (lf 1117024661869101168) (lf 15369674949) (lf 15369674949)) (node (lf 16712081639) (lf 7010429357724455305228) (lf 16712081639) (lf 16712081639)) (lf 100064618266635)) (node (node (lf 15235080355) (lf 1080989265364385892) (lf 15235080355) (lf 15235080355)) (node (lf 8707854109071898083468) (lf 9150612004428334268512) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859763) (lf 882806691967041556) (lf 1859763) (lf 1859763)) (lf 131950455947304))) (node (node (node (lf 4630585349) (lf 123154362876000) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 116561118855252) (lf 12819226795) (lf 12819226795)) (node (lf 6375923735) (lf 1103490771497566246) (lf 6375923735) (lf 6375923735)) (node (lf 3162411) (lf 7969786164642314584102) (lf 3162411) (lf 3162411))) (node (node (lf 81605370723245044590002182) (lf 1035927976698888216) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12752142506) (lf 1026920777310224438) (lf 12752142506) (lf 12752142506)) (node (lf 15101272273) (lf 8191020976244990836744) (lf 15101272273) (lf 15101272273)) (lf 3473761)) (node (node (lf 100065692762246) (lf 125355869569124) (lf 100065692762246) (lf 100065692762246)) (node (lf 1777863) (lf 9150593979034708475980) (lf 1777863) (lf 1777863)) (node (lf 16175177933) (lf 8191093036038052151308) (lf 16175177933) (lf 16175177933)) (lf 125353386082328)) (node (node (lf 125355869642884) (lf 11543593000) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198023) (lf 1117024657037197418) (lf 13893198023) (lf 13893198023)) (node (lf 16711884985) (lf 7010456384819777716246) (lf 16711884985) (lf 16711884985)) (lf 131952938975243))) (node (node (node (lf 1105927) (lf 1117019160485757030) (lf 1105927) (lf 1105927)) (node (lf 106114751766673) (lf 1026937274816561236) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711885013) (lf 1103490772168654896) (lf 16711885013) (lf 16711885013)) (node (lf 3424567) (lf 8191327237512327004198) (lf 3424567) (lf 3424567))) (node (node (lf 5435957257) (lf 112157300195352) (lf 5435957257) (lf 5435957257)) (node (lf 106115624272048) (lf 112163071672396) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007331) (lf 7453250292487068925960) (lf 15504007331) (lf 15504007331)) (lf 3457387)) (node (node (lf 14832345243) (lf 12886179930) (lf 14832345243) (lf 14832345243)) (node (lf 99740291179273090748661770) (lf 8412724220483030745172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927759) (lf 8191264172823892541452) (lf 7449927759) (lf 7449927759)) (lf 11544002571)) (node (node (lf 1035923583015338118) (lf 12885770280) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448525) (lf 1103512759717183496) (lf 14027448525) (lf 14027448525)) (node (lf 3252619) (lf 855785094336987158) (lf 3252619) (lf 3252619)) (lf 12886007898)))) (node (node (node (node (lf 548871) (lf 112157300195339) (lf 548871) (lf 548871)) (node (lf 95119232770189) (lf 131948912263208) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 1103472078725873686) (lf 5704933395) (lf 5704933395)) (node (lf 3211535) (lf 7969786158045244817434) (lf 3211535) (lf 3211535))) (node (node (lf 352267) (lf 11543052312) (lf 352267) (lf 352267)) (node (lf 169328146415636) (lf 1080990365949755494) (lf 169328146415636) (lf 169328146415636)) (node (lf 6510338127) (lf 1103496271069052996) (lf 6510338127) (lf 6510338127)) (node (lf 3375437) (lf 8191327243009885143088) (lf 3375437) (lf 3375437))) (node (node (lf 12013723795) (lf 1117015860944044056) (lf 12013723795) (lf 12013723795)) (node (lf 46734412128261) (lf 1035951072483262560) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911015) (lf 7969930263337716285448) (lf 16040911015) (lf 16040911015)) (lf 3473785)) (node (node (lf 15033958544) (lf 125354795368538) (lf 15033958544) (lf 15033958544)) (node (lf 112713566560397) (lf 125351439925338) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 6494001592850987663380) (lf 811091) (lf 811091)) (lf 112159246352424))) (node (node (node (lf 1597575) (lf 9060565082) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 1117024657037197352) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 1103486373316771876) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277083) (lf 999900283352629284) (lf 3277083) (lf 3277083))) (node (node (lf 7526974222789667537028) (lf 123156845821976) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653869361651925142) (lf 8412634131997808754742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457315920) (lf 5460866824533992112136) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424599) (lf 1071975470918910040) (lf 3424599) (lf 3424599))) (node (node (lf 954848892909928580) (lf 123155772080168) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 117111747289221) (lf 954875278302806092) (lf 117111747289221) (lf 117111747289221)) (node (lf 1974501) (lf 7674512144379207122956) (lf 1974501) (lf 1974501)) (lf 9060024344)) (node (node (lf 1351717) (lf 1117019161895043174) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 1080987063388291168) (lf 6376005711) (lf 6376005711)) (node (lf 2007269) (lf 999900282278887444) (lf 2007269) (lf 2007269)) (lf 112161729380363))) (node (node (node (lf 4630683653) (lf 1117015861950873696) (lf 4630683653) (lf 4630683653)) (node (lf 16040583343) (lf 126456723505254) (lf 16040583343) (lf 16040583343)) (node (lf 6510288981) (lf 1103503965637296166) (lf 6510288981) (lf 6510288981)) (node (lf 3326251) (lf 909828290939273254) (lf 3326251) (lf 3326251))) (node (node (lf 1695889) (lf 12885639192) (lf 1695889) (lf 1695889)) (node (lf 1564735) (lf 8486511180285328752694) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 6493929528659879837704) (lf 7181475939) (lf 7181475939)) (lf 3391845)) (node (node (lf 48929945346069) (lf 136350985846904) (lf 48929945346069) (lf 48929945346069)) (node (lf 1777861) (lf 1035940071595622476) (lf 1777861) (lf 1777861)) (node (lf 15906480301) (lf 828759097855049740) (lf 15906480301) (lf 15906480301)) (lf 9060565016)) (node (node (lf 56628003282983) (lf 918834384642424872) (lf 56628003282983) (lf 56628003282983)) (node (lf 16040714439) (lf 1103472077786349576) (lf 16040714439) (lf 16040714439)) (node (lf 1941725) (lf 6493992586751244533782) (lf 1941725) (lf 1941725)) (lf 954863182198259723))) (node (node (node (lf 581639) (lf 131948912394251) (lf 581639) (lf 581639)) (node (lf 864788446912544912) (lf 1117009267364134996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 50033349713947) (lf 1103503966308384816) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309887) (lf 7969786166841337839658) (lf 3309887) (lf 3309887))) (node (node (lf 11879456909) (lf 1008922871206674456) (lf 11879456909) (lf 11879456909)) (node (lf 5033746499) (lf 1080976073640771660) (lf 5033746499) (lf 5033746499)) (node (lf 195719848542244) (lf 7969786148149640167432) (lf 195719848542244) (lf 195719848542244)) (lf 3342703)) (node (node (lf 14832345229) (lf 12886179946) (lf 14832345229) (lf 14832345229)) (node (lf 113263389532298) (lf 9150593983432754987092) (lf 113263389532298) (lf 113263389532298)) (node (lf 1080995317645164718) (lf 6051207677487115059220) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 112160656121932)) (node (node (lf 26940786663461) (lf 1008918473160097832) (lf 26940786663461) (lf 26940786663461)) (node (lf 16174948559) (lf 1103478675124649996) (lf 16174948559) (lf 16174948559)) (node (lf 3350935) (lf 972878684648833046) (lf 3350935) (lf 3350935)) (lf 125357211574372)))) (node (node (node (node (lf 286739) (lf 1008922874092453972) (lf 286739) (lf 286739)) (node (lf 130304007577765) (lf 123152416636968) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916739) (lf 1103486372377247766) (lf 14295916739) (lf 14295916739)) (node (lf 3326223) (lf 828753601907441700) (lf 3326223) (lf 3326223))) (node (node (lf 1400971) (lf 6040125464) (lf 1400971) (lf 1400971)) (node (lf 1396149973036711958) (lf 1117024660526923888) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 6510338079) (lf 1103496271203270726) (lf 6510338079) (lf 6510338079)) (node (lf 3178833) (lf 936856486981271620) (lf 3178833) (lf 3178833))) (node (node (lf 7748434236364146507923) (lf 1117018059967332376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11953940561512599404548) (lf 125357211336804) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 127008828350631) (lf 8781650052977196253192) (lf 127008828350631) (lf 127008828350631)) (lf 3416479)) (node (node (lf 2886000675) (lf 136349911810138) (lf 2886000675) (lf 2886000675)) (node (lf 121510062301325) (lf 1080990361923141722) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023669) (lf 7674593213570546450452) (lf 2023669) (lf 2023669)) (lf 116553870016523))) (node (node (node (lf 1335443) (lf 136347495645195) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 100067101589558) (lf 4228243495) (lf 4228243495)) (node (lf 9002984002601856041108) (lf 1103496268921569316) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162407) (lf 8191264186018032074788) (lf 3162407) (lf 3162407))) (node (node (lf 253969) (lf 131952938975256) (lf 253969) (lf 253969)) (node (lf 136902151184567) (lf 9150503894947532996662) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025212121) (lf 7969624018563054534664) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391835) (lf 8781560015069509140550) (lf 3391835) (lf 3391835))) (node (node (lf 116558702747780) (lf 131951865233448) (lf 116558702747780) (lf 116558702747780)) (node (lf 6912794691) (lf 1026932871938129996) (lf 6912794691) (lf 6912794691)) (node (lf 61030076801099) (lf 828744804203675660) (lf 61030076801099) (lf 61030076801099)) (lf 12885098503)) (node (node (lf 6778298373) (lf 100067101294632) (lf 6778298373) (lf 6778298373)) (node (lf 7449731147) (lf 8855473108646722584676) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 8781532965983954173972) (lf 16577781943) (lf 16577781943)) (lf 11543461899))) (node (node (node (lf 11074084997) (lf 1035953265466703883) (lf 11074084997) (lf 11074084997)) (node (lf 62125695639569) (lf 954875282731991116) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510288921) (lf 1103489672254357546) (lf 6510288921) (lf 6510288921)) (node (lf 3309873) (lf 1071957877524906022) (lf 3309873) (lf 3309873))) (node (node (lf 1695879) (lf 12885770264) (lf 1695879) (lf 1695879)) (node (lf 12953575607) (lf 8486529194683838267446) (lf 12953575607) (lf 12953575607)) (node (lf 6913024067) (lf 8781325793804024987656) (lf 6913024067) (lf 6913024067)) (lf 3539301)) (node (node (lf 1261056275853262868) (lf 1008906382558887990) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 14564335753) (lf 1117004865827848268) (lf 14564335753) (lf 14564335753)) (node (lf 7584211051) (lf 8781442889593360089100) (lf 7584211051) (lf 7584211051)) (lf 131950724382744)) (node (node (lf 88858040197222780681601030) (lf 100062672109608) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750412365) (lf 134702523547656) (lf 53331750412365) (lf 53331750412365)) (node (lf 25636487230) (lf 6494001593950499291158) (lf 25636487230) (lf 25636487230)) (lf 1008906378532012043))) (node (node (node (lf 1630343) (lf 10469310488) (lf 1630343) (lf 1630343)) (node (lf 1080969475564863632) (lf 11543593050) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1558295504352788506) (lf 134703463465030) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195205) (lf 936849889374634032) (lf 3195205) (lf 3195205))) (node (node (lf 1712273) (lf 1080980466318344216) (lf 1712273) (lf 1712273)) (node (lf 13624713411) (lf 1026937276158738516) (lf 13624713411) (lf 13624713411)) (node (lf 15906676901) (lf 936849886690279432) (lf 15906676901) (lf 15906676901)) (lf 3457393)) (node (node (lf 6375596059) (lf 1026932875696308300) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921925) (lf 9150611997831264501844) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 7674521155976508391444) (lf 1974385) (lf 1974385)) (lf 125354795368459)) (node (node (lf 1333091880732508196) (lf 1080976068271767592) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14027432081) (lf 1103492968776024076) (lf 14027432081) (lf 14027432081)) (node (lf 3383707) (lf 7969849206241004863510) (lf 3383707) (lf 3383707)) (lf 12886007914)))) (node (node (node (node (lf 1106053) (lf 116555346771975) (lf 1106053) (lf 1106053)) (node (lf 1062946280693907620) (lf 125351439925288) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972369477) (lf 1103500666028621846) (lf 48933972369477) (lf 48933972369477)) (node (lf 3277079) (lf 7453250307880231714852) (lf 3277079) (lf 3277079))) (node (node (lf 9887797105876965343236) (lf 7113867288) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101717107957911) (lf 1008911881861857334) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 1103496271471706186) (lf 778319) (lf 778319)) (node (lf 3375445) (lf 972886383511928902) (lf 3375445) (lf 3375445))) (node (node (lf 5704425491) (lf 136347495776280) (lf 5704425491) (lf 5704425491)) (node (lf 117111747289283) (lf 1080990367291932774) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 6124985642184786214924) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441023)) (node (node (lf 12013838499) (lf 1080987066341130336) (lf 12013838499) (lf 12013838499)) (node (lf 8117504253868195217548) (lf 1117024657037197402) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023651) (lf 828759098391920660) (lf 2023651) (lf 2023651)) (lf 126452897726504))) (node (node (node (lf 1089541) (lf 1035951066443415559) (lf 1089541) (lf 1089541)) (node (lf 11879702695) (lf 100067101720630) (lf 11879702695) (lf 11879702695)) (node (lf 6376071239) (lf 1103475378334548006) (lf 6376071239) (lf 6376071239)) (node (lf 3326247) (lf 8781623046772594769956) (lf 3326247) (lf 3326247))) (node (node (lf 385031) (lf 954863182198259736) (lf 385031) (lf 385031)) (node (lf 136352328261814) (lf 8486457137089800208438) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321433) (lf 6493920521460625080328) (lf 15101321433) (lf 15101321433)) (node (lf 3318163) (lf 8781650087062056714310) (lf 3318163) (lf 3318163))) (node (node (lf 2080579607) (lf 112161730035788) (lf 2080579607) (lf 2080579607)) (node (lf 14564253893) (lf 8412724216084984234060) (lf 14564253893) (lf 14564253893)) (node (lf 1630363545429098538) (lf 7969669056758351577100) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 116557292929048)) (node (node (lf 94569074278532) (lf 11543461928) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027448523) (lf 9150666049822886068324) (lf 14027448523) (lf 14027448523)) (node (lf 3080313) (lf 7969930269934786052116) (lf 3080313) (lf 3080313)) (lf 125355869397092))) (node (node (node (lf 13221601413) (lf 1117018061242564708) (lf 13221601413) (lf 13221601413)) (node (lf 11216124826914795094032) (lf 1080976072298594380) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426865689) (lf 1103512761998884906) (lf 66526426865689) (lf 66526426865689)) (node (lf 3473717) (lf 8191264187117543702566) (lf 3473717) (lf 3473717))) (node (node (lf 1140957193) (lf 112156226453528) (lf 1140957193) (lf 1140957193)) (node (lf 106115691389105) (lf 8855473083357955145782) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 8191093033839028895752) (lf 15504023779) (lf 15504023779)) (lf 3457383)) (node (node (lf 10537361555) (lf 1080963976596946998) (lf 10537361555) (lf 10537361555)) (node (lf 1663051) (lf 1035944469373599828) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 999900281742016524) (lf 7584210991) (lf 7584210991)) (lf 10469310471)) (node (node (lf 88859811120685952352403462) (lf 12885639208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192721) (lf 1103492968507588616) (lf 62128917192721) (lf 62128917192721)) (node (lf 3162371) (lf 7969759134248457289750) (lf 3162371) (lf 3162371)) (lf 1116992772206690358))) (node (node (node (lf 79790579942186610048679940) (lf 116558702215192) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1499315) (lf 1035951071141085280) (lf 1499315) (lf 1499315)) (node (lf 15101304989) (lf 134705074077790) (lf 15101304989) (lf 15101304989)) (node (lf 3211591) (lf 7969849220534656024624) (lf 3211591) (lf 3211591))) (node (node (lf 1812111379) (lf 126450683035672) (lf 1812111379) (lf 1812111379)) (node (lf 14161600707) (lf 1117009268706312276) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365639) (lf 7453367386077380771848) (lf 61029808365639) (lf 61029808365639)) (lf 3391859)) (node (node (lf 12953297041) (lf 116558702264404) (lf 12953297041) (lf 12953297041)) (node (lf 1495239061920104460) (lf 1080980466318524500) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 202317723467824) (lf 6125012668180596998164) (lf 202317723467824) (lf 202317723467824)) (lf 11543052299)) (node (node (lf 10994736874783047434250) (lf 1026937269984591912) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16175079633) (lf 1103472078591655956) (lf 16175079633) (lf 16175079633)) (node (lf 3260681) (lf 8191246163922941165590) (lf 3260681) (lf 3260681)) (lf 136352327852152))))) (node (node (node (node (node (lf 155653) (lf 1008918473160097803) (lf 155653) (lf 155653)) (node (lf 97318390292645) (lf 123151745499176) (lf 97318390292645) (lf 97318390292645)) (node (lf 696403) (lf 1103490770289606676) (lf 696403) (lf 696403)) (node (lf 3244301) (lf 8781623039076013375510) (lf 3244301) (lf 3244301))) (node (node (lf 79174032212100) (lf 10469851160) (lf 79174032212100) (lf 79174032212100)) (node (lf 417829) (lf 1080989266438127716) (lf 417829) (lf 417829)) (node (lf 1826911) (lf 1103500668712976446) (lf 1826911) (lf 1826911)) (node (lf 3195211) (lf 8781560002974881234992) (lf 3195211) (lf 3195211))) (node (node (lf 12013707411) (lf 1035951066443415576) (lf 12013707411) (lf 12013707411)) (node (lf 55530505150531) (lf 131954281152602) (lf 55530505150531) (lf 55530505150531)) (node (lf 1612345298024710182) (lf 8781541966586139164680) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3408249)) (node (node (lf 15033663632) (lf 1080980469271363668) (lf 15033663632) (lf 15033663632)) (node (lf 130306155323595) (lf 123152416637018) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177905) (lf 7453223277486374420500) (lf 16175177905) (lf 16175177905)) (lf 12886007848))) (node (node (node (lf 1138823) (lf 123151745499147) (lf 1138823) (lf 1138823)) (node (lf 3288719403) (lf 1117019159478976552) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522515988) (lf 1103475378200330276) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162395) (lf 891813892295540772) (lf 3162395) (lf 3162395))) (node (node (lf 112711552835717) (lf 112161729380376) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015642742935) (lf 7822338321638029361206) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827022) (lf 1103503968992739416) (lf 1827022) (lf 1827022)) (node (lf 3539285) (lf 972891881070067792) (lf 3539285) (lf 3539285))) (node (node (lf 117108525670547) (lf 112160655638568) (lf 117108525670547) (lf 117108525670547)) (node (lf 14295801989) (lf 8265096220299510841420) (lf 14295801989) (lf 14295801989)) (node (lf 1974503) (lf 7231790286609372577804) (lf 1974503) (lf 1974503)) (lf 136348502523915)) (node (node (lf 12013887651) (lf 1117018062383415396) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 1035951066711900256) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 891813891221798932) (lf 1728691) (lf 1728691)) (lf 136348502523944))) (node (node (node (lf 1409392645) (lf 123152416636939) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 12886311002) (lf 16040452267) (lf 16040452267)) (node (lf 1540282755513466950) (lf 1103492970520854566) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3195179) (lf 855785095410728998) (lf 3195179) (lf 3195179))) (node (node (lf 1187979) (lf 1080963973643681816) (lf 1187979) (lf 1187979)) (node (lf 12752142490) (lf 1080963973643976758) (lf 12752142490) (lf 12752142490)) (node (lf 1013431976714764496) (lf 8781316786604770230280) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490145)) (node (node (lf 10134634630) (lf 126455381196902) (lf 10134634630) (lf 10134634630)) (node (lf 14564253833) (lf 1026932872340865100) (lf 14564253833) (lf 14564253833)) (node (lf 16175177901) (lf 828753600296828940) (lf 16175177901) (lf 16175177901)) (lf 125351036649483)) (node (node (lf 30239321546787) (lf 131952938975272) (lf 30239321546787) (lf 30239321546787)) (node (lf 14966972619) (lf 1103458883646619656) (lf 14966972619) (lf 14966972619)) (node (lf 1121531563521802424) (lf 7969687076654419230742) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 105565331185718))) (node (node (node (lf 73735) (lf 1117019159478976523) (lf 73735) (lf 73735)) (node (lf 132504104607917) (lf 1035944474071318612) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950553) (lf 1103492971191943216) (lf 16711950553) (lf 16711950553)) (node (lf 3522871) (lf 8781623047872106397734) (lf 3522871) (lf 3522871))) (node (node (lf 5436219409) (lf 1080976068271767576) (lf 5436219409) (lf 5436219409)) (node (lf 1597507) (lf 1026932878112227404) (lf 1597507) (lf 1597507)) (node (lf 1035953273856082082) (lf 7969759126551875895304) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3506539)) (node (node (lf 86322065875085) (lf 123158188490848) (lf 86322065875085) (lf 86322065875085)) (node (lf 113813212455107) (lf 8486511196778003169364) (lf 113813212455107) (lf 113813212455107)) (node (lf 110620845065368920025317422) (lf 8781559983183671934988) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 100066028216374)) (node (node (lf 1035927981061849222) (lf 131954281152552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123709085573325) (lf 1103463281961631756) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260675) (lf 882806692101259286) (lf 3260675) (lf 3260675)) (lf 12885639179)))) (node (node (node (node (lf 155659) (lf 116554273030155) (lf 155659) (lf 155659)) (node (lf 130303739125925) (lf 136347495645224) (lf 130303739125925) (lf 130303739125925)) (node (lf 745555) (lf 1103473178237517846) (lf 745555) (lf 745555)) (node (lf 3244303) (lf 882806692369694746) (lf 3244303) (lf 3244303))) (node (node (lf 614411) (lf 12885229592) (lf 614411) (lf 614411)) (node (lf 1499191) (lf 1117019162968784998) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 1103500669115629636) (lf 794719) (lf 794719)) (node (lf 3391821) (lf 891817192172601406) (lf 3391821) (lf 3391821))) (node (node (lf 14161207443) (lf 1035953265466703896) (lf 14161207443) (lf 14161207443)) (node (lf 55530505150469) (lf 123158188081248) (lf 55530505150469) (lf 55530505150469)) (node (lf 16577781927) (lf 8191291192222633558024) (lf 16577781927) (lf 16577781927)) (lf 3506553)) (node (node (lf 1335331) (lf 126454307012698) (lf 1335331) (lf 1335331)) (node (lf 121509793849485) (lf 1080989262411497562) (lf 121509793849485) (lf 121509793849485)) (node (lf 811059) (lf 828753600833699860) (lf 811059) (lf 811059)) (lf 112155286634507))) (node (node (node (lf 1204363) (lf 7114276875) (lf 1204363) (lf 1204363)) (node (lf 3154468903) (lf 105565331488822) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237781) (lf 1103489671851704356) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326235) (lf 1071957877390688292) (lf 3326235) (lf 3326235))) (node (node (lf 7527046280383705464964) (lf 125355869110296) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076626847213796245654) (lf 8486421108292781178934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556818520) (lf 7231754255613330292744) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490135) (lf 1071978769453793374) (lf 3490135) (lf 3490135))) (node (node (lf 116558702747794) (lf 125354795368488) (lf 116558702747794) (lf 116558702747794)) (node (lf 125908377182341) (lf 8855392030659290234956) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040037) (lf 7969660049559096819724) (lf 2040037) (lf 2040037)) (lf 100059182202887)) (node (node (lf 55528088969251) (lf 131951865233514) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449747535) (lf 1117015860944126048) (lf 7449747535) (lf 7449747535)) (node (lf 2007253) (lf 1071957876316946452) (lf 2007253) (lf 2007253)) (lf 116559775956999))) (node (node (node (lf 4630814725) (lf 1117015860944044043) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651750) (lf 12886311018) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120901717) (lf 1103512761730449446) (lf 8120901717) (lf 8120901717)) (node (lf 3178801) (lf 936849888703545382) (lf 3178801) (lf 3178801))) (node (node (lf 1433739) (lf 123158187999256) (lf 1433739) (lf 1433739)) (node (lf 4228309039) (lf 1008906379203444790) (lf 4228309039) (lf 4228309039)) (node (lf 6778806339) (lf 828744803935240200) (lf 6778806339) (lf 6778806339)) (lf 3424613)) (node (node (lf 48929945346057) (lf 105565331357750) (lf 48929945346057) (lf 48929945346057)) (node (lf 14564237449) (lf 8855473095452583051340) (lf 14564237449) (lf 14564237449)) (node (lf 1080994217999302828) (lf 7453277316283856453644) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 9329000472)) (node (node (lf 56628540153895) (lf 954863182198259752) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040845519) (lf 1103473177297993736) (lf 16040845519) (lf 16040845519)) (node (lf 16376496348) (lf 828752501456273430) (lf 16376496348) (lf 16376496348)) (lf 100061598367751))) (node (node (node (lf 1122439) (lf 136348502524010) (lf 1122439) (lf 1122439)) (node (lf 1080969475564880044) (lf 123156845822042) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1558297154224275530) (lf 1103512762401538096) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3350935) (lf 7969903260431649685546) (lf 3350935) (lf 3350935))) (node (node (lf 1187977) (lf 1026937269984591896) (lf 1187977) (lf 1187977)) (node (lf 6644359235) (lf 1117004870659801164) (lf 6644359235) (lf 6644359235)) (node (lf 1603336999258325028) (lf 8781442887394336833544) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375473)) (node (node (lf 990878240020267148) (lf 131954281513072) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112163810721930) (lf 8486529211176512684116) (lf 112163810721930) (lf 112163810721930)) (node (lf 131957436039342) (lf 6124994653782087483412) (lf 131957436039342) (lf 131957436039342)) (lf 116558702633044)) (node (node (lf 22542605918217) (lf 1026932871938015272) (lf 22542605918217) (lf 22542605918217)) (node (lf 132506252353743) (lf 134702523580428) (lf 132506252353743) (lf 132506252353743)) (node (lf 3482023) (lf 999900282413105174) (lf 3482023) (lf 3482023)) (lf 125357211287563)))) (node (node (node (node (lf 548883) (lf 1026937269984591883) (lf 548883) (lf 548883)) (node (lf 130304007577741) (lf 1080987063388209192) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 1103489670912180246) (lf 14295916691) (lf 14295916691)) (node (lf 3195157) (lf 7305658340891777351716) (lf 3195157) (lf 3195157))) (node (node (lf 1663115) (lf 123151745089560) (lf 1663115) (lf 1663115)) (node (lf 1396146124410372118) (lf 918839889314283574) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 778331) (lf 1103500669249847366) (lf 778331) (lf 778331)) (node (lf 3211601) (lf 972885284000301124) (lf 3211601) (lf 3211601))) (node (node (lf 1220629) (lf 126450951569432) (lf 1220629) (lf 1220629)) (node (lf 13758931139) (lf 1080989267780304996) (lf 13758931139) (lf 13758931139)) (node (lf 135805726941383) (lf 5534689831825006821388) (lf 135805726941383) (lf 135805726941383)) (lf 3359103)) (node (node (lf 6644097059) (lf 1026943870812586080) (lf 6644097059) (lf 6644097059)) (node (lf 121509793800333) (lf 1117019159478976602) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 7969741118750436147220) (lf 2007267) (lf 2007267)) (lf 123151745089543))) (node (node (node (lf 1597587) (lf 1026943867054456839) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 1008906383632629814) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 1103500666968145956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211559) (lf 7969930278730879074340) (lf 3211559) (lf 3211559))) (node (node (lf 647185) (lf 136350985551896) (lf 647185) (lf 647185)) (node (lf 12886417590) (lf 954863182601158710) (lf 12886417590) (lf 12886417590)) (node (lf 123710025212113) (lf 8190984947447971807240) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440987) (lf 7969930297422576746566) (lf 3440987) (lf 3440987))) (node (node (lf 1237015) (lf 136349911810088) (lf 1237015) (lf 1237015)) (node (lf 6912860231) (lf 1035940071327088716) (lf 6912860231) (lf 6912860231)) (node (lf 61030076604459) (lf 7231799293808627335180) (lf 61030076604459) (lf 61030076604459)) (lf 12886007832)) (node (node (lf 10773348921001831055364) (lf 12886310952) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6375989319) (lf 9150621013826612281444) (lf 6375989319) (lf 6375989319)) (node (lf 136356019617974) (lf 7674737328758622568468) (lf 136356019617974) (lf 136356019617974)) (lf 123156846141536))) (node (node (node (lf 13221568645) (lf 125351439925259) (lf 13221568645) (lf 13221568645)) (node (lf 1369121227842846736) (lf 112161729495116) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8120901657) (lf 1103490771766001706) (lf 8120901657) (lf 8120901657)) (node (lf 3326257) (lf 7969849215037097885734) (lf 3326257) (lf 3326257))) (node (node (lf 1695919) (lf 131954281152536) (lf 1695919) (lf 1695919)) (node (lf 12953575599) (lf 1026920777712959542) (lf 12953575599) (lf 12953575599)) (node (lf 6913024035) (lf 828752500516749320) (lf 6913024035) (lf 6913024035)) (lf 3359079)) (node (node (lf 1269787) (lf 1026920781068402742) (lf 1269787) (lf 1269787)) (node (lf 1712265) (lf 9150666036628746534988) (lf 1712265) (lf 1712265)) (node (lf 7584211047) (lf 882806691430170636) (lf 7584211047) (lf 7584211047)) (lf 136348502523928)) (node (node (lf 88859811084653856798556166) (lf 1080963973643681832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434573) (lf 1103486371437723656) (lf 62127843434573) (lf 62127843434573)) (node (lf 25636356158) (lf 828753600967917590) (lf 25636356158) (lf 25636356158)) (lf 1026920779659116598))) (node (node (node (lf 1122313) (lf 11544002584) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 131952938975322) (lf 1466419) (lf 1466419)) (node (lf 12765570287405265141786) (lf 134703731900490) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227973) (lf 972878686393663536) (lf 3227973) (lf 3227973))) (node (node (lf 14027202705) (lf 1117009263874179096) (lf 14027202705) (lf 14027202705)) (node (lf 14161584323) (lf 1035944475413495892) (lf 14161584323) (lf 14161584323)) (node (lf 15369543845) (lf 972878683709308936) (lf 15369543845) (lf 15369543845)) (lf 3482023)) (node (node (lf 4228112407) (lf 1035940074951065676) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921869) (lf 1035944469642133588) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 7969669061156398088212) (lf 62129856716849) (lf 62129856716849)) (lf 126454307012619)) (node (node (lf 1333088032240467976) (lf 1117004865827602472) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 132506252353741) (lf 1103496267310956556) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178761) (lf 8191210135125922136086) (lf 3178761) (lf 3178761)) (lf 12885770251)))) (node (node (node (node (lf 1138821) (lf 116557293109332) (lf 1138821) (lf 1138821)) (node (lf 1062946280693907596) (lf 1080989262411497512) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972369429) (lf 1103503964563554326) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293463) (lf 828759099465662500) (lf 3293463) (lf 3293463))) (node (node (lf 1207006482650996746) (lf 131948911853592) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 105015777091751) (lf 1026926280371372086) (lf 105015777091751) (lf 105015777091751)) (node (lf 15034212558) (lf 1103512764146368586) (lf 15034212558) (lf 15034212558)) (node (lf 3391829) (lf 999907981276201030) (lf 3391829) (lf 3391829))) (node (node (lf 1677893637) (lf 1117024657037197336) (lf 1677893637) (lf 1677893637)) (node (lf 14295867589) (lf 1117019164310962278) (lf 14295867589) (lf 14295867589)) (node (lf 16175128805) (lf 6272559594774731063308) (lf 16175128805) (lf 16175128805)) (lf 3473791)) (node (node (lf 15235063971) (lf 1117015863360159840) (lf 15235063971) (lf 15235063971)) (node (lf 8707800064226900869260) (lf 8486529217773582450784) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023635) (lf 7453277320681902964756) (lf 2023635) (lf 2023635)) (lf 126453166161960))) (node (node (node (lf 872488965) (lf 1035951068658057312) (lf 872488965) (lf 872488965)) (node (lf 12819243183) (lf 1080963977670688822) (lf 12819243183) (lf 12819243183)) (node (lf 6376071191) (lf 1103478676869480486) (lf 6376071191) (lf 6376071191)) (node (lf 3408169) (lf 828755801064947750) (lf 3408169) (lf 3408169))) (node (node (lf 385055) (lf 100061598367768) (lf 385055) (lf 385055)) (node (lf 16644571321) (lf 954863183674900534) (lf 16644571321) (lf 16644571321)) (node (lf 15101321425) (lf 828743704423596040) (lf 15101321425) (lf 15101321425)) (node (lf 3375457) (lf 8781650092559614853200) (lf 3375457) (lf 3375457))) (node (node (lf 3691192343) (lf 116559776546900) (lf 3691192343) (lf 3691192343)) (node (lf 1630405) (lf 8486511192379956658252) (lf 1630405) (lf 1630405)) (node (lf 1630363545428901930) (lf 7453178237092054122508) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 116553869885451)) (node (node (lf 125355869642914) (lf 123156845821992) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448519) (lf 1080990361923174502) (lf 14027448519) (lf 14027448519)) (node (lf 25233924184) (lf 8781587009179482718228) (lf 25233924184) (lf 25233924184)) (lf 125355869110283))) (node (node (node (lf 11074183301) (lf 126450951569419) (lf 11074183301) (lf 11074183301)) (node (lf 106114751783085) (lf 1117004869317623884) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769369) (lf 134702523875376) (lf 66526963769369) (lf 66526963769369)) (node (lf 3506485) (lf 8781559997477323096102) (lf 3506485) (lf 3506485))) (node (node (lf 3288473613) (lf 1008918473160097816) (lf 3288473613) (lf 3288473613)) (node (lf 12953575609) (lf 1080963973644107830) (lf 12953575609) (lf 12953575609)) (node (lf 15369789635) (lf 828753600028393480) (lf 15369789635) (lf 15369789635)) (lf 3359083)) (node (node (lf 85772310036618) (lf 1116992773615976502) (lf 85772310036618) (lf 85772310036618)) (node (lf 58829979623499) (lf 116555346821204) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960551) (lf 7453340366678639755276) (lf 7449960551) (lf 7449960551)) (lf 10470088744)) (node (node (lf 127005875298467) (lf 123158187999272) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396644407632502292496) (lf 1103496267042521096) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3187075) (lf 828759098526138390) (lf 3187075) (lf 3187075)) (lf 116561118134279))) (node (node (node (lf 9739988966106397196292) (lf 10469720088) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282388643) (lf 123156845903968) (lf 12282388643) (lf 12282388643)) (node (lf 14832804045) (lf 134706147819630) (lf 14832804045) (lf 14832804045)) (node (lf 3227975) (lf 8191237171017337569328) (lf 3227975) (lf 3227975))) (node (node (lf 1812127763) (lf 7114276888) (lf 1812127763) (lf 1812127763)) (node (lf 15235342531) (lf 123158187999322) (lf 15235342531) (lf 15235342531)) (node (lf 56631493189671) (lf 7674728314962298044424) (lf 56631493189671) (lf 56631493189671)) (lf 3424627)) (node (node (lf 15100780689) (lf 1008922875233304660) (lf 15100780689) (lf 15100780689)) (node (lf 1495237412451287052) (lf 1117009263874359380) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175194349) (lf 6125057704176870785044) (lf 16175194349) (lf 16175194349)) (lf 100059182333959)) (node (node (lf 11745468587) (lf 1035944469373550632) (lf 11745468587) (lf 11745468587)) (node (lf 15101206673) (lf 1103473178103300116) (lf 15101206673) (lf 15101206673)) (node (lf 3293449) (lf 7674755344256643710998) (lf 3293449) (lf 3293449)) (lf 136352327729163))))) (node (node (node (node (node (lf 286725) (lf 1026932871938015243) (lf 286725) (lf 286725)) (node (lf 97318390292621) (lf 125351037190184) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 1103496267847827476) (lf 6107603027) (lf 6107603027)) (node (lf 3326221) (lf 8781650060673777647638) (lf 3326221) (lf 3326221))) (node (node (lf 106507) (lf 131951865233432) (lf 106507) (lf 106507)) (node (lf 417813) (lf 1117018063457157220) (lf 417813) (lf 417813)) (node (lf 6510338139) (lf 1103490773510832196) (lf 6510338139) (lf 6510338139)) (node (lf 3244363) (lf 8191291214212866113584) (lf 3244363) (lf 3244363))) (node (node (lf 14161191059) (lf 123152416636952) (lf 14161191059) (lf 14161191059)) (node (lf 55531042021443) (lf 136352327729242) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007335) (lf 7674755336560062316552) (lf 15504007335) (lf 15504007335)) (lf 3424633)) (node (node (lf 15033958556) (lf 1117009266290393172) (lf 15033958556) (lf 15033958556)) (node (lf 114912724082829) (lf 1080987063388209242) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174948529) (lf 7969732111551181389844) (lf 16174948529) (lf 16174948529)) (lf 12885229579))) (node (node (node (lf 1204359) (lf 125351037190155) (lf 1204359) (lf 1204359)) (node (lf 3288719399) (lf 131948912394280) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 1103478676735262756) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195163) (lf 936849888569327652) (lf 3195163) (lf 3195163))) (node (node (lf 112711552966797) (lf 116559775957016) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010591510958326464662) (lf 918834385582129206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 1103512765085892696) (lf 1843297) (lf 1843297)) (node (lf 3359063) (lf 999913478834339920) (lf 3359063) (lf 3359063))) (node (node (lf 117108525670533) (lf 116558702215208) (lf 117108525670533) (lf 117108525670533)) (node (lf 15369543813) (lf 8412670172889455689804) (lf 15369543813) (lf 15369543813)) (node (lf 2040039) (lf 7305577262904345001996) (lf 2040039) (lf 2040039)) (lf 10470088728)) (node (node (lf 15235113123) (lf 126454307045478) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 8855473106447699329120) (lf 5436465227) (lf 5436465227)) (node (lf 1108019663920054450) (lf 936849887495585812) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 12886310919))) (node (node (node (lf 2483134469) (lf 1080987064931844192) (lf 2483134469) (lf 2483134469)) (node (lf 12819226791) (lf 123158188621920) (lf 12819226791) (lf 12819226791)) (node (lf 1540282755513466902) (lf 1103496269055787046) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3244331) (lf 882806693175001126) (lf 3244331) (lf 3244331))) (node (node (lf 1187975) (lf 112163071557656) (lf 1187975) (lf 1187975)) (node (lf 12752076954) (lf 1116992771199811638) (lf 12752076954) (lf 12752076954)) (node (lf 1859683) (lf 6051207670890045292552) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 12215050374) (lf 11544002666) (lf 12215050374) (lf 12215050374)) (node (lf 1630345) (lf 8855464088253328293964) (lf 1630345) (lf 1630345)) (node (lf 15906676941) (lf 8191102043237306908684) (lf 15906676941) (lf 15906676941)) (lf 126452897726488)) (node (node (lf 56627600613411) (lf 136350985551912) (lf 56627600613411) (lf 56627600613411)) (node (lf 16040714443) (lf 1103464381204840456) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 8191048005539336503318) (lf 2007277) (lf 2007277)) (lf 918834384642424839))) (node (node (node (lf 188423) (lf 1117019160754192486) (lf 188423) (lf 188423)) (node (lf 132503030833297) (lf 116559776137300) (lf 132503030833297) (lf 132503030833297)) (node (lf 136354476007636) (lf 1103496269726875696) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244351) (lf 8781650069469870669862) (lf 3244351) (lf 3244351))) (node (node (lf 9731940489) (lf 1117004865827602456) (lf 9731940489) (lf 9731940489)) (node (lf 4765294659) (lf 1035940077366984780) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 828759097586614280) (lf 1876069) (lf 1876069)) (lf 3244399)) (node (node (lf 10537312397) (lf 125357211746404) (lf 10537312397) (lf 10537312397)) (node (lf 927853687049044106) (lf 1008922871877861460) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131957436235982) (lf 7969930265536739541004) (lf 131957436235982) (lf 131957436235982)) (lf 12886179975)) (node (node (lf 1035927981531652230) (lf 136352327729192) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132505178595533) (lf 1103464381473275916) (lf 132505178595533) (lf 132505178595533)) (node (lf 3293443) (lf 891813891356016662) (lf 3293443) (lf 3293443)) (lf 123158187999243)))) (node (node (node (node (lf 286731) (lf 1008922871206674439) (lf 286731) (lf 286731)) (node (lf 130303739125901) (lf 1026943867054456872) (lf 130303739125901) (lf 130303739125901)) (node (lf 680003) (lf 1103478675795738646) (lf 680003) (lf 680003)) (node (lf 3260687) (lf 936849887898239002) (lf 3260687) (lf 3260687))) (node (node (lf 1155211) (lf 112155286634520) (lf 1155211) (lf 1155211)) (node (lf 34638307581975) (lf 131952938975338) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338079) (lf 1103503967650562116) (lf 6510338079) (lf 6510338079)) (node (lf 3457357) (lf 972881985465417790) (lf 3457357) (lf 3457357))) (node (node (lf 12013756563) (lf 125351439925272) (lf 12013756563) (lf 12013756563)) (node (lf 55531042021381) (lf 1117015865776078944) (lf 55531042021381) (lf 55531042021381)) (node (lf 15503777959) (lf 8191327221019652587528) (lf 15503777959) (lf 15503777959)) (lf 3187075)) (node (node (lf 2617548835) (lf 10469851226) (lf 2617548835) (lf 2617548835)) (node (lf 130305886871693) (lf 1117018059967332442) (lf 130305886871693) (lf 130305886871693)) (node (lf 679987) (lf 7231871355800711905300) (lf 679987) (lf 679987)) (lf 116553870016519))) (node (node (node (lf 1335435) (lf 131948912263179) (lf 1335435) (lf 1335435)) (node (lf 4228243499) (lf 918834391085056054) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 1103490771363348516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195173) (lf 8191237164420267802660) (lf 3195173) (lf 3195173))) (node (node (lf 7527046286980976582794) (lf 126455380754456) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076653869361651826838) (lf 918834386655871030) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556818512) (lf 7453115184498247565320) (lf 193520556818512) (lf 193520556818512)) (node (lf 3539287) (lf 7969930296323065118788) (lf 3539287) (lf 3539287))) (node (node (lf 116558232961156) (lf 126454307012648) (lf 116558232961156) (lf 116558232961156)) (node (lf 8412670172895966150788) (lf 9150539935839179931724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2040049) (lf 8191020978444014092300) (lf 2040049) (lf 2040049)) (lf 100064618266648)) (node (node (lf 6778298403) (lf 136349911810154) (lf 6778298403) (lf 6778298403)) (node (lf 5302214727) (lf 9150666047623862812768) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 7453367392674450538516) (lf 16712130791) (lf 16712130791)) (lf 116559775957003))) (node (node (node (lf 9463472261) (lf 1117015862219309152) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 131954281644144) (lf 1450033) (lf 1450033)) (node (lf 5973385241) (lf 1103478677137915946) (lf 5973385241) (lf 5973385241)) (node (lf 3211569) (lf 972878685722574886) (lf 3211569) (lf 3211569))) (node (node (lf 1695883) (lf 125357211287576) (lf 1695883) (lf 1695883)) (node (lf 4228309023) (lf 8855446061760190873654) (lf 4228309023) (lf 4228309023)) (node (lf 6778806307) (lf 7969669054559328321544) (lf 6778806307) (lf 6778806307)) (lf 3457381)) (node (node (lf 48929945329673) (lf 954863187030343734) (lf 48929945329673) (lf 48929945329673)) (node (lf 1613961) (lf 9150621000632472748108) (lf 1613961) (lf 1613961)) (node (lf 1957999) (lf 7674638245168773726220) (lf 1957999) (lf 1957999)) (lf 131950455947288)) (node (node (lf 56628540137507) (lf 1008906378532012072) (lf 56628540137507) (lf 56628540137507)) (node (lf 8781650092566125297862) (lf 1103475376321282056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449862207) (lf 7969732112650693017622) (lf 7449862207) (lf 7449862207)) (lf 100061598367755))) (node (node (node (lf 1237127) (lf 136348770959466) (lf 1237127) (lf 1237127)) (node (lf 1080961229026328720) (lf 125355869110362) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1558297154224275482) (lf 134702926594110) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 8191264189316566958122) (lf 3547567) (lf 3547567))) (node (node (lf 11879456905) (lf 1035944469373550616) (lf 11879456905) (lf 11879456905)) (node (lf 6644392003) (lf 116561118183508) (lf 6644392003) (lf 6644392003)) (node (lf 195719848296484) (lf 882806691161735176) (lf 195719848296484) (lf 195719848296484)) (lf 3408241)) (node (node (lf 2080595991) (lf 136352328024184) (lf 2080595991) (lf 2080595991)) (node (lf 113263322349706) (lf 1026937270387376212) (lf 113263322349706) (lf 113263322349706)) (node (lf 1080995317645164718) (lf 6493929535256949604372) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 10469720075)) (node (node (lf 26940786663433) (lf 1035940071326973992) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101206733) (lf 1103486371706159116) (lf 15101206733) (lf 15101206733)) (node (lf 3514795) (lf 1071957876451164182) (lf 3514795) (lf 3514795)) (lf 126456723202150)))) (node (node (node (node (lf 548899) (lf 1035944471588290644) (lf 548899) (lf 548899)) (node (lf 130303739076749) (lf 1117015860944044072) (lf 130303739076749) (lf 130303739076749)) (node (lf 116562394103954) (lf 1103490770423824406) (lf 116562394103954) (lf 116562394103954)) (node (lf 3227925) (lf 7969741127546529169444) (lf 3227925) (lf 3227925))) (node (node (lf 1155085) (lf 125351036780568) (lf 1155085) (lf 1155085)) (node (lf 105015777091763) (lf 954868686333313078) (lf 105015777091763) (lf 105015777091763)) (node (lf 6376087631) (lf 1103503967784779846) (lf 6376087631) (lf 6376087631)) (node (lf 3244369) (lf 999906881764573252) (lf 3244369) (lf 3244369))) (node (node (lf 1677893651) (lf 1080990361923141656) (lf 1677893651) (lf 1677893651)) (node (lf 14295802051) (lf 1117018064799334500) (lf 14295802051) (lf 14295802051)) (node (lf 131407143297191) (lf 5682263784414951669772) (lf 131407143297191) (lf 131407143297191)) (lf 3383707)) (node (node (lf 11208532131) (lf 1035951070067343456) (lf 11208532131) (lf 11208532131)) (node (lf 130305886822541) (lf 131948912394330) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007251) (lf 8191102047635353419796) (lf 2007251) (lf 2007251)) (lf 123154362794024))) (node (node (node (lf 1597603) (lf 1026943869403299936) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 1026920782142144566) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834291348) (lf 1103503965503078436) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227943) (lf 8191291207615796346916) (lf 3227943) (lf 3227943))) (node (node (lf 385035) (lf 105565330522136) (lf 385035) (lf 385035)) (node (lf 136352328261814) (lf 8265096208204882935862) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321437) (lf 6051198663690790535176) (lf 15101321437) (lf 15101321437)) (node (lf 3473755) (lf 8191291226307494019142) (lf 3473755) (lf 3473755))) (node (node (lf 1677910035) (lf 100067102130230) (lf 1677910035) (lf 1677910035)) (node (lf 12027736546106338197510) (lf 112157300310092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 58830516477995) (lf 7453160222693544607756) (lf 58830516477995) (lf 58830516477995)) (lf 112159246352408)) (node (node (lf 125905692565667) (lf 112161729380392) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731143) (lf 1080989262411546724) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 8191246162823429537812) (lf 2039929) (lf 2039929)) (lf 123156845821963))) (node (node (node (lf 10000375941) (lf 1080989262411497483) (lf 10000375941) (lf 10000375941)) (node (lf 11216124826914795094032) (lf 1008918478260535372) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526963769429) (lf 1103492970789290026) (lf 66526963769429) (lf 66526963769429)) (node (lf 3375413) (lf 8191237165519779430438) (lf 3375413) (lf 3375413))) (node (node (lf 927837190414745734) (lf 136352327729176) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12819292335) (lf 8855464076158700388406) (lf 12819292335) (lf 12819292335)) (node (lf 7181459523) (lf 7305649318299359805448) (lf 7181459523) (lf 7181459523)) (lf 3408231)) (node (node (lf 1270031589404983306) (lf 1035927980323160118) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1777801) (lf 1008922871206723668) (lf 1777801) (lf 1777801)) (node (lf 62129856897071) (lf 909828289194442764) (lf 62129856897071) (lf 62129856897071)) (lf 136347495104523)) (node (node (lf 88859811120682653817520134) (lf 112163071557672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192783) (lf 1103489669972656136) (lf 62128917192783) (lf 62128917192783)) (node (lf 210014103650366) (lf 7969741119849947774998) (lf 210014103650366) (lf 210014103650366)) (lf 1035927978913873974))) (node (node (node (lf 22541666164741) (lf 100066027552792) (lf 22541666164741) (lf 22541666164741)) (node (lf 450611) (lf 136350985551962) (lf 450611) (lf 450611)) (node (lf 15101305045) (lf 134704134553680) (lf 15101305045) (lf 15101305045)) (node (lf 3342661) (lf 999900284157935664) (lf 3342661) (lf 3342661))) (node (node (lf 1204243) (lf 123151745499160) (lf 1204243) (lf 1204243)) (node (lf 15235326147) (lf 116561118314580) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 999900281473581064) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506545)) (node (node (lf 6375596055) (lf 112160655884364) (lf 6375596055) (lf 6375596055)) (node (lf 42336231399437) (lf 8855473099850629562452) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723713616) (lf 8191029990041315360788) (lf 202317723713616) (lf 202317723713616)) (lf 10469851147)) (node (node (lf 1400875) (lf 116554273030184) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 1103512759985618956) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211529) (lf 7453367393773962166294) (lf 3211529) (lf 3211529)) (lf 131954281341040)))) (node (node (node (node (lf 1204357) (lf 116555346771979) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 1117018059967332392) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 46734814781461) (lf 1103512760656707606) (lf 46734814781461) (lf 46734814781461)) (node (lf 3408153) (lf 7305703376888051138596) (lf 3408153) (lf 3408153))) (node (node (lf 112711552868493) (lf 136347495235608) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015777091735) (lf 1035933479626129462) (lf 105015777091735) (lf 105015777091735)) (node (lf 1835231) (lf 1103500669920936016) (lf 1835231) (lf 1835231)) (node (lf 3424597) (lf 936859785516154954) (lf 3424597) (lf 3424597))) (node (node (lf 5704458261) (lf 11544002600) (lf 5704458261) (lf 5704458261)) (node (lf 15369609413) (lf 131954281152618) (lf 15369609413) (lf 15369609413)) (node (lf 16711999717) (lf 6493920523659648335884) (lf 16711999717) (lf 16711999717)) (lf 3506559)) (node (node (lf 11476983971) (lf 1035953269090599012) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132620) (lf 1026943867457142880) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023603) (lf 7969786154746709934100) (lf 2023603) (lf 2023603)) (lf 9329000488))) (node (node (node (lf 1409359877) (lf 1035951066443415563) (lf 1409359877) (lf 1409359877)) (node (lf 16040468655) (lf 1116992774689718326) (lf 16040468655) (lf 16040468655)) (node (lf 5973270551) (lf 134702523793446) (lf 5973270551) (lf 5973270551)) (node (lf 3457321) (lf 828759099599880230) (lf 3457321) (lf 3457321))) (node (node (lf 647199) (lf 1008906378532012056) (lf 647199) (lf 647199)) (node (lf 12819259563) (lf 8855392018564662329398) (lf 12819259563) (lf 12819259563)) (node (lf 15101305049) (lf 7453151213295266594824) (lf 15101305049) (lf 15101305049)) (lf 3408225)) (node (node (lf 3691241495) (lf 11544002650) (lf 3691241495) (lf 3691241495)) (node (lf 14564335815) (lf 1008918473831350348) (lf 14564335815) (lf 14564335815)) (node (lf 1630361895557480490) (lf 6272631652368769122316) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 6039994379)) (node (node (lf 1026915284114751620) (lf 125355869110312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966989007) (lf 1117019159479009382) (lf 14966989007) (lf 14966989007)) (node (lf 25233924184) (lf 8191327227616722354196) (lf 25233924184) (lf 25233924184)) (lf 11543592967))) (node (node (node (lf 13221666949) (lf 1080990363466727526) (lf 13221666949) (lf 13221666949)) (node (lf 132503030849709) (lf 116559776006228) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272277) (lf 1103486374122078256) (lf 15101272277) (lf 15101272277)) (node (lf 3522869) (lf 7969930279830390702118) (lf 3522869) (lf 3522869))) (node (node (lf 5435957261) (lf 1026932871938015256) (lf 5435957261) (lf 5435957261)) (node (lf 12953575601) (lf 1116992771199942710) (lf 12953575601) (lf 12953575601)) (node (lf 15369789603) (lf 7305658325498614562824) (lf 15369789603) (lf 15369789603)) (lf 3391851)) (node (node (lf 10537361557) (lf 112163072213068) (lf 10537361557) (lf 10537361557)) (node (lf 58829979639883) (lf 1080980466318393428) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833871) (lf 7969849200743446724620) (lf 61030076833871) (lf 61030076833871)) (lf 10469310475)) (node (node (lf 127005875364007) (lf 125357211287592) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716465226540220432) (lf 1103500665089097736) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3195139) (lf 7969786155846221561878) (lf 3195139) (lf 3195139)) (lf 116561118134283))) (node (node (node (lf 9740061023700435124228) (lf 123155772080152) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12282388627) (lf 1080987067414872160) (lf 12282388627) (lf 12282388627)) (node (lf 14832803997) (lf 1103489673596534846) (lf 14832803997) (lf 14832803997)) (node (lf 3293511) (lf 8191246178216592326704) (lf 3293511) (lf 3293511))) (node (node (lf 5570224147) (lf 131948912263192) (lf 5570224147) (lf 5570224147)) (node (lf 14161633475) (lf 125357211287642) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 8191237149027105013768) (lf 61029808136231) (lf 61029808136231)) (lf 3506547)) (node (node (lf 15101075613) (lf 1026937273742819412) (lf 15101075613) (lf 15101075613)) (node (lf 1495239061920055308) (lf 9150666041026793046100) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175194321) (lf 6493992585651732906004) (lf 16175194321) (lf 16175194321)) (lf 100064618266664)) (node (node (lf 11611234467) (lf 116555346772008) (lf 11611234467) (lf 11611234467)) (node (lf 16174948497) (lf 1103478675661520916) (lf 16174948497) (lf 16174948497)) (node (lf 3326217) (lf 7969903249436533407766) (lf 3326217) (lf 3326217)) (lf 954875276826345479))))) (node (node (node (node (node (lf 548869) (lf 112157300195335) (lf 548869) (lf 548869)) (node (lf 130304007577771) (lf 7114276904) (lf 130304007577771) (lf 130304007577771)) (node (lf 5704933443) (lf 1103512760522489876) (lf 5704933443) (lf 5704933443)) (node (lf 3162383) (lf 828753601236353050) (lf 3162383) (lf 3162383))) (node (node (lf 221195) (lf 136349911810072) (lf 221195) (lf 221195)) (node (lf 303125) (lf 126455380787302) (lf 303125) (lf 303125)) (node (lf 6510338139) (lf 1103492972534120516) (lf 6510338139) (lf 6510338139)) (node (lf 3342667) (lf 8781587024572645507120) (lf 3342667) (lf 3342667))) (node (node (lf 10403111059) (lf 1080987063388209176) (lf 10403111059) (lf 10403111059)) (node (lf 55531042086981) (lf 1026943873228505184) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911047) (lf 8781559980984648679432) (lf 16040911047) (lf 16040911047)) (lf 3449251)) (node (node (lf 123158188490896) (lf 123155772080218) (lf 123158188490896) (lf 123158188490896)) (node (lf 121509793849541) (lf 1117015860944044122) (lf 121509793849541) (lf 121509793849541)) (node (lf 1085498367919390896) (lf 8191093040436098662420) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 112155286634503))) (node (node (node (lf 1335431) (lf 126450683035659) (lf 1335431) (lf 1335431)) (node (lf 4228259887) (lf 136347495776296) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522401300) (lf 134702523777060) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244315) (lf 972878685588357156) (lf 3244315) (lf 3244315))) (node (node (lf 6346382602072256233604) (lf 11543461912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653869361651925158) (lf 8265060179407863906358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018385) (lf 1103512765488545886) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408215) (lf 999917876880851032) (lf 3408215) (lf 3408215))) (node (node (lf 85771907383428) (lf 10469720104) (lf 85771907383428) (lf 85771907383428)) (node (lf 125908377247941) (lf 8486457149184428113996) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712081637) (lf 7453151215494289850380) (lf 16712081637) (lf 16712081637)) (lf 10469179403)) (node (node (lf 8338730055520019054755) (lf 1080990364876013670) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465223) (lf 9150621011627589025888) (lf 5436465223) (lf 5436465223)) (node (lf 2040053) (lf 972878684514615316) (lf 2040053) (lf 2040053)) (lf 12886310923))) (node (node (node (lf 4630618117) (lf 1080987063388209163) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 125357211877476) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 1103500667102363686) (lf 1777753) (lf 1777753)) (node (lf 3309867) (lf 891813892429758502) (lf 3309867) (lf 3309867))) (node (node (lf 1433745) (lf 116561118134296) (lf 1433745) (lf 1433745)) (node (lf 11946770586) (lf 8412724203990356328502) (lf 11946770586) (lf 11946770586)) (node (lf 6913040483) (lf 6124994647185017716744) (lf 6913040483) (lf 6913040483)) (lf 3375461)) (node (node (lf 13745439023113) (lf 131952939335792) (lf 13745439023113) (lf 13745439023113)) (node (lf 1712325) (lf 9150611993433217990732) (lf 1712325) (lf 1712325)) (node (lf 15906676909) (lf 7453250294686092181516) (lf 15906676909) (lf 15906676909)) (lf 126450682494987)) (node (node (lf 30239724216359) (lf 105565330522152) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966972615) (lf 1103466580228128776) (lf 14966972615) (lf 14966972615)) (node (lf 2007261) (lf 6125057705276382412822) (lf 2007261) (lf 2007261)) (lf 954863185621057590))) (node (node (node (lf 319495) (lf 131948912394247) (lf 319495) (lf 319495)) (node (lf 132504104607889) (lf 1080980470345105492) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232909840411) (lf 1103500667773452336) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277119) (lf 7453277332776530870314) (lf 3277119) (lf 3277119))) (node (node (lf 1187981) (lf 116554273030168) (lf 1187981) (lf 1187981)) (node (lf 5033730115) (lf 112163071803468) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542276) (lf 7305703361494888349704) (lf 195719848542276) (lf 195719848542276)) (lf 3285391)) (node (node (lf 14832345237) (lf 126456723374182) (lf 14832345237) (lf 14832345237)) (node (lf 927853687049044106) (lf 8855446078252865290324) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131957436235950) (lf 8191327223218675843084) (lf 131957436235950) (lf 131957436235950)) (lf 12886179851)) (node (node (lf 8486322024707295297670) (lf 112156226453544) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101206735) (lf 1103473177566429196) (lf 15101206735) (lf 15101206735)) (node (lf 3318163) (lf 936849887629803542) (lf 3318163) (lf 3318163)) (lf 125357211287559)))) (node (node (node (node (lf 548875) (lf 1008922871206674443) (lf 548875) (lf 548875)) (node (lf 97318390243469) (lf 1035951066443415592) (lf 97318390243469) (lf 97318390243469)) (node (lf 679955) (lf 134702523662358) (lf 679955) (lf 679955)) (node (lf 3293455) (lf 8191210137324945391642) (lf 3293455) (lf 3293455))) (node (node (lf 1269899) (lf 116553870016536) (lf 1269899) (lf 1269899)) (node (lf 1396149973036711974) (lf 136350985551978) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 6510338127) (lf 1103512763743715396) (lf 6510338127) (lf 6510338127)) (node (lf 3490125) (lf 909834889216999492) (lf 3490125) (lf 3490125))) (node (node (lf 14161240211) (lf 1080989262411497496) (lf 14161240211) (lf 14161240211)) (node (lf 11953868503918561476612) (lf 1035953271506518116) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407143526599) (lf 8781623031379431981064) (lf 131407143526599) (lf 131407143526599)) (lf 3219847)) (node (node (lf 2885984291) (lf 131951865233498) (lf 2885984291) (lf 2885984291)) (node (lf 114912724033677) (lf 126450951569498) (lf 114912724033677) (lf 114912724033677)) (node (lf 203416228479026) (lf 7453232284685629177876) (lf 203416228479026) (lf 203416228479026)) (lf 116557292929064))) (node (node (node (lf 1597579) (lf 136348502523994) (lf 1597579) (lf 1597579)) (node (lf 7449468971) (lf 954863188104085558) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406036) (lf 1103492970386636836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3309861) (lf 8191246171619522560036) (lf 3309861) (lf 3309861))) (node (node (lf 139275) (lf 11543592984) (lf 139275) (lf 139275)) (node (lf 9076653868811560468630) (lf 8855355989767643299894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556769360) (lf 7674476113383164837896) (lf 193520556769360) (lf 193520556769360)) (node (lf 3359067) (lf 8191327254005001420868) (lf 3359067) (lf 3359067))) (node (node (lf 954848892909928580) (lf 10469851176) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1630279) (lf 1008918473160212556) (lf 1630279) (lf 1630279)) (node (lf 136355549855972) (lf 8781316788803793485836) (lf 136355549855972) (lf 136355549855972)) (lf 100059182202891)) (node (node (lf 6778331173) (lf 1117024659453182064) (lf 6778331173) (lf 6778331173)) (node (lf 6375989323) (lf 1035953265735155812) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 7674728321559367811092) (lf 16712130743) (lf 16712130743)) (lf 11543461895))) (node (node (node (lf 10000343173) (lf 1035953267681312868) (lf 10000343173) (lf 10000343173)) (node (lf 62125695688745) (lf 136352328155256) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967257) (lf 134702523826218) (lf 8120967257) (lf 8120967257)) (node (lf 3244337) (lf 999900283486847014) (lf 3244337) (lf 3244337))) (node (node (lf 1433735) (lf 126456722931736) (lf 1433735) (lf 1433735)) (node (lf 1432179319744348190) (lf 9150593966940080570422) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 7181492323) (lf 8191029983444245594120) (lf 7181492323) (lf 7181492323)) (lf 3506533)) (node (node (lf 1261021641035644936) (lf 100066027847734) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1777873) (lf 1080976068272013388) (lf 1777873) (lf 1777873)) (node (lf 62129856929895) (lf 8191147079233580695564) (lf 62129856929895) (lf 62129856929895)) (lf 131948911722507)) (node (node (lf 56628540203047) (lf 1026920777309929512) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712209) (lf 1103478674856214536) (lf 1712209) (lf 1712209)) (node (lf 25636487262) (lf 8191093041535610290198) (lf 25636487262) (lf 25636487262)) (lf 1008906381149601846))) (node (node (node (lf 1368199) (lf 1117024658043895920) (lf 1368199) (lf 1368199)) (node (lf 1080969475564880016) (lf 126455380754522) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1558297154224209946) (lf 134703329247300) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178821) (lf 891813893100847152) (lf 3178821) (lf 3178821))) (node (node (lf 1450129) (lf 116555346771992) (lf 1450129) (lf 1450129)) (node (lf 13356277955) (lf 1008922877649223764) (lf 13356277955) (lf 13356277955)) (node (lf 15906676933) (lf 891813890416492552) (lf 15906676933) (lf 15906676933)) (lf 3441009)) (node (node (lf 4228112411) (lf 954875281658249292) (lf 4228112411) (lf 4228112411)) (node (lf 1679437) (lf 8855464092651374805076) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 828744804740546580) (lf 131407076245678) (lf 131407076245678)) (lf 125354795368455)) (node (node (lf 26940786647049) (lf 112157300195368) (lf 26940786647049) (lf 26940786647049)) (node (lf 16174948557) (lf 1103490769752735756) (lf 16174948557) (lf 16174948557)) (node (lf 3547567) (lf 7305766419586253045782) (lf 3547567) (lf 3547567)) (lf 126456722931723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035944469373550603) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 792728653582860428) (lf 1035953265466703912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 1103496267982045206) (lf 1744981) (lf 1744981)) (node (lf 3162391) (lf 8191102056431446442020) (lf 3162391) (lf 3162391))) (node (node (lf 1206973497100812292) (lf 126450682626072) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101717107957927) (lf 105565330817078) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087583) (lf 1103512763877933126) (lf 6376087583) (lf 6376087583)) (node (lf 3342673) (lf 936857586492899398) (lf 3342673) (lf 3342673))) (node (node (lf 46730922074131) (lf 1117019159478976536) (lf 46730922074131) (lf 46730922074131)) (node (lf 15369543875) (lf 126456722964582) (lf 15369543875) (lf 15369543875)) (node (lf 135805189808295) (lf 6051198665889813790732) (lf 135805189808295) (lf 135805189808295)) (lf 3408255)) (node (node (lf 11476967587) (lf 123155772162144) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898132676) (lf 136347495776346) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007219) (lf 7969759133148945661972) (lf 2007219) (lf 2007219)) (lf 125353386082344))) (node (node (node (lf 7158066364012550996100) (lf 1026943867054456843) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702699) (lf 1035927981396901942) (lf 11879702699) (lf 11879702699)) (node (lf 5973368903) (lf 1103512761596231716) (lf 5973368903) (lf 5973368903)) (node (lf 3309863) (lf 8191327236412815376420) (lf 3309863) (lf 3309863))) (node (node (lf 647179) (lf 918834384642424856) (lf 647179) (lf 647179)) (node (lf 16644513974) (lf 8412670160794827784246) (lf 16644513974) (lf 16644513974)) (node (lf 123710025179345) (lf 6124985639985762959368) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490139) (lf 8781623065464292442182) (lf 3490139) (lf 3490139))) (node (node (lf 30238650343447) (lf 12886311068) (lf 30238650343447) (lf 30238650343447)) (node (lf 1035941177349128326) (lf 1117004865827717196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098570) (lf 7674521151578461880332) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 112155286503435)) (node (node (lf 125905692565637) (lf 116559775957032) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449862223) (lf 1117018059967381604) (lf 7449862223) (lf 7449862223)) (node (lf 25233924184) (lf 7674755343157132083220) (lf 25233924184) (lf 25233924184)) (lf 123156846174304))) (node (node (node (lf 11074117765) (lf 1117018060974129252) (lf 11074117765) (lf 11074117765)) (node (lf 1369155862660497424) (lf 112161729626188) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 53332287332377) (lf 1103503965905731626) (lf 53332287332377) (lf 53332287332377)) (node (lf 3391797) (lf 8191246172719034187814) (lf 3391797) (lf 3391797))) (node (node (lf 1187857) (lf 954875276826345496) (lf 1187857) (lf 1187857)) (node (lf 105565935550638) (lf 1035927976967716918) (lf 105565935550638) (lf 105565935550638)) (node (lf 7181459491) (lf 7969732104954111623176) (lf 7181459491) (lf 7181459491)) (lf 3424615)) (node (node (lf 10404368998033136959498) (lf 100066027978806) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 972891882010476680) (lf 1026937269984641108) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7584211023) (lf 936849886958714892) (lf 7584211023) (lf 7584211023)) (lf 136348770959384)) (node (node (lf 88859811120685952419553286) (lf 116561118134312) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62128917192781) (lf 1103490769484300296) (lf 62128917192781) (lf 62128917192781)) (node (lf 210014103650366) (lf 8191102048734865047574) (lf 210014103650366) (lf 210014103650366)) (lf 1080963975187660854))) (node (node (node (lf 22541666230281) (lf 12886179864) (lf 22541666230281) (lf 22541666230281)) (node (lf 417827) (lf 1026943871886327904) (lf 417827) (lf 417827)) (node (lf 15101305037) (lf 134704671424600) (lf 15101305037) (lf 15101305037)) (node (lf 3162439) (lf 1071957878195994672) (lf 3162439) (lf 3162439))) (node (node (lf 1543675923) (lf 125351037190168) (lf 1543675923) (lf 1543675923)) (node (lf 13624729795) (lf 1080980471687282772) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1071957875511640072) (lf 1892455) (lf 1892455)) (lf 3359091)) (node (node (lf 6375858207) (lf 1117004868243882060) (lf 6375858207) (lf 6375858207)) (node (lf 44535388872717) (lf 9150621005030519259220) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317723713584) (lf 6051225691885624573972) (lf 202317723713584) (lf 202317723713584)) (lf 136349911810059)) (node (node (lf 1342097980609806346) (lf 1008922871206674472) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 132505178579089) (lf 1103464382010146836) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227913) (lf 7674728322658879438870) (lf 3227913) (lf 3227913)) (lf 131954281152523)))) (node (node (node (node (lf 1335429) (lf 1080980466318344203) (lf 1335429) (lf 1335429)) (node (lf 1062946280693858444) (lf 126450951569448) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972254741) (lf 134702523695130) (lf 48933972254741) (lf 48933972254741)) (node (lf 3490073) (lf 7969786163542802956324) (lf 3490073) (lf 3490073))) (node (node (lf 95118293049477) (lf 100067101294616) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107859607) (lf 105565330948150) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034212558) (lf 1103503968455868496) (lf 15034212558) (lf 15034212558)) (node (lf 3473749) (lf 972888582535184458) (lf 3473749) (lf 3473749))) (node (node (lf 5704425477) (lf 100066027552808) (lf 5704425477) (lf 5704425477)) (node (lf 13758931077) (lf 136352327729258) (lf 13758931077) (lf 13758931077)) (node (lf 1892581) (lf 828743704692031500) (lf 1892581) (lf 1892581)) (lf 9060024331)) (node (node (lf 12013854883) (lf 125354795417700) (lf 12013854883) (lf 12013854883)) (node (lf 8707854107422429315212) (lf 8855464099248444571744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 8191147083631627206676) (lf 1859795) (lf 1859795)) (lf 131948911853575))) (node (node (node (lf 2483101701) (lf 123152416636935) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 112163072344140) (lf 11745452199) (lf 11745452199)) (node (lf 5570617367) (lf 1103489671985922086) (lf 5570617367) (lf 5570617367)) (node (lf 3522857) (lf 7305703377987562766374) (lf 3522857) (lf 3522857))) (node (node (lf 647215) (lf 1026920777309929496) (lf 647215) (lf 647215)) (node (lf 12819194011) (lf 1008906378532306998) (lf 12819194011) (lf 12819194011)) (node (lf 15101305041) (lf 7674512142180183867400) (lf 15101305041) (lf 15101305041)) (lf 3440993)) (node (node (lf 84022336846697872777953286) (lf 123156846313568) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1712327) (lf 8855446073854818779212) (lf 1712327) (lf 1712327)) (node (lf 16175177957) (lf 7453223273088327909388) (lf 16175177957) (lf 16175177957)) (lf 123151744958475)) (node (node (lf 125355399856260) (lf 126455380754472) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040730831) (lf 9150666050922397696102) (lf 16040730831) (lf 16040730831)) (node (lf 16712130745) (lf 8781623037976501747732) (lf 16712130745) (lf 16712130745)) (lf 11543592971))) (node (node (node (lf 13221798021) (lf 1080990361923141643) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607919) (lf 1008922876307046484) (lf 132504104607919) (lf 132504104607919)) (node (lf 136904298930389) (lf 1103489672657010736) (lf 136904298930389) (lf 136904298930389)) (node (lf 3359031) (lf 8191291208715307974694) (lf 3359031) (lf 3359031))) (node (node (lf 3288473609) (lf 1035940071326973976) (lf 3288473609) (lf 3288473609)) (node (lf 12953526449) (lf 9150666024534118629430) (lf 12953526449) (lf 12953526449)) (node (lf 15504007363) (lf 7969741112153366380552) (lf 15504007363) (lf 15504007363)) (lf 3441003)) (node (node (lf 10537361549) (lf 116561118724180) (lf 10537361549) (lf 10537361549)) (node (lf 99739700883462732043010058) (lf 1117009263874228308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960495) (lf 7969903243938975268876) (lf 7449960495) (lf 7449960495)) (lf 11544002695)) (node (node (lf 819750800901554310) (lf 126456722931752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12396716473473078771728) (lf 1103503963624030216) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3227907) (lf 8191147084731138834454) (lf 3227907) (lf 3227907)) (lf 12885639175))) (node (node (node (lf 9740061028098481635332) (lf 125354795368472) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466531) (lf 1117015864433901664) (lf 1466531) (lf 1466531)) (node (lf 14832738461) (lf 1103490773108179006) (lf 14832738461) (lf 14832738461)) (node (lf 3342663) (lf 8781541988576371720240) (lf 3342663) (lf 3342663))) (node (node (lf 10134659219) (lf 136347495645208) (lf 10134659219) (lf 10134659219)) (node (lf 15235375299) (lf 126456722931802) (lf 15235375299) (lf 15235375299)) (node (lf 1612349146651181126) (lf 7969885227341442498568) (lf 1612349146651181126) (lf 1612349146651181126)) (lf 3252619)) (node (node (lf 15101075601) (lf 1035944472997576788) (lf 15101075601) (lf 15101075601)) (node (lf 114912724082885) (lf 1026943867054456922) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194289) (lf 828752501322055700) (lf 16175194289) (lf 16175194289)) (lf 100059182333963)) (node (node (lf 11745452195) (lf 1080980466318344232) (lf 11745452195) (lf 11745452195)) (node (lf 8855446076609906966672) (lf 134702523645972) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3178765) (lf 7969930271034297679894) (lf 3178765) (lf 3178765)) (lf 954875276826345483))))))
set_option maxRecDepth 524288 in
private def p29984 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ba0a2c06d028902a604680a8814f023405340ad811a02b227ac5a909e910d62d58434886316ac218442d8b5610b2219c5ab0865170e2d385c29d7f023c761415b811e056a326c06f1d7d050603681408107013403680828c8719343214f558a920e5a334c4b903050cde0388336885710ac09846658d7219a231ac23100ce05bc1678f550c6a1bfc33246878cd61a1a802c3ef072d400e2ff86238e1a188a800c52304dd3ffe019832c9ffb040401b4ffb835e3b527fcc195048e3fbe0378fee9e9701bc0288f4a9fef06540df460d848615ba060c60d01813fd6026806b01053bfe0288efe9fe703cc1dd80d49f230ef406a41419f2205020a1c06d1f22050a7dcc23d1f713fc62b983dc9fdf14240f04fed8cee17ca2f3c0630116179c7e9425980c609627f5c6f90da93fa62458b829fcf08ac7aa4fe581e63f8a341c70f0d053f8e048823701a90da604983688c0f018c06086070e1a17cc03e800503813f8613280d49fbf03bc0c1436d81260db27eeca210ab628927edc06f0472035236ec6dd0e221c5c2e74fd9894a0f7a7ebc0ef01a9000e14680029fab0fc406a4fcd819209ba77bcfcd06d909660f682591dee3d527e9c3a500c60ba419a4fd180c60cd27e7c0c10c0e1c3434883dc9f9b00a406a4fcb8a4615ba1fbc3f701a93f2607380d48c2318440604fc78bee1a522f0c0630bc13f1630380c09f870304303870d0be601f20e0c1c103a51be638886f90b1d3f062c2826e8103018c0404f6380c607ac01f80789ea317dc32746e79ea2020231bc4a5093901ee031807a8023018c020807a8007018c00186b90c6e074400880051ec5000e03185fb0c36000a333c6e70ccd3efe2c2826c9ecb005c0608f650bb9191e35c86469f7b01b40a146738dfe19ca7ddc197043519fe335867e9f7315fc1374efb82ca3bea7dbc0570412065c0dc46098c1203027b3c0c11ece05527b5c1951ed53ed62da82b69f6703fc7d8c06d02813ebe03180d9012e01ec7d6c5f70c053eae2058fa9890a11b2378c06f0de13e9e202842083ef02240fb4fa580d6013c7a54fa385be0aa27d0c6970cd618127cfc0511dd93e76441811d13013e6e11c81de8c7b1bcc31e4f99880a11647a145ed8bda1a82378c2390de13e5e38b86b18e221ac2783c4ab1e0e16ea382c7070e09183e30780c08d371c4434d4f958916174a7a7c0e71e9d1c4e38a87130ba5184e309870f0be93e4e1df80d48c6303943184f5780da3d5a7c8c01d1e95190638686409f1f00ec04c4f8d832213f40ec4f8b8dfe18d22fbc6ff0bed3e2607884c10311180638786008c97192c12a4f879d8e1b1a7c2c4e91ebf163c7af86c69efb1c3c3214f6f80ce3df233dc0c10132181c38685fe8c63023402680a68bd30134027816a8bcf19fc06085e90c21176e31886370bb6179c2f9867d1edd182e30580c08bc30304303860b0bb617842f9867b1edf3dbc03e4f8381820cd43058f818dfe19ea7bfc6370d7219f27bec19103a53dee07d8f74800701e4001813e9ee73dcc0604f79812e094c300864d8e1e19327bbc093077203527bac0c10c1a186409f4f738c1e3dc612b86518bce19427b7c00706693d3e04681651e9d3db603c8f5181823d442f94f6b848a01bc14d81de8c531b9c3144f619ec218c27b4c70d0c61189638786248cef1c3433b4f678c4a3d963878608810703940414f63827e01e430bc6171ec31c342f94f5f8e2a1bda778c0931de13d762f386369eb71c5c7acc7110db93d5e14e8140838318dc06085e70c1d06ee0dd801f03813d560c881d09ea7094c325c0c10c963d4638686069e9f015405346f1832a077a2f5c5eb0de13d3679f85d09e9703ac0414f49878e128a2f8c7130be21c042dc46638b560c6c23d842c8bdf17bc3314f47833e06842d24f458276072c6ea4f4388461a842dd85ed8bda1c2a79fcf3f0e253d0638186578e22195a79fc5f10e0216ea79ec0d309413cee2d785a70562170a79cc19b006d3cde25584030d7e3cd634e84229e67065c02b81bc8cbf1c5432f4f318d361c4435e4f2f881611b2796c4550b753cae20284229e5304ec1484f2784ea072c14746fb8df6163a34ec7070d39187e2f6861e9e4b1a64357c7150d5d3c8e35787150e013c8607782689e3f1a64352c7150d493c7616182c504fe0802133c26704be035278dc0310066138a78cc4511e2f04ec2224f158b263b62789c23f04013c4623d8545064e0e5a787c30f002e19bc38685d89e1b173c2ba87130e2a1baa785c5b71e1312a4783c7050e0e1afa782c40308413c0e0cc8197058d3c0616182c70122065c12082009dff01ac076808286cb0bdc1b24efd81260f0417b836c9df703fc0934ef9824e00c40df4ef78c621c343254ef58192060a30cc6e70c313bce06680d1006d066e0cc819b0b493bc61e1836c9ddf0f2c06a4db59b7a35d421e8db4895b121c2564eed81d63bae03580829dd311dc1d04ee78a92172a772c0ef05be09ba771c23d0ad90d9604983c106c93b8625f85ca9dbf12ec76ec3bd093d3b6e22d85ba9db311fc2e54ed786b614ea76ac5b909d23b4e38186c98e221b222cac5951da31524767c4770b953b361ad84709d970f9c1fd80d49d9316e42e887011d8f1c543894ec588a616ea761c10f02b53b062088413006d3afe0ce823f03cd3af6242840b08d5) (ReplayFast.packedGroup 6 0xd6c29b511386b611aa888c4571e55443e201844d084544361ad853ca217413c10e51098a86086a883c21d220b006c01681bea04b00ec81251038dae1c62880c23f033a078287fc23921ed43f602c80aa8347068c0d285a4a1f7121485650f98112088c30750f7832a078287ac4b9094143ce033818d0bb143c604583af0d0143be11881770c1503a6074820501551c4e3898700a1db132476a50eb9da616e2874c4c909d5439e1b983711a4543968308538a1c715dc870c5eb0e11437e695814b1a2543767cb846ca1b70acc2e14f8f81e2039c694466b85b63e3a324c66b0c91436602d812ca1af05b407d8154a1ab3eb404b50078092401a869c09104820352868c24503bd184e20f807b0c260482867c5dd0be9433602f84f3037d432e02f8036a193137c863c5b10b4943161308549013a086a321c22304a6190c0fb50c38a72430616490bf83ea0b0285ec6b70e3a42ee2a885ce84e3084c07480aa84d709c4063826aa173059c2e550b785a242d613c82c09dc70f2c77150b386e212a2858c699215f3b1c2e7507187ae3c3279bc44909163cda834c4c709d13e16201844908453cd621c84229ccb154c72848638aa6399242fc50110b71ae436348518d9213a241ec4c71f09209e25587738d861c72098c475085904ae098801d02551d1e3a38772902f15442e847ef85923e523a3cf3510a241a441e84790e8e209c3f78863010e022c044852d10be216c84684c90dbe1b8c36286b709ce4154180881720e210b2834c08b010e209c84286b50db641a479ac7ef0a56218a3a3c827088e1fbc43190af107a117c3a38817023a3cd2857c447010e022c2439085215b1ac435e84aaa157090416b50a9879615b2853c4e7214b1b1436f50a38d1a0dea850c4870955427e38185b8a13b1a6c36484e70b12108284dc49308e5426620190978d36108284ac5a90b95422e845908ca1270c8421a50918d3a1082843c32709e91fbe3b99087107a05f43f7508f888e130a846c5510a75422e3698688a1131af42545087a10e116c3a35087810e022c2db87030d62421c2378826a10f121c4135085890e11ba838c087011610048384f35810e022c82a84051e6a1aca841c6710d25420638185baa0ff0c04273507d824a10ca83dc4dd09b600da83cc3cf095141de22a842106020e841e784aea0eb022c044853a9fc309747f050738b22172a838c471104d41be0bd80d4a0db1174261506b84c6161a834c85b20ca2142833c08b010a417a832c08b0112415a831c5b720c31c1436f505f87ae0de282ecfab20b71acc82cc7050b75415e264853ca0ab10142384fc9811a3f227f5cfeb0a01383e02c80a89be70da41b682f11dd1371602d81be9b8337040b68df29b8337146e081751c1d37160b9816f02ee37126f9c17102de37ca6a6c0e101b2037c6a65053866a3fb403e5051878e3afc0bd849a9f2303c47c8504f8b5206fa826c60f20971994167504980820cd47f6807aa08f11dc0ad801d0151013602680a8a08b041c7d850438a920e7a820c0dd008e404281fc5f300f940f625e85caa07700fc03e45138066040c08283370a1f143c28985a4a07303bc7a7816500aa084c0548131206f11ec81ac5ab0b9540ce23e85ca85f70bec17c85a49ecf02241168f66a0633d840e9502f8dae40b6359846aa0573d840e84fc181e63f02814c3c7066d409e01d8377204b01ec7d68098a0471a5c1ef502180da035280fc22f0c1540762a085caa03705bc0aa501985ae405e13c82c6a02b005419a501387964022777c2491ddd40461bb8098a01f11ec217500d8a0e0cda2c0c5810b95402e2d385caa01309242b65007883e04827f9c2ef066d3fc601381b89fcf13dc19b4fd1842a172a7e2c5f700f93ebe0288eea9f1f0a2c1594f8d85ca0cd27bfc2db05653de612482d68d571aac2c74ef982d2172a17ac2f505e6169238ac057042a0e540554711809e3baa156c6c30951011606d80450e190a96152859d05591c3e7bf83348e1b02147bc467b810a19ea0e0c06703811c1e0718ff08bcf0eb42f34259844a09622edc0690bb51bfe07083da8dfb01a47c646fb810a3eba37bc05b1df1061e07781868de701c47f946e9874e3f42370c0851f1d01f6031807c80f3018c03c407f80c601fa0aac08702a9074603381d082af021c0ab433580d20cd204bc085012d0d86045836083ab019c0ea41d980ce07620e9c06703a5075e03381d6827f019409f435f81160d7a04cc0850131026e042809a83f302240fc46d78e0e1bea365c7070dad1aa638386a88cc31c1c33046c58e0e1b2a345c7110d15177e37f85de8c2b1bfc30a46818e1a3f122ecc70d0bb119b638686808cbb19b432e463f8cda18fa310c66d0c411b0e36286c28d6f1b1435b46ab8d8a1aaa350c6c50d411a3e362868e8db71bcc37046d98de61b62346c6f30d191b3637986cc8bcb1c542f246d38e2a1b6a35cc7150da519ae33586e88d2f19ac34b46758cd619d2317c6b90c5d177638785dc8ce31c3c338462d8e1e18b22c7c6fd0b1d179637b858e802f179400b45e38bc6005a2efc5df002d17762ee80168bb3176400b4f9b80ce3f9a789c06f1f353b0e0488f128157023405541df80de077a1b3c09306cd0dae049836a83cf01bc0f341e380de078a0f0c06f03c1079603781e484030244100442f8b56)) (q (ReplayFast.packedGroup 6 0x542ed51578322455a8e4c30721d1471e23a842ea38b243c471830711e1470e83484e909922d22072c2c704063c02026c0e50099470649c8941060e24ea8dfc20309e6065c0de51bd89c200da897c2e706e20d7a761c19d1d8538fe71f81ed225d46ee1e1849e9eaf041c7ab51b9923a06bc4a051b782c2056a8dac0ef03020624134826f0acf11e442745658aca034c2b3458b8aa6174438c86610d960a3c2c5850090bf131c834855310bd46ce11c81e0a1070e9c1728377008e03742268451061e420c1ed51b1889a11442298b68a35f0e9c1bb8047027219ea3ccc7990b7145d627e9174a35b057c0545097880a425a79fcf3f0b9d20560c68814a35718cc0e851a99eba074a25bc4b7093546560dc84f4a1f307dc32390f8a32707b43d1519182fa1daa3cbc1730f2d44be0f58e1c9fe300647f850038092400a3c4d0e10ae90e4e1c98788a0a706340e84f6f8aa613fa7b1c1910381395e1158f6e99db1c4c2dc484f8a86172a40ac1e922f11f5e06780c504dd1f5601280190b5604b23e9cd0506ea32ba3d0c5b70f33179438047978462000a3c4c3950b951df62a480a507411c8636184aa822f045c8c44015802a001482941178f12170408b4305898e139a08bd191022e0344067806f0a5a14ac292874d0e8a0c143a48569225d0c1608b872901a2006401381eb094206fc7144117822e01b43c485c100de0b4415241178f1211847b181171cae14ac3c485c10a5a14941a4878f0f4239f41ec83d50efa213c3cb87210faa07240e2806d00d601846658ced027204d418683051ec91e5e036806b0276332a3bec06d00d6461466541179cae3d8c2958789088e0184070852d0a4a1e3c2018e7d0fa601043eb871f0efa1e5c3cc807d1e320c140e685f30d4e176434d81171f091f5e3d08403109e07b40f58f1f0faa41a436386c90d4a1bb422184fd0aed1e863eb87a08f1f20543c747d38806108434f86990d9a1a9478c87d50efa1f4c0f590689ec71e242e08f6300de01b401280191ba6051c0968d8a9ec701bc0358cda9d6b01d47b2485d837e1f3e2a385ca8f13462479d87cf0a5614943c4872d23311e263c4918910ba1f3c0378019004e464c0df8eb51c2a0b7c0f78e409d6b07ac0f682df1c3d1e263e78e57079e01c403587950e520d5c296852b0a4a0c043d087970f320f5c263878909ce0c6c367878f0d420474213485d8f9e01ac8ca8d0c839f3d8c2f981cf0d011f3e8c48f3b1d6a1f3a3ebc7d7039621728d3c43d1b8d41261729048a34b06bc3f44e3f9c2607bc71f484f8fa6072c42751a383d207ac67451a19ea209528cfc1ed029a35f28ceccc9029232e28ccc72900de006401381bf0e8206bc70a518f80de01b4035918f198e05346b5518f80de01ac0a58149196d463613a81af10791f3e038806f00da0064013852b037e1f3c3948741035e371c21e8e128f9f006401381bf00de01b422887cf0f2a20d409d81af1b8d205640a81cb0f8d395e8ca9199231e01bc0368019004e340472b8e011cc24624158918503d6466c71b4e579cae4622338c671061d462606281889caf01bc0368e571bae46641588eb58a4a1cb42288e7d8f9e20ec0e587948e5b1ca48c4872c9caf463c680919900e201bc21e814b1cae39f415887290e5a072c8c64e7d80e210f475a918f1a02052c394806f00e2395c06781ed1f8239f2680c07100da01ac6868ccf087a34028cdc52b037d46668c79195232f01b40388ea71d3610f46f5519581a212828c9c0d100da46448c9814b094237aa8c9c0d109423a9a8c8c0d100d6128467a518f81a212842e0834f1d493aee2a98ebaa31b14943a2518ba15e1aea156c2ad0e3945fe8bf8f18a313072c3a25187840609a23b5c76b0e491ee60d787b8a30b1ca409d877ca30701bc0358cdb1c7a07bc7084e1b83da07ac70d51818032009c0df517f8d4a1aea78fc40322fa3c7c78c517d823a3e128bdceeb003e077a8bcc2250381176e2ed81d2a2cb167c2d181a6a02309e4161500381ba05c42339011200645928bbc18d22eb08cc0e9517388fa10b205fc335017e074a8b8c3db1f8b3f1434a516f804200a401780351d8210c2342c3a506e20d7c18786730d0945b628690f6a2d703240c451698192031c2b7516785e20d9a8b2c0f902ad458e0538ed9015545862338156a2bf01940ba860ea2bb0b6c160515b81ce057c0535159803e049a8abc22b03b1455636d86b4a2a73ef4157515190fe04744be476b823a1daa8a7cd811b0a10f46b4514d80de078401680d4a297118433151498b160a228a3c4c909cd3d068a386cd09d2162c2dc8f410511451e38485b8a28b121c8a285890dba14da8a2c487217a44f28a1c1af0512196432d86cd0d4213a42c48422a283162420e84eaa27f1a3c36750a78aa213248538536a27b121c235513b8aa243a489cc4c90d8e1b4c29b51378a9e133c29b51358a92029410d4fff803a3ffa899c2e1226309342bb512f8a9e3942896c113051140c6818807c9bef1a6469bc6a5088934ce6fb8d3706e234ca6fbc37306ea37da895c13b1bd542461809090a25300b40ef51279d8e1742892c58f0d421082891c08d0056006c047812d02d5448623f839ca23f0234048821b042e151c882511d88ba10b288dc6cd0cb14426046809104c6442288cc5c90435445e26484e8a22b) (ReplayFast.packedGroup 6 0x3f2c0c392110b5248cc7679219130148ce2d4923d246648fc767908d0dbe1c149208d3f237e147c4ca52419e5a261a91fc98d23fa3b3c4cb5233935a48cc767899aa47b26ac4c791bf2477147c4d3521b8be2488a8dfc55b19c2486c36d82c9237d486e20284cf19c21b7c37186d70d6e09cc90d9054a46f483c35a86db19c2147c5df5235820e056a918c58d08453c9675e8f251f0948460c38fcb03f60d6491c81f5242211dc2e59237247648f491a8477246148f64c885510926329a91dc98303ea25ac4d0898f0992101429e86df0dc61b5c35b827520aa25640a9901185a2404291cc3c50ad548de4c089ad131a101422585bb0e061a6c7ce8422a463111c1f684c2a42348c49089219a43225ea908d2111336476c4cc5211a42248cc22a9235a0c64232919cd3f1321484690889a0a4632604917c997131a47f44d6522da0c614f2915c2c92437054c1614187830e032490d46dda41a2dd45ae8ce1090e1b72914c15305921b5c13982c2a44f3d64912c6ed0ae9488e2a985cea44313248ef521f835e41a2908c4c90a7a1b8c908898ea43b41a42bb81e90a01486e2d385cb08ee060a90bd21b16f1061e2d385cb08ee0e2c90b8186a437154c5b9418786da00840fe852b037e061c10f521786da00a490b82611fc5485e90b821ea43325e469f8982a42f0db401081fd233548562a8855b174948362a8855b16e93f2e9068fcaa427132429e86df23ae25b2791c5b7080a3c8a908c6b7241f101489e51fd880a47f489e520d819247e40c0520b880a41547928420a3df13248f784e6a413156c764520780be06fa7e5c09306da00a47f08fcaa217481c5d54fcb86da0bc417f8fcb0b5213d410492090702442a904c58107413f2e0fe836d004206fc7e55207890e2e5a7e5c21f070a3f2a791cf2322793f3e0718fcea40b121c676520389923fea900c021037d47fe1f98df2a3fb3c8c2dc51f983f6024c13191f706da00a401082f123f2087c8fd838104c607f488581bea3f70fdc1d051f984c647dc049809d01a947de1f291f5878a161a837c24120dd47ce22a8426a3e30fbc3ba51efa14a14f28f6c5511e7d47ae24584aaa3d3065c27a51e7819e00da8f1c3ed23ab118c2614f4d8aa23d328e7c6db237f1c6c2e8517b836e13d28b8c5530ba1458611b826ea28b420434d8f59084244be2c4853ca23b0cfc28c852ea217161c121851b0add43be18f83a0a137090c2b54fcb8b0e090c7e550678d861b8a823c0e122e13d9e0b78f668e1b036c3865027878a0db27dfc5c522151a1617386849cdb019c87745138792144a70cc3ab0e0d179e07085e684b3037c12c4d5f8b420b0a6a5c23922f534fe2a891449a7b05c48b0484384763f5a41bc479208d207e0798fbe8f83102c84d47bb81ba409a37ec22f0df91ed601d86fa8f5311d488e419f833e473a3bec05f237d1de61d2912e8eeb11fc3be4761820e3ef2370c0d90dc102de1c6820d016d0de62a1854106f2032440f43798a820da205bc8431c3202aa057c7610116021441b87750f761ed46b087790f820214044808b1a8e1ea40578001016e02d42a3820b040e215469f8d4b20ca06bc12a86e30c9e194c34785f70d2e0de403e83df195a129c1aa8d5e8ef31eec3da80850116150c29f8779037634fa3bcc53f0a861de23dac761106e1ed469e87c09cd70bc42194d3d8a7e1d8441b87b50f761ea41b78085011234f4733c36901a6080401a836a9a7b06ec3bc8d3c9c33007c010820101a60d9a670c4cf0a7920b627e85da8f771d8441b882d01ce1eea423c0870116022435786d320ca14f4412858908e11eee3ba88470f821ea41b780ab00aa43f42e48087011614fc3dd90650f621b8c35b847120aa100421987ac908f1ea42e485c5015e000405b80b50116021404485470a863f44109820d10aa39b470c8e6720ca06bc37182550d1e193c32983790bee1a5c03e83df19c2129c1aa8e6a905b1d8441b87a906de20b40648368905b1ea41b787b5103f419c05547798ef206bc3dd47b58eea1ea404580850a8e150c42a90650dc61a3c1bd8379060e0f3c40f8ec5108e1ed4243882ca0cf00841b54ec58b9241b2421c0c70192080401a8366906f1d8424187b48fbb0f2c12180d48f6b1dd4043808b0f6a1f0429f87bb20ca1b8c35b846f0f611ed6043808b0a8e150c42a90650dc61adc237882c8eeb21a42a187be8ee30f5c25447618ee21d843f947718ec21dc442187610f52419c34486af010e022c842882a8ee31d840be87748bdb47842f68ec48ec31ea42e48087011602143b0854723aa1b7c37187050d1e1adc833837b06f20c041e787b50ee20c1c3ee8837101e478c216840108e2208a8f1c44723c616ec42548378b92130c0be844708c616ec3bb47dd8b921f9483687dc8f6b475436d871b0aa2120c2e74761811602243b087a7211a1b8c347906702fa1ed23b8c7710fd605f441b51e5832a077a8f1c463106e0c1c230880e8f53478c2a385450f51478e8f188050a921eea8f1d1e30a92202483284c90dbe1b148ef878aa3c71efc83284c90dbe1b148ef8778a3c3047488751df835e13a28eec08b0112476e84691d98dbe475e38285b8a3ab022c044908ca3a708e40f2463b83e641a4364863aa3a300c400e81bea39f0a5c0f151cd832a078a870c57921c216f28e5c0df0bb7))) (q (q (ReplayFast.packedGroup 6 0x338623b83f3247a438253cc35914f22c149458b0c94f30d649478afb14f2427c26784050d623d6437c905524fe3382947d1fd14854a2e90784870d6e1c7458d923f8ab6173a4f2c52906b2279491f928b150a163e53a84052506132435a86b70db6415c0fa90b7147a09d42c7528b86b24a1c9459271251d1e8613a87a0a51f1324946cffb13754a2e535835908aa16ec3818f5924d6148c5375289860e4272943ca6d23fa29da938c4050992483c24386b30d6a1adc36b86db0e3a09cc82b90c10ba549861839241a4e21a7c210523f93ca0d645218a4523fa293a791d0191e3927964f2826323ea061c1b4437fa26a07ec1bf4187a1c2061c89a49e593ca3c8c586835921c2061c052821d03522c545829287241d3c8e791835921c2061c052821d035243b491f8b7e9e470d648708187014a087492081a921da2bf24f2c3591e462c3458a8b05241e1acc3628aeb13ca4722791cf2315f620bc4654f2388aa3c8c570cafd0992498457052878d661b14874830123e13c961ac8a711e4a29ea942c3f306d149fe0fa927ea3ff499c934836ca3ef024c23b91ff0b96034c8fb859705ba3c74160815b00620802941ca75241e29fa940c0e7014d47fe1b6802123fe05fc053514588ee451293fc15324fb09cc163524b82b6492c1624d4b81da352a8a0c30709920a1c8a091c908363d7a93dc279216e0b442d782b11d860a9a93cc5410a8624e293bc48b0b9d47562e491d4a4eb1ae43805273898e3b52938c6cd228d49be1e7854d0b0d48269048942a4db49ac54551d587f24752933c0350042499a934c0d3019249a2935c4cf0ab614da934c26923e941ce8398518a4cf0bfc1789194a4cb015c05449e5835e2792931c24d04314986183925f89ce497676985baa3eb0ee48fa51418b761c0c364869b2282108292cc3b906cd49560d789fca4a706bc490524f88922e82782c3071e09491e13c90c8a427484c4b250e18a52061c91b90e10716086c10e825d23a2491c925c15b2031491e16082c504fe42240df50e1830e48dc2e58597058e43840c05243880a1e6291bc2630432086c8fb838b1fa20db42cb803302b60b1a919c38b0b951d1e28f8746a45b024c760842d085e0bc40918036a3b7124c23551bf86da0ee41d04e6b812600dc0938e6a9ffb024c216842f05e23ff2897cebd160143860ad80c900660db2844c01d02b53cb623d832920f9206e36f86c5228d1b76080812687ef1ac4844431da4822c2a0c3c18703ea0d641fb881b063a1b7479691db15ed3cb636e831d103607d492183591e5a492c846835920ae20bc4874f2d9606495457e46dd863a206c0fa835902fa3cb487091db16ce147c36e50e183ea43848978d3f211a494c5b0512f83ea2dbc5b390570dc61adc75e50e196ba49545ab4f2d82fa0d6479690e1249642340529241237e147c5d250e186b2476c0528359170a115489785ba9e5b02941ac8f2d2496415c8469241173d3cb6870908d0dbe3d6438286ed249e3cb45bf50e1971648b45c2431d903611fc18e90e120162be2870c47f06b2402c0be8b7d16be34fc5b4431da4860c7440d81f506b24384925908d20ae2c4a870cb0315fa132484686df0d8a477c4ec431d903611fc0fa8359201605f4870831d2496423491b8bac863b2e6484685511eb21bb418e92330ee9438623f900b06b24384925853d099242345dc50e188fe402c1ac8b8d1732132484686df0d8a477c505507784ea0a2240dc81b20ee438457a5245863a1dd2870c81b20ee438441788d0a1c3206c580907782fa41dc5ad8b65090e23bc83fc45b1e0d41de052817d20ee41fc202925ca0ef02945ca8b8308aa16e438190770cae1a6c2c688fb023a0a248f981a90602087c3ba824d079e438283fc82f120920a60149244903711fc40d882920162dea414c47f1052402c58f4829880a11fc1ac900b02fa496240dc47f20162e5a1fbc18703f607d41ac924310360dfc1fb8829248e2bc40fa84c90a7a1b7c37186c50d6e3af457783f320fe1dd2923c0a506b2492c9209057247f20bc23f8f99088e24048a2c3f309853e662029246905f04747cc482986fe11fc8058af906b2492c82b847f20160d64414923f174120a6243920f0d621af4255845712210fde0fd837f07ee490c4148aed08fe07d41ac882f07e61dd42618301088e4512417c1f506b22bec9168afc86ff0fdc131837f23ee00a41b6482988fe402c417837f1609206e0c381fb07ee20a492f881b06fe2bd292fc47f247e101423f80a506b2496c920924708b2241292ec45520ee16f292dc40508fe402c1ac92599756121c89e86b10d7a12ac22b8918905307ec1fb882906fe2c0292bc2bb184d44be38190771eb244ba92ad08d24a7493c928c6d30dd5492e20280a508fe0d6436f86e30d3a1adc82a815302d6044c21283010eea0ee4925524f8aa2429c2ba8301079e1dd2926c301228d48b6264845524590fde04983c506da00a417883f70ee9492e1b6816b249300cc010812ca48f16ec381869b0d62108c82a811302a605aa922c0d106d941de23f87030e161a6c3619076a48711fc84a5241880a11fc90786b30d621a7435e9076a47f0fcc91ec77523f70d24261437f814a11fc049826320d647dc1bf91faa4670f3c2ba4799899e1e6290cc42524231a843674fcba2aa11c20c3c1f506b2) (ReplayFast.packedGroup 6 0x3c742a5903312893c761ac847b1e3a10b42238a711e5b16f438186b11d793c761ac85a314e2475c26b42ff94f603f42af836b006a008417e82ff05e246542e4842d088e295c5388a8d16170f5c389c5bb0e161b0c24384a88abf151481b418780aa029a07ec093030e16ac414855f23ee0da41e283b901fa061c3898543108e2c2c78e8f2d20153c761b483c50772211c58f4b0ba3ee0da41e283b90e26211c07e8f1d16153cb623e89689e3b0da41e283b9108e0dac0108035105203f40c3835912d211f491684470b761c0c358912e8e2703f4389852d151d1c4e8fb80fd030e29ec4a2836b06d2034c17882fd012611f42198f1d059229c445784870e263b6a791c541201503f629680fc9cd706bc4dd4b0d8916163a07ec1870b56024c41480fd0abf11d48fa836906d6034c01a803300420bf4178855f1e4639aa07ec0fd23ee0da41e283b906b23cb44238f990a462c327ccc84716092c36586908f16353cb68fb80fd030e3cb41b582fd05e211f4219836901a6024c1ac8f1d0592148c8708a8a9e3b057478e4f2d81fa252277ec1af13892bb62438f06865311ec050832907412b8623d80931e5a00dc17883a102c610ca4f2c2c70586090410040fd9052061c57091f506d600d4019802105fa03f42afc47502fa39aa07ed1f506d600d41b480d307720f144238201216e0bc417f82fd05c6008457688291dfa16ac1ac90eb08fa48b421985cb088e044c057884722b613244238f990b763fec38187010e0a195c7ac865f20ae14dc2af89e504ea1be414481ad036207dc3228f8b1cae0a4c03280fd0bbd279651b8a31146627942ce84d6a2b716ec381870514da29dc7ac84d724d616744f28a80a1d747d41b483b9078a211c1b5803501a6080417f80331dfa024c0ad8f1d20220b1c164859d13ca0ee41e28847241126fe0d789be95c347dc1b582f105fa00d41b480d3030e16ac0498ae108ea47a4791c43302ba172c2a182011e452b868fb836b05fe0bf4010803506d20f1406988291dfa061c1ac90eb22b611f4916844723aa3e6484080350b563d6482b81f515c21ac475e8afea1d747dc1b581870b5647e423e884f21d547fe72581ed19e143ae8758a46a3f30d644b1896512c2146c243858f12cd475626491d4a2b713248ad51f7830e47d62a090369d8b0fe476251e9819206028ecc113086547567fd89daa2b73fec49051418dbe1b2c280506b80be016c21944d7890e1acc38c908506ff48ac2e94187830e135c532818709ae41ac1bf8af4a1d714fc933506b830e135c532818709ae0da41e283b90a8641ac57a44d78a5a135a870c55b239e49aa26bc52909ad41be837820095db14fc1b4836b07720f14835926689af135c0c38aed06fe29a41bf81870b721c0c3648a61244226da1bfc54106fe47e491b437f84c615041bf4aed89ae061c77e836906d6034c1dc83c5006a0bfc423820115da211c5344aed87720f1442390b701a60d6457689e50b3a0b1c0a9909f0d621f0452e4aed908e3e6453148478a8641aa26bc187108e135c5768aef090e0d6428d858f15e5423e243858e908f061c4238af909923fec4eb4f99a3b249aa53cd0eb228d211e0c38af089af14fc42384d68b1f49ac7ad923e89af14fc8ff4379835e26ca18ec3072415061e0c3831d23aa061c2a083690772172418e854306d6008429f803306f20d6426b89450986111c2c78a71025a05ac0a9920b060e295a2c7cb89176e20bc48644d7830e17242a183790a820c741b483b90986111c069836b006a0804010803306b2135c264858f02fa148c93c8307228e497c36386d324d9163e925812d02d6054c521920b060e28fa26bc1870a8614fc5428a6d105e22aa18ec52d030e150c1ac831d06b2061c2a1853f0a820da41e2836b006a034c10085c509ae29e485b858f1f32101493884c914aa28cc18382750bca450434c84249f3329ac22a8a5314620c1c13a85bb22821c0c34d91f294f300d410082ff05fa3bf453c8ae1a48e0b5c160859d13cb077c28c44d7a50e2a120c3c52d09ae061c4f28ae099c304742114ae195c205f44a24ae199c249a457049e589ae061c4f28f99135a05f458f4f9999c20d64417908f08ee438405284c3088e3e62847cce106d20f1483588d093cb26340be8b00830f135c0c389e4a0df13748f449e586b20c765388a7b23fa2a3a0c3c4d713ca061c131831c93cb0da41dc83c520d6279218ec35909ae48bc0528b01063a496a4f2c35916022c2c8fe8b1e89af14b44f284d70b52211c9338ecf06d5211e2d48ce10b9611e423b836906d6034c1e291f500660bfc178906b2496080c27a44d793ca338442384d699c30ee494244d789ae2b8406980c923ea33848fb893689af3bf41ac836906d6034c06483c523ea00d401982e305fe080426b8a4f02fa252226bd06f09ae42dc789817d02b60b1c162859d0592146490444d789ae111c2618479249541be134817d127933860be826895c320a4049836d1be60084073916322b6029c2cb82c720de0b0a423c9e519c20d641b4836b01a60ee41e2803305c641ac4238b05080a2c54575896d24c211e4847484795c2135c22384c308f2492c0fa921289af10142dd90590e061c04359869b108e11ac82a8423092e047c08c828502aa1be431484d709921f9c2f14ae195c2111c261847912c1)) (q (ReplayFast.packedGroup 6 0x28fc933848724f6051451c88af08a204ec78f8e0108c22992933ca6f093a28fc0ff8487099211fc791927b028a4a140d7828324ce270a943d10321754a1623f8f23090e49ec0dd90ad1b9e28ec09d88b0a4f3121c93d9279035e22244d88f1f136d49e6243927b215a28ec4588f1f14cd42b62a885cf161b3e1c88b4a6f891629c426490ad14e649e4529852514de2c3491f87170e3a1b2436188a708a212a41b884e6a4ff1124782527988fe3c8a856c48b099242ec38b86c924f117569348f5b0ba928fe51f852d14993e6622890ad1d7928fe7cc8a43147e1aa4525527d890e42ea93cd1df137149c60a38ddc9f333e640a9847f1e4629342458a43149642f47d5526d8aa2462e8c584aaa4cf42ec20591029f33499c2ce82790502436c2308f98a39f473c934c4c90a71499e16381f503fe14945238a4b0a5a132493385390ab6154458c52678dbe1b1492fc379222d496e267854f1fab072c2804f9988fe29640c48f89025a05940648021063e0db41cc44459f3211121f0c3e11fa9492e82a9247a2aa14da91ec03508293aee2058eba83472794163803103453aee2428ebb1f5548de17d8336834700d420a81a2a45f484427650a3a1461ad2916c0550259449620191249bef100c6fb522b8796126a909c10b1f61418e83184a8a2ff45fc254520b81e206228fecf991d7947e61e18368a3e71544796439786b20c041cb51d59eb23b1c15651118d5e11b2859c01f006204b2855c6b30d3a3e9a84bc48b2445418e36186f4a0b701640b54a518816121478c47b185360b023d7c2c721560b0a0ffc52b03fd1e262f890ba8a630f0c1b344098e121b642804309823a44420ffc3b903fe29d453f830914b5101e22b88b286132a3c294878883ff07fc1dc853114d629745389063146209d422a85bb0e023b1c3818f590d36195c3d787b114a6416c2c48407081229448f982890612425c2ad855114de146c53950978a7217441168645831e177c32281f6a0c707fc52e8455148629c413c90b703ea425c2008589218e29bc2ad90630a71425e22a85bb0e06416e34d842314a3047445345318772294429891f8a0b320bc450466f8bb219bc1884531a3aa416c298845520b216ec35f87032166425a82dd01102a6416a859c455090e42cc8fe520983ea49f28fcc82f1151294652891f903fe29941ad8d3f0a52299a528c1ff14a147e60ff8a5e94af03e42f14531880a11545168a5704ea47f424390590b761c6438185cf0a621be22f1c1550c52178a8fbc35b241d476e0b580e70155416e22a905aa3b3101476651d787ae3b6a863c5a909b2431a8eaca45149628fc52191bf86b647f282dd05b1f5310147d450e5a1ca16e28cac27f05810a3e13a828e8047023c011906ea2c72a1c160512f89163c7a861cfbd05494256267854f0a7141c61eb84aea0df0b0c1628091150d3ed622888b29ef7023c04882c49e23030c0c44f0982b22792546c0c909352a267d58a74950f09fc140803694b305ac0738188905346fc1cf478986b634fc54841ff893a07fa354c35b1a7d0fde24283f71d7914fe0328f7a83ff0c840ff42ff8f1216ea156c4cf0ab6430c2e841ff855a44bc23e81ff14e229d4805853f0a8a29cc529848b0aa241c20ffc2ad225e07fc23e848705fe2a1c54488290aa234fc1ad8a5b147e49ec516840b0b9e1c643548f19114520a652c8a9106b614944144a8988fa15147888a89079e1b042f58a8d1db715442ba4a8da0162a42543ca8d151e402c2a28a5707ae14945434a8988fa1514788839f079e12a4223842d086a167c2d181631e02421a156c1ff225e0bfc5448edb14e229cc529855107ae122c22782ad0b9d3b6e2438f0920de3ed42a88d3f0b9e0d6c38c87051db6228a7dac48714b20d6c41490951f6a3a82837ca3f06b641ba784c487151a295c1eb88af08b63c2476d5095a02242dc2d881591d86454a544c1ff225e0bfc78883cf151229c4539855121292a2624391630b721c04763923f0b9e154428f8a88a2c7121c546851f150f2a1c8adc5531e1914fe29f900aa25f44bc535515385a209e48a9512f94f60bfc1dc8a7d14aa2b861ad8ae0a1d7100421650958aea423e8eb86ee9e5b438c2dc4e678aa615d217fc47d0a7e42520ffd1bb05fe03f41ac8e6703fe14744148b0d14dd20a62438d3f0b1e2a220ffce6705fe03f40ff8a7506b216e43818f5924d6147c53741ff905211f41ac84871a7e2a4483781ff1476163c54484d9211e0dac01a8021245a111c796508f84ea151419384f5035216e438187050cae135c14485a323b141be69f8a4c9ffb122c2278f3e9ccf0bfc07e835914d629f4570c40b092642f423541ffa16e399c1938545105211f480890b702b241bc06981ff06da008417e8ffd069e2b82238c15308e13c9620591da9e3b16bc13c82c105863b0c0ac915285ff0bfc5328f25023a22ba1dcc5a90a8a3b6217fc0fd05fe0ee478e854b151e402c23e89449e3b0bfc53d8f1d22962a3a78ec35914e210045258a8f24f6121c89e8a39115e3aee35986a91e310ee61dc832705e20daa1dcca7b1e3a0da41dc83c514e22a3452b8a8f0a3a0f5c2438ebb150d3c7623d8f1d085a11845474f998d521aca78ec47b0a8a16ac2cf841109ea0db406483b90742015c8b142ff85fe0bc418d836a85ff03f453d82ff0b56) (ReplayFast.packedGroup 6 0x124c47a4ce59c7a386c6724f1980ba04b2784c4792015040e08181050b493b1608e8f369d7b11fc8214df38b823a422f8c5f10b9d2bb616980d4947711e42e543f387e62be22a0c44b0a8100a600c802900d601c4196835686c707fc0be8362947328e440b436394960d8c2648a3a94e73fec4ff436386c6293c13c84c91366477c36385251d8e1b4c538c2ad149121b6225886c94cf114c478454188a6231a1facb7d089a246a1f9c44d11a90d8e0d1844703fe11e41fa854107e64a1426185970f5e057c1ce8df306c63bc21fac1a3088e07fc78e83f50346290422c88a0915f112c22988a490db114c47743f587ea293a1c1c3830b950fd60d1844703fe0fd443684790b36167475e842e90db111c86d43f5949613240ff847907da22bc8f1859d0b5a120c78487af0946057c06983c307320b5c18f831305823bcc0fa818b10da1324533840507ea2932533cf5b14e521b67ad8a6683471ef478c81a30b5607fc43684790b9629c476283f909460f1c2de87030d923c8c57684349e474934525486d834616ac0ff847910da3c640d181ff1e3b11e418d83ed0cc610d420884790986059477883989e33068c22e81fe9e2f124c85d4a9183ea2a42538ca4f0a5a29c45274ebd82ba1eba538ca71034607fc23c900b0a960c6c8f183ed086a3d24576cfa506ad2a461ac853c9513031c16b4a7b899214da538c1ff0346117c527486b892621aa0d1c1ff02fa068a521c13b1bd1068e0d18a4120b2290a537c23b05ad28e68609268945b154487185ba90d7102c78b41a3834621ac0ff817d03fe09e42ce88af88c6436a436c54b0b95178e36492248347068c2f1886b949e1ef60be81fe8bc7178c0ff41a383fe068c0be8a4e8e971a0c34941a383fe05f40d14445881611120d1c74b0f7a07fc57a88af15ea169c0d1815303fe21b48168f1c8f7b07fc3a587bd10d622be2d7886d880a11e41f691e309061ebc251815302be0f0c236839921221aca435c1ff0e961ef420285a7034611e41f691e30946057c1e1929524811ef60ff84791e462bdc2a884930f66173c0a98717253e0b1a3dbc5510f67124c20590dd0b9d1d2e0ff817d14851a9e06484a28bc711e493c900a87eb28ac524827514de153c7f586df0dde15d4934857703964a621f1c3f507c60352186c47d085d09fe229890083ff09fc18681ff14ed0c360ff830d04fe178c0ff827f061a2bb453645e388b622aa186c1ff04fe22bc542427f861a29ec1868a89050209fc2d185e308fa1a9c223842f085a04943d987b714591a9e35384c9061a2a2413c8a33220629aa353c8af061a29fa2f1c5e315220c3495145e395220c3454482790992297c519929714d50c36544828104fe168c45786a7061a11f42f18447085e10b409287bd08b60c543a4874b150d1ef6436886b1459178e35385e315da29c22f1c6a7115e2a3a186c6a715220c3422a8a64861b2a2413c8a910d4e29c43df87bd14ca28e420284870f4216ec26584cd0e061c0434d86b11d8e3e9c2118fa90ba60c3408c816f0bc528ee7fd89b2945b0c5401b46a78d4e2a2413c82731e3249f422784c9090e47b48818a3b23ea102c51686d706b61acc75e510388161e8278cca890d4e132413c844f1ff626c488189b6947b14dc8aa846e8d4f1324544827904e622bc51e8a75090a102c37c86a71e3222ca544ca8914f646f4264928ca37b2a244578a7e89bf137c8de50058a820c6c802528d95124a32951ca5f08b222a2950c49306fd43ae18090eaa4cf0c642194a899512113c933437f8e061c043588ec706fe11b294fc1f51eb249a2933d26715da2a2294ec15320b9499e544926708b6229a933ca7115121324933928fa4ba13a2943c22701c63d4a93eca7109923fec4dc510388061e8269bcd370e012a2688188af1e124a7c93e90b720223b0c0a991530b62121c94386b715114a1e38e8a8f247e2a2a93ed103115e4a1c0a9927ca50f0b0c1648f950e322a3c51e84c92507102c537527d88164a3a881c8af14e94176227905c95234a744578a7f115e4a1c94f8a8f0992440c2cb8279147a29d42028a6f0d661c64941927d06b62a449428a5aa20722bc53a8405090e440c0a98fa90d661a7418488b2a20740441618a3d059209d488185d2a53f22bc5274f5b8aa242ec7ad8538a53b22bc0ff8a84a5373e841ed529981c6190a94bc4050f414a561808398a527206c93450f9844643e2948c54d0a714a3e94784c9151d4a3e5448a3d14de1aca943c8af14d13b4e2db8ed3222d4a162a08ed8888b04ec2224a7d83ea14f2222c44508d922be0ff88af14fa29da93dd1270dd529f64578a7d14f540b6164928a94fb22bc9428a7d14d649ec264849308162954519835b14de40b253ed28524f622bc23f8f23099229ac519928714f94a2e205849321ba174a792c35b1e493c260188f08a50f102c2498a3e9def024c77b5285915e291293cc52d0a95499e0d789b894df09d436b4a3f84ea4a1a457ca3f03fe22bc24e848b24f64a1451a88ab08a204ec70085c11bd522be51f81ff093a29bc9339279090e49ec9428a39115e04ec0dd89c1035e373a93cc4c924f64a1493c80fd251606bc141848708161be444489b10d4e3c62945c4870376373c718835b145a04ec45152798b4e152c8199278a50b41147d8803105022792933ca6f093a)))) (q (q (q (ReplayFast.packedGroup 6 0x4bd611281d2a5e7027410f438987120cb2978c0e100214bbe0cb8ccea5db04744c241e79f6200c40f352eb823a245a974c43d087632527e5c5b1055d28f651e835b1dae16247e54a3d86b628f2586cb0d102d4396267854f21c94b9e0fa9262a5cb093441d50338b5640ca971c2fd06d9440e2d58ead8556440c7de4df39be63ab284ed09d21014b860fe82c6864f11ec193842ca5570f2c95552df8b523be41ca854721f939fe1d383ab1cfd4b760ca8dc4a5b701e40f78f50a5b3121c2e752d788f2056a70bc47d1c2d4b5602e842ca5a7102c88952d18aa214e2967cf8b0c9e094a966c47d08654ab6048824325594b2e48b844d16ed20b61da882ca593036403e50af890e42ba963c47b08694b1607884c2a5870ed40c682e50e1d423e8478578a58306bc51a5129a252035203cc03f00f14afe0188126a57b040c09352bb8336371295cc47520694ade0ce8fee9ea33d44129407983de01e295ac2310d014a9617483ad06694a1e01d807a8c87063c32152278112088c7a951eb9c8e0a3474546758cea18128e5c9511252072c4ca5197833a08fc0ef5193a4261f628c4c23904dd44de075818885ef0f0417b8336a2570bc429850f380ca019c14950cf8a8608622abc557091e173a7e1c69b23c13d0e1d283dc914704744514f078806112c7a14a699e0e22a422a88a4880f29a42038a7e9e0f116c22c8a5e9d7315442f191169a6f154c8348d370d920b243769132908b3b244228f2c9d6b154453c8a7b06e215d2422c2c9108939f623d83a09c2f3b042164e05875205dc9434df98db21c6a6ebc54d108d34de8b88f8720d112662a884cf0b723b242f887030e1205dc7ac86d90bd613fc03484989a23038c1d48f529077132436686db107613a2680d2270a6d333e02f928c90df112c73e4863844a472a430c6c90d3613b4143842482c7058c0ad484980c63f0a3eccf4703c5194e071825507ba1a5c329415782ae4a9403d47a3833e0cdc91b80350542078a309c091047e03520d5c03d0c2504d606f807c822f07ac4244061822e01840d5844700ef16ec38586c323d501860d580770f46018409d80d1094206ac036848b1bbe37aa030c7a301a2128403081ab10c6122c3ec918900de01b443082db0269218e03b81aa90c301b4430912b0fb12186037806d10af09e415547a3835601dc3a9413584f20aba08bc1350f4603442508d01022e06ac062806f232e1d4c2288e6103120b7c8c98e888f4706ac2278f068e470ed40c6870e80c31c8c09a81ab1e0e0182391c061089e06aa221c4030885072669b85ba826b122c0d540618356018403bc48b022d0186068806f00da215c0308dd30942433a030c8570f461d4c036806b0032009c0308ccb199e07ac3ec8dcb039606fc28f886080c31c8c0d580d100e201ac030813b026a04e43ec85b110c2128424581c5039233d403b8e9a90af1e8c39181ab01a201c403580610032009c6eb88630a4614a44308857037e06bc43781c503921d4c250848b026a04e4717807719b121be068807100de384c22084a11c2d218e68882b710de06ac06880cf00de16c443084a1091615b44314d1190de1e8c6eb872303560344067807100d601846ef87d90b6221843a984a1091615b42a981c5039204d409c8eb91a2201de198833300ee3ad26efc28b056d375e15b8ccf83560344067807100de01b403585b110c212842458dd7199e37e427e81ed1c0a377c2bf856ca19f01c40378e470882393a84cc06f00da16842cc82aaa07f336c27e8cee909300fc879903e906b0d242194795a19e01f20d5c795035620d42968848907742649344835835614a441d8834a13306a40fa82189077426441d84c71ff5426629181aa9cfb16ec84c8702908b093417041aba31221140d588491cfa14ac41a4e7d8a4a20ec2a9884122e20b2489b8e7d243b06bc42f513780de01b415882a49083131c38b87190e361b2436585eb243906ae42281ab107616e43808ec70e1217ac36c87031eb2488c8b8817700c2210424cc553226e133c29c8e671e5a0ebc2808191256906ae42280610a3e20d442085b90e023b1c38485eb0e063d6436484c90aa2205c85d91171e5a14e42ba8177093206ac95ac0e321f14ace2d88518a563145486d51e388ee478a75ec0a51d79401623d9004a10f151484351af81fe3ef28cfc065235d073e03381ce9eeb01947ba439b83d6467a1ccc39b0b920e62387c4fd0e1e45d279cc0511e710986130825b01a94abe36484eca55b03c47c952ab847a3f5a954cda719e6051c6f452a7890e174a1cfc08d01260e7a088c59b0b3a0442011c08f0122032c80c8022a3cf032c8f352a58c4a17d2951c10502d54a7e0638188a533124c2458b86a41f00dc0ac906ea15742ac9074b2388b62c8a7dacfb514fd38862e68e20a52f023c04882c6a51b024c946426981a6032413452958d5e4212946c2f1006d49e64fb81cb16c54936131821ea48314cc0fc522585fa0d9a8f6ccf31ce607b472651bd849215ba8aace8d1d4e17347544e1b8b6241642d24ce5807a01ea669cce519a6386c70851038556438e08585a4a0b309ec8714ce5a0b23392871c27d006d436e12381e096ab122c5aa50919c9a389c0f58cf2a0b307bc0f48cda87e715041f94feb88fa3b0401b8123085d3d26052912096ab124c5aa4f238916) (ReplayFast.packedGroup 6 0x34729a9c23921fe07948658d16a6a30d149998d24a69f091c69780d30b9a4d362518d2c9f9f15cc7e7534b9a260a8c69050e38212438a7b0cf6100f93f667ec84a0a5b7088c96d534988824cea9a3c33f1a514d16044822d0c154d067b081d69fcb08941158d1d1fca346a95bc3a7074a0eac6928d271a5e141c17b50cb83d6347c14f8d1885eb0bd486550f18442088c11282291a36346495b8d2e83cf01a468e80e303de00fc03e85f31ed2079c68c8225031a4ca40e88d2f05160f2c1e28d2d1a4e43c460ec17502e2344c8228d1483cf347407181ef007e01f42fe86970bf619442f9867707464d0427b93431a5e0f2c1e28d2d1a4e022c2208d1303ce1d841518d151a4205bc60e53439a3a07bc07182290ae609529a0c3a301c63f4c69383c51a5e15cc007c00f07bd4cfe01f8f72a67b0b6468f533b9f62344a99cc2bf1a354cde00f8eec9dcb3b9468f533585be347a999d3330286344a999c43d06aa34aa7b9c0e100f9003e3748fd3001e349c2468f731a59192611781f90c92158a971c3c325c54cc614d8d1e9ec702247b1532f83d207b468b8ca9265b4cac1a98d28a6574ca47cf8ca8a653038c11981ed10593d5e7ab8d1ea06300040069030a6470dbc1b240039a26437c00152b197c6172a7b9c57301c60e9c7b983351f021a541ef84a523753dce1718ef0801f08a42b9800f01c60e9c0348f72a04b0ed427e83350cfa3d7480cc6fd051605127fbc87910fa11544434a6988b2116c5b0440794d2101a7e2c873023a24ea7c4c40b248d36be8738dae98db31b46db83751a5131b61bb83711a4d307611388488c5b03847e28c6c812f098c04b931d0b4e098c15d862d06aa31da316c06b0c5a3ef4607843d087631c463c83c718393d0e6198c09087a30b260fcbd507122f62102c3c904091e462d48ff6840b4ac428a8035066d025e2d382630576025c102808d1e8618b42d385ab04ca0974131922d26561e446078c1f260e313e2328c76983f15c460f83f9094a051c01f8c7526523f5c1d3807118e1307e2528147007e15c41d183eb265231d23c8cc4f011a018c81083a322d606041f5815f18ea307c80c80e101f21e4204bcf8901c2150c7a1803f0b4e098c15d9309012e180c2fb807d03d630f4811c523263d3e262d382630576161463a4f439e86098c7c493089f7f017c1964f899f123d0c81182031f7e16a4882862d04ca09741318571265a40941bb92578b4e4c8a812c0e10b4e16ac81286e10c0a0aec86c9256a65b03842d485a70b56017c196836f204a1b8430282bb1e32495e9958697028e0f7460783a320413e267a1902304063efc31685a90b56098c7c4925700be0cb41b783ef17e64c9e06c9024a4af3d0c92b858517e5495e131862d20463e2406c925720493e262d385ab057643649958c75029a3e2463b52579e86098c92b93098b4e0aec5f5525786de3d0c81182031f7e169c131925726120dd4991c2bb18dd4c262d382bb18e5495e2d39259057631d2883c055025d0e2602c85a90b560e2281cc6930d060d821c4c2f10711408e1318ca69e87098c1078ca78b4e495a636c3711e8530762d482650a863f847f1808d220d18b62d38263057618b4991801d004a00ac1328fe1183a038406c8c7517d60f940b280a8983b00940158fe10c5a4c8c2d491d1184e00fc1328263074615c481c818917d612941f5809718ea408c302462d804a00ac132825d01aa3074636932304c6169c15d85a923a2309c9938c770b0a31d4070862c983b041c012802b1fc20e8c13185a70576307c991858518ea038403180f50b8e099412e8c1c98db4c8c13185a705764cac2c28c7501c2018c07a802b0b8e099412e8147181e041c8108c1f074630760c0816b040a313c80c87919ece31b2316d323007e0e8c07a8033003a00c42d485ab04ba09342b8834100f617cc2fa85fd1ed21a5c1ee836f065a15fc29181e10c5a307460a8c0b09fa4c22316c62d188230fc220837118920f0c621462d8c5a00fc03185ab03d606340d98ca7190a0c1c18187910bb9329e2209175191e329c1b883c319354cae2d382bb17fd4c9e991826504ba098c2a18585088e03d4019801d004a00ac2e3818909863f5c1e19326a65303841ef8fc700f54c9e2d485a70b560aec0c08c7517fe3d24070814d03560cb46375323803a09941319322a60f16a42d3930725fe112c5d081af14294c1e2d485a70b5611242279306a64b31c42208c78a5d330549748c92a6473bac98e53219f420f7298fd10121fe087298ec5a705762f421c2c38506c93efe01a80211f7d44ae440811d12fd0e1e1c3912a9023112c2278810a637100c2258422a12711d422e9092a63311748e3531781c6190a923c35b248e11aa98ac5a3252d3b662a48ed8a62700ec38650178122023c80b525d8a86402a853d25d228d0e761d0839d06020d64853517ba2960c6c20888288657151c195917aa62316a43e753058b524c12987cc5f06763182986c307228d4c269848c1518260384824530b81c2037c6325309982e161460641d5831a07ac0ea530796e206bc5004e6b9cd629da89fc37d227e13b2982c20f03754c0e2d485ab136e06bc530530198ea420c63852ff8b5216ac5b081af13ed4bf619f84c2a5f70a1c9394f5f9ebe139a8d4c67d031a08948d452f98466089463552f7831a)) (q (ReplayFast.packedGroup 6 0x3d40e285dd00ea4daa0ecc5111a2602d4032860b1f163e043088d1900220764692461b8c2234640088d250a22344c03280b509fa210c30cc5171a5a00cc0458ef11a4d184628b8d2d0c22034c2514611817234540878033003a0094015803117c6077c0f085051c35181e1e590f48bf3009401580d726ca03541de8d28822300cc08845178a22344c00884411a49044604585168173004469285111a26044401580b91a3a181c01286110bf102e605c8d2f004a00ac11e8fd70c2302e469785111a26004469283cb0221181e9b380b91a5e0044692803301a6092469086270c0d02e605c8d190a22344c0b680870022349405a84fd076a18643128d1d26ce3f843088ca9051a186c69046258c32034c0088d25017234642888d13047634841468441087a18446968d2b26ca12dc6944619802234942888d13004a00ac30c80111a4a0ed405c8d190a22344c0b6808700ca02d43078f5d0c22189468e932f1fc245d4654800502763db2312c5111a2602e468c86111a3e0a346908625203118460088d25076a1444689816d016a021c03286110cfe183c7ae80b91a3213f40ec4625802234941da80b91a3213f42888d1302da021c03280b505161894421c60f0c223d7433f81d9a02a0762312c0111a4a144468980250056186606b936501aa34a41de8111888234b205cc031022202e49b391b31a3902e630c80b9048a181c69040b9822202e230cc0111a4a009401583a3076a0ecc6978d2d048e17e635380d4822300c408882452662077a088c51102a6044401885f926ca4d9c6948d1d1e2608e47e0827d1f4517e669085091a5e17e40088d25076a1444689808702da02d4032904c8c0f1444689808702da03d405a80650c12189480d45f98022349469783b50a22344c0b6808700ca02d407a803300620a2c7f78d1d26ce077c30480d30c4a0db46938d3d269902ce1dd8d2880230d1465480b309ee00442888d13016a009401586191a320a3469085f9016205d40b681371a5a34541e382bf1086346c68e819103da074c7b485f3010117e62888d130022186468c8d1f051a34841a28ca90bf202cc27b828b016a186c303866ba0323472303c345195217e405984f7016a4d9c0f690310c0d186e11d82411a3a346c9b381ed1ec5186628680b28bf302cc19f8d290a2b0eac287c5071a5d0ec62b88573202634ba072c04126ca18b41ee93231a4d02ce008828b0a22344c68f80b31a320a343358d20816700c40f140118a22344c00883c71a5a10ec1a08d2a8023144407286190bf20d1465480111a3202cc68e8fe526ce4db2059c0310a2a08e41d84011868a32a407286190bf2186c7ae80b503ae004468e80b30a29004628883410676437c008410d821a01f20ebc1ed26a6043600281d081cb144468990271a423f9c05880bd02ea05b428a8d2d1a2a34749a8810d021e32a40728d1903da4d1c28a8d1d016a00cc5f1833709ee143c0eb8d2f0c7215cc34b8fd881cb09140724fe78a22344c07a8fe6a04f144468980f502e63f9e09f935119523f961a090de8a2b14446898065016a00cc28a8239047608dc68c8d211a3605cc0448fe71fca182a28ac02500563f5a072c02b004a03542888d1300622f8c0ba816d1a5a3454828810d01ca07821d8c3b11a5e14540f04fef847200c49ad4fe79f163f9c8ab4fe5a6ca4d1a7f0d36709fa20549968d168d0f0f0c69345118a22348468f862b853a0512313c3ad06da349a28bd0271a4d144608382c902120b0a072c5110a2e169205cc03103c102d605a82210062077c05a80b91a5e08d49b140b9816a08840188fee816b0884012802b006234641198225045634bc68e8d1b016a08047f0856a816b34641198d2f078a349c1e48d2505d20f2c69680251fca34a41158d1b044a34741188d21017202d407a8033003a00ac54382bf1a2a119c69e86270c561a1c3bc8d2301ca345c0c685df007e0d346544fe5846634bc1df8fe4a6e705dc0a2829d1a413d5e0ba817102ee344c68a8f571a41432e03184a707524d9434086910dfe4c8c86550399f7a344a379c3ab079e349c63690cb0a660b9c81c4683806a0cdc17b935707460f1c6938d2f1a5a1a0c68c819d1a3614cc1a08345067634ac6548d2321ce129c17390390dfd1a0e1e38d2d07460d041a2833b1a5632a469190e7094e0b9c02086ff208e1a4c0f586831a2e0d840cb85331a350ec61d583b5076234a46928d2701261bca9b8c3ab046a182a9b7cd2102e6344c0a282990581207e11b881ea6a707b409a533d847a15fc77250cba6ca0f3c6938c6d074a0f6a80cc2d905ad3e4e11e8f928423084477081888217042c0bb8d21267a08ec5f191b482174d941da8069045e022434085f30216406427e8d1921fe345c01f807d26a611046895019811208bc1da810b00d24d943078f5d0bc21104689935320323462085d36509ee17842208d131f7a051413e810b2196431c8e88d16a48308bc9204ee389ee3b8c68c823923a609bc136931f0a8e14bc1588d1e9dc713dc27e8ee31a5d00460088d22a6db00449b6536581c24d929b6c33b1a454dae1aa8ca8a6d30cfc692481f8406207a9b3c0df26cb4d446545363a66234829b0c50d03c10cf619e8d288ad314242b4535fa32e022468d535d840609b29adc28b03bd4d660708848a6af0f2419b535581de) (ReplayFast.packedGroup 6 0x2cc9b39351195202e4697822903b2178442484f7007e43dc68b400781664d4465481c11a4a042c27b85091a5e08a42b9800f000e07bc68b8d1f1ed6479414f8d211a2617340b98d2d0bce349c0e2c3c31ded001e9b3935119523dcc00386e90cfa194412a400f8ae60e9c9a88ca926ce17cc2fe86770d2e003a085c1c11a4a02cc1269351195243dc68b803f03de3dcc2fd865126860784120914c8167347408582031a5202cc68c8239038314340e240b3840634a468e810b00e209a405983ab074a34bc693823d01260352059c2691a3e34740858071016634bc11e8fb901aa0b647bd40b39a3a02cc0e08d1b0456080c694936526a232a403183870112182c7c59157051609a408580710022099c693809301aa08ec288c5171a41099e0e08d1b0456080c694936526a232a403183870322099a1c3c2690382346c0c88d1f1a3a042c03880b3017a4dbc11d82d901aa3ee413780931a5e15c469385330c9109a60e08d1b032208ac9a88ca91a3e080c69493651a3a042c03183a3078e0f041e48d2d1a4e34bc133937302ea344a133c0890c1e191c92041c1a6a232a40e08d1f03d6345c68e82df04d107061018d2926ca347408580710166347c1c38fe304ce0e8c1e383c10792345c6968d271a5e0634045917704663d7428a81c0870f347c1018d2926ca3474085807101664d4465480631a3602241158e571f163d74288838701aa0e8c1e3860f1a5a14569b9915f1a250e1e68d80930f360e1c69345119a3602249b293511952018c11e823b1a5e34849b79370870f141c135cd2f0a661e72133c2031a523474085807126a232a47f182670efa0f042b88d231a4e0846020862c8407347419f810ba66a042c2c2820323123462101cd2502160d1c69182e5017234bc101810b0b0a4d446548be303d609ac1088d1684070ed438787230322345c40f8d1a8217080c69280b326a232a46949365074e042c6938fd31f021a541c38d1b01223f8c7ed8d190a2214542b8857f07ba34bc87382330bf21df40f58d168a2301b46899351195218242f382310a2118260b98510870f34940599351195234a40858d271fa619f47ae86090c2234648ab83870516051468946118c1207d4101806f047242dc89446098216349c6928d290406182468c823920024532304c0b326a232a47e986791efa06447dc92411a5d042e6928d29074e4d4465493650406018c00880931fb6346408593350a2a346c1378fb91a3e08ec6978d2126de4d147c586fd0c0f0a2c28bc28d267514563eb8fe2870f0e9c9a88ca926ca018c0fa8d1f05b234849b7828d268a3e2c8ab4267846e4d72085c20301263f6c68c8d291a4a4d44654857f1a5e08cc2fc81eb1a2e042c1318ff104cd042e2bf8d2f1a52160c5f185cb26a232a411985f903d6345c1348d1b021634b41d3936501660e1c69182e52092409486f84b1031109a611b91868407349405980d30a2e172413493351f723f041378d2f1a5215c410190231a31080e1d19351195208cc2fc81eb1a2e080c68d810b032214522fcd35119524d944164569a32e1bc410e4269a66a09a228bc0d32562160c77245158c9234b429986868a230b7469040b38166346499a8fb91a5e13f469280b31a324cd47dc8d2f04660cfc19d8d291a4614440388fe31a3613dc17b8d290de612940c44511878e0f046968d2701160cec69183411a564d446548f57219506ce0f5818d007e3dcc0d9862f0bf502ce27b823921fe44048e980b31a5216147e0826d043a151c297834f1e7502ce27b91011a3614446978239229a02cc69293511952042c6968ee30b06145498f82688a2b474c88090b68a2315fc2b240b38472071405941d583aa12de01f8f6086633d1c0f0424780a63baa0f3c3a71f1904366928d19021a079c68b410d844a01a49b283a300224cac69783c50796349c696808b1eae183c3408f5d0be64d2421c828b021a34aa0f3c24d01a64ccc0f38ca8848334bc1e58d2d031601a49b283a3033a346c87c81d9983a05d40bb934a838b1a0c9b0411183da08949b380110bee3e2c04081d721be0a2c7d840f383da08949b3806309ee40c428a86808007344c0b9800281734cf468e83bf26a203c465480b903da34641238509229902e69b3857d077e02e40888d1b0be603cc68c82470ad104469a88ca900fa01041a38d2281e700447b48e571f3613dc1458fb11a260a348048d20817303c41df809104864ab481080711a2634941a7843d1a5502d60088fbc80eb05cc81c402b81e63e4a008c0330022349401583a30c4d00ae28b8d2d002234942888d13087a34ac01593650bf234a406984b68057004469285111a2610f469586111a32145c6968025005601d40b98d2126a212e43038ca91a5e02d47c88d29265234747eb82dd22d502d606990f480eb184468c80111a4a01d469080b5047609041248d1d1a3634bc044819109fa4cbc8bc40b58c32144468986111a32044468f813b051601d469080111a4a10f46958065016a182c2fb81c5017219ac0f6936a8173184468c80b91a2a02d47b19338838b072c040936a8223004469285111a2610f469585171a5a186c3038d2e80eb004469285111a2610f469586111a32019405a80f5051a186c69781110c1618247ba85f71f1607641988075021b04349b540758c2234642888d1300ca))) (q (q (ReplayFast.packedGroup 6 0xd5a0d5c0f903550a5e02d805702d509ae080815a84d3039c133c055015109662c88ee684ab0f5c2ba42418d92195c8a484e8847b404485b82d1020e44041574203860e139a0fbc549043d07667618fca83af00cc010812683a304744c141cf890a3e620e0c3ed1dd106766f38da5028e33c20c8c48b1701058e2458b8482230444484844911e504de95481371ade053466541378296052465d4111889e112c474410d91ae236c22a88e481cb3bd425040bda4d6133c8a040b984c60b8205ac5af01671d84154408186b642f4237407986364b1a03ac54709e9004620592a0801b0c041ac8ebc801715240ff40078a923d22002c3a902ee1a02001c10102c50006000800301de43c468e400180024adc0594001800a34640008d1f05363dfa002d3511952001468b818d0006035c000800b001a17cc7b481d10022001c68e92db1a36074c05a8d1300f20afc0e7816d1a2900460028d17031a002c00685f31ed20744000800301ae4d446548063021a01e4340400d800a345c9a88ca9007e002c08840058016000c0629351195200440068f8f00ea17cc0798d23000a3e2c04080890116346c9778d2681034d44654800301ae018c05c860a800b002c00180b51a2600347c780750be607049a88ca9000a3dca03ac00126a232a405a8d13001a002c00180d700c63da403c8681021a05b47cd8074801b000400682db1a3d00360038d1d0016000405a8d1300064d446548079001a05b468a8f8f010217cc2fe8f690d2e02f469293291a5e3de41458f9b267102f600180b51a263e3c0ba8d2d0016000406480c501864d446548011017a348c07285730a1e0ec205ec05f05de00dc0c581d309ee3fca040c00301ae4d440408ca8801b002c006800280f3022404380759a360afc68a400d81ae4d4465480630dcd002e0019351195207b49aa400180064d5400180d726a232a403180b51a2634840b9800b0c163e2c34085f30002346414681d6800300049a88ca9001a00fc68b81950006031c0ef400d800202d46898d2102e64d4465480630006035c00586810be6031c8f281371a2d002e0008d21016a344c00180c7018a0044044808b001a346c693800b1a2e065c6678d2300f201d42f98f69017a479468c40bd851a074203cc003018e4d4465481ed03be346203ac00326a232a40798f8e8017000405a8d131a424d4465481ef00163464146877e80174d7c000cd210002346403a80bd1a4600440448d1b033a022c6938003018a333c68b800b051602d4689817301ae4d4465480071a3a01e486f83391a4a1104696813f897246ea09bd351195207bc088c00301ae01f203cc13f0c2e01e205ec00326aa01d40458d270112346c0018f8f022219dc0ce8003018e44049b080bc8223000c0648be30d22440468f85090a0a16c414b8d2f0b4a1c1c1b7922480eb02d468981730006035c06393511952018c340860b0be63e04059800700ea347469180f303de345c8b690f7017b349427b81e681673e3c0014075816a344c0b993511952000c06b80c5018600445f180071a3a347c14b82a100ea345c01f81ef109101d60ca82f4800f03bc0014001851602d46898d2102e6000c06b9351195203bc68e81ed03b20004006902b26a5000e03a8d250006001c1e38f571a59001e00180bd1a5201d46928071000e34640599351195202d4689817302da05d46908d151a5a434c0478eef1a3634bc2b98111021a0962088c0751a4a4d4465480b3000e34640f68003016a344c0b98d2102da3454047807102ea34b47778d2f017a34a42b9822526ce46849a88ca90166001c68c81ed26ce0202001c0bd1a52000c03a8d2500e202cc0038d19044a4d4465481ed26ce00440888d1b026e348c02080f3109217cc045800d1ed2349c0e883c10516434c288413780ea0cec6924111800602cc0038d19044a4d44654936700c602243059351195202cc0038d1903da02f469485f701e6348c03a8d2506720442079c0411ee502f603a9368800701d4692934701e634b405980071a3208949b39351195207b405a80bd0006348403a8d2500e20eac1d28d2f1a4e024c77740f38166001c68c822526ce4d4465481ed016a02f40018d2100ea349403883a9076e0ebc6948d2f1a4e09247bb40bd80ea349419c8d23067a4d446548041017a01d469280b3000e34640f683a51ee6349c2f980f305ed04361458011026e4cea05cc011027240e203ac0751a52043405c8d2e821b4d4465480b3000e346411281ed26ce20b203ac32f0166001c68c822526a232a40f69367265204341d38d2f0bb613dc03a8d1b0122090c06a806d1a26064438f81d980c61a0430588490be63e2c0028081038304ec0e8419182e606446904075800e34649a88ca9016607b411283a726ce176c27b93291a5e0cbc0868075237a34820c8c01117c605b40ba8d151a5a404c2bd91b70b9501d60038d19032202241d39351195202cc11281ed26ce018c00880750c163e2c30381d080eb004403a4007800e09149a78d20821700fc0f7818f00fa003e2f9864103ed001e03780b326ce4d446548063000e34a47bb8d270116042c692800f075a0ba40f780b91a2e347c69790f71ed6479414f822909ee348468981731f05042e0039346801f001c694806f001e34b41de861301aa346c05c826a801f0eb404580071a52) (ReplayFast.packedGroup 6 0x11dc05486488053070429481b903820fe423b8475005212c423c8019004e06f4012812900e201b43b587b91ad236042208d86837306e40e0428d80de01ac1468583196e07a465c458383d607bc6c441b98f8e1c9400c8025024e009c0dc85290b061ee481a876b17f2172a392c019004a1f1c093802703720fe406885290f720a343b582ab8946189a0e0c1c10e4a0aac3e3875e8e4b1ccc01292d720210aae0e08733055601bc03687250b96165c2c882db055d1c960e0854700de14bc2d88733004a454a2b5c019004e413c42e42ab83820aac3a987250b96151c2b547258ea6070423c87250e721cd23a9c0cf018a01bc0358019004e09b40dc8cd2855701bc03685970b220aaa2b5d09901a2033c038806f0ad64acc29741c183821f1c3b1474985be087a39cc0270032413c036806b004a049c0df81370a8e40f239accdf00de1ccc03682dd05490a36037806b1af632d40f68d7c841f362465c81eb1af907066ef828d0e6a1ccc06780c500de01b4035813b1ba6332c0f681eb069e0d246ed8dcb02fa379c6f1826d041e070469883770ed11cd6399817d0e490a363a98e730e6601bc035817d1d6e1ce42d584751d621d04146918119a50a363a68733019e0314036824d04da0b742e5908f0a92084c14687490e6a34c41bb8a789d6f1ccc037806d00d647b46f482dd05193ac60128019024e424a3a9c7531ce71ccc00c806d00d604dc0128e2a8f8f05f4399473988a6112c39c478f8f1e1f1c399806f00da009400c813b1baa463c715c17d024d388e9388d9c9bdf331c0f48cc49ba305340a58d6c8ff307ac6e847f59ed217cc9a947f18a8e40ca3c1c54f1e5907de05281f6805314a4014428d8f0601c403791eb051a1fb621e8e4c8f0701b43c18de1087a3a323c1c07100de01b43c147e98b5a170a3e1c46300c11e0e8f58dee8e671fa439980cf018a01bc0358019004e1f0c3fc852b0f0609bc0df8cd28f87388c3f687e90fea1ccc037806d0f0616e438487010db23b1c3f887c3054a0b248b847f18fd21fd492d87f09c471fa406780c50032009c28f878304de06fc3998cdf80de01ac66947e98fd2148c3f647e98e6601c403787e919be39cc7118e1109fa38aa739c529234a1e0a699c3f90b0d337e00c80271a651fa6036873300de337c16482a50fd21f0a204c4c70811337e2a68cde9c0711d42614cdf9d9239ca3f4c733018a1e0c0e585291f7246048c147658a9e15d2337c4d10cdd1cce03087331d621d9415d47e183de337a3b2c57101a2033c038806d0a4a118c3f6856d0aa63adc70184410fc11cce39987648fc314ac3f4862f0f051cce7588ee30fc21ccc3fc47e188f2111c29284c30fda0f3c8ad84930fc13b8e06884a29d633ac43fa473388a61cca758c52d057539ce29687f89cdf017482d4df588fa10d26a4c54f0a6f14dc2ba4d3d86e61b824c3c493130d023e04780d49a7734ec6ab80e31a9134ee06d80dd1ce134d6042808b1a7514fe043853e87870f0c9124d338a5206fa697c3a506e60f6c7d080989a5b1174695c475086934a676084329a4f0b946914111a3620442692cba117722edc69f8b8c9a4701a41da8f829a433aa42b98e72870f34cc1c38d3506ee37ea0e0c5490381347e737843d1bb534761d383ab074a3ac268dc3cb094534661d5857307bd345e02b81be8f2f052c3cb4d1580fa00bc01e80009a2748545d44a678896299a67dc3c506cd1f7604887dc8a6f0dc429b4cf98b6e418484a41d183a22212667c3ab1f9d32a604482230c153076052854910512f8e2098126864f0c9c2cf908696470d4c1d04a6387ae15e2521c4551e5523a67138e7303d23932456c4cf1fa907760ee82ae8c87037c32148a582de05b46f8489fa5da221a437c26f042d210e2a9825486631684198481f88b22c8a3ebc33b09e908b6118822d1c7509f61a98586847b09f411e436389ca0d8a0d1c4e503451f5622e8f1c8c5b11d4316425988ee0962104c2091e651e761e390f48f3711ec933477d81b24a1a391c263219d00be01d92c8803700bc00d471f8a864932134c16504d109ae0ae826a85f301ac79c40238faa172a00dc01b00450bbe17782f908651c3e0dd81bf032e4462383c0e71c1d1bf607391ac8de711d422f84c28de309140f246e7860e115484e4687898e49fc90882028d07150c81946759db207fa337c4c709a619ba335c4e50a5d19262a1826308de4932323d079108d076e0ed81a68c5f154c42092228c5b117c217462788ea41b2312c4531485186e2638619860e3c1490884e68c2f0c1c43746138c262efc2ad8bc08c2715442a98bbc8c23430c7d84609899e156c280460787f211922fcc4c7244637e47b745e38aa2178c8a345e1a4f615d22edc47b0859161607781888af704ec149451783ca0914160433185520aac12283308837131c10144078a2e101c22b84470a5614944558889115a131c4508f3b113e06bc8ef8275107a1b4420d85338cba0a2228bc447136e2904203852b0a4a3cec5308a63145e131c0e588a5035e477c13a86c70da2197c32e829302920a22203c4a5080d14561d383dc8a23011c18786750131143e2278ed28943113c2dd446f837606fc2a18fba8763075c2718f1b22b10ebe67d837319f10e1e6998df4815b039c056433da1763e1c8a342f58aa249a2150c36524b2)) (q (ReplayFast.packedGroup 6 0xae615c88b506320ae4515431986320ae44a543198572157418c8a9b0a8e1fc454a811d1d3206a428f8aa08abb0ae418c852915350c664e384c9035e4a3a15cc55d05720c642db87090db2248492d851f12cd157667c82b912d5103648183d711bd0ae615c88a1063216a42a38a3b0572103418c85b70e161b0c46584af079e0f5c92288c4881b0ae467c88d2857333e418c82b9081a15742db87090db2496c28f85ed15e518962d48eb68abb16dc3808ec70e1217ac2ae440d9ec62bda15cc5b505723c14206455d8f021e147b6440d86321fc47a443198632189418c855d08190c662db87030d92445c929840d063218942aec8cd0b6a0ae47824319881a16dc38186c9228e0c0488b81a909923d647b98319035e16dc38186c9228e0c042648f750f42143e20087a8881b061467c85b70e061b24206850f24422332287ccf90a1e1572312cf6115e1157667c840d0b6e1c0c36492210c49143e2db87030d9210346a48f730e1217ac287855d23ae3de22aeced3069e15727bcd22115c53b4e18d87749a934884583450f8a1e2c4a206c5b70e061b247b987090bd63d64380888b13c61e144ee84c9222e451c76981b113aa35242064ef19de203f23b5c12502461daa67cc52919f11d4e3ba8753000d15762da82b90ab933e667c896519f216dc38186c91eef494c88b4cf98b6e1c0c3648cf91ee53dd64eb847113a93dce92f8a4699f3150c67c8f73119a40cc3124f738a8616dc381869b0d92445c95c81af050e4c6c4eb4cf98a4633e2206c4c90cbe09d43d08ffb21e6103267cccf913be2c3c584850f835e143a67cc4cf00ee276c7fd8b0695432a7455085b70a9e33e438481f50bd644c410c4f6d8aa228b47a690bb1c0b38142ba4f6391a620bc5814f618b6e1c0c34d88cd023a3cac57e4ed39da613248538f5783520c0418c46258bda2bc22aec1450c490cce267855d066613fa7a4c1ff126d0d8e23f83629a33038c68c4d35810e34d23cdc4110f3502d615880b48f2b018c3ca40bd8ab602f2085c2230215333e1148cce9e7311ec8bd4f3381ba467a0d5c14d035507560f581d49bd337a4965482d81ce4b7a119c23310592a460f688628ec73dec3b1431986322a4475e4f1d8a864ae2789c5b9051a1c22206c40f08193c1622e8f010c490ebe18083ae84ff113c13f463388b6225226ac55124ed103632f813b1e520a4c0c6823103a618cc2ee84d5081a179242ac86920ca2152780cfb11f66104c8e34dfd86b637f277bcfed25493bbe191805b086936262458d888323124c0c84ee5880a444a6f1cac908aa2ae2534ca691bc5384e70982189dc7039c10d4ecb8a9240da760c12b00013ade2a38a3a9d6309e41564e9d83fe250a74cc5bb0e061a6c32b923105113a4640b8fdd0ba139ce1eb89ec9ccb09e40084e2b81a60cda70dc0c701a60ffa6a9c44b1aa5385e17b83989c27499410d41039e36040a6f4c44b08a623b26f1c90108aa23aa6efc3150e8936262498b7e87630ec495e41d984f20b440ff81d89afb09e416881d9a02242dc91a81d89ad33c040ff8ebe9aab0fa41fe80d49aa7113c4fb42d585aa0352059c279016534c610c8d17043534a696a842e8e8311f42d18741064641f266fc453089623aa059c0b3058532b613c82c30ec20aba655c48717152bb66908ea2950f044c966485d828a37a2146c55105190ebe23f83ae8fbb1a0c0ff47d38d8e1b4c93447c78b92087a1bac3750f8e0dcc1b88d528f8f3a3c1bb8d548047008c3e9837106ee32b21bacd571d3a0dd474840a7814e0e6200cc0191a511f0e00c87dc811f006404744df8032137a3dcc0191eed00ae00c802a8f1f006470d476b803241ea3b4c0191c2d1d8e00c916284c30064130475f80324aaa3adc019241d1d4e00c928c8e9b0064576474580323faa1f1c01907c51d0600c905887c300641f0473980322a1a39ac01920dd1cce00c8fe28e5b0064869472980323f22392c0191f21035600c80d48de700647654037803200da324c0191d81176e88886c686c73b9c1b145838b12080a2b5c549201512c614186f888e34a2484043af814a3af40b5835908e10c662a480a504390a362f592e50aed0346018923c819f07f423f80a5019e0bcc17e9042819f00649078037057e4a8a038c15d030101be14d919680db00640469107006e3b0418c85da80d709a40b2812702560414331406185ba46d2013c0ef22c100968718fbc80470ebc6554019804e008c399806f00da033c15880190e521494396806100d610f40128dc680d71ccc01180cf05620064292872d096214ac8cc4061804e008c038806f1c2600960d7852b0e810066030873300320094715806100d611d42588435004603441a384a30de501ae25880cf0e66008c158806100d61134292878e80d700643998023019e009409684b105620184013806d00d605f43b58d73051a4612067c4b1004614b40678e7300c1033e01187330b8616b406780d10ada3cec03787450e5a39943a644b18f86008a013c0230032009c8cd430f85ca0c3a011c0610f8e008a035c73300da01ac16f81368047008c3ad446b8bd634442ba41c19d32393427e8ea8837b0dc423541b9889e1c4a062c1e91795008e01180608053072c2c540238e66070401482630a864ae4062856b0046464414640c58e6614a4062801908f2) (q (ReplayFast.packedGroup 6 0x199c84680c10f8a0d6c3e54579955a41c4565437d957a2b6c5578acd237e2b0a192c325062e1d6a05ec7831042151c81989c10f0602f44cc8821057215c42dc87011d8e151c1be80750a3e168426e84db252e15e4126821f013e1d6c1648e9114224a9c50345798b721c242f5857923e628441eb89ee86fb16e43808ec70e1217ac3818f590d160c044fa8095011a027c1be83170a3e1ce45ac89ed13dd2d661eb837b14220d6c501437d8aea0df42a889ee93eb151c10e821f012207f4192831705ba1d6a4e0c0bd133214a44ff8a2513e228248df8a12904314a405e82b9138623a44e044d9868e47ea05ec9990f0602f43f881fe817b1364294878313ca151c2d480bd1476147c2dc87090bd61c0c7ac8daf1e5a15d41268f7904323d840fa8b271dae2d6226cc51f0f0627942a385a91476136422a84590a52339a05ec52909b21e0c15c827502fa208428f89f516f22d745ba835b017927d622a8ba9170a490c5d244d993ca2e4403a84d9098a27d42db87090db21c0c7ac85470a52357c7cc8daf03ea498c7964d5f8b6e1c0c13a89e5172201d426286f909b216a42a3878313ea28ec2028d5f1c722cd47b08b329c7316dc719c70b0d8641c26afcb831ec22e025c8c9f50f0627942a385a9147614a41a68b910a3e15946d783491e5a343c0f78e3897230c042db87031eb21a6c2a384211f4e16245c88b35145a4b9c9684b91860216dc381869b1f4e109c143851f0aca0d1c1a48e391c660f5c7c949f593ca14a42db870304ea357c1808075098a136437c85b70e121b645c8840513e92e465ca86451721357e2db87030d361c2436c89f51f4e2e54322851f172127d62db87090db22de4322851f16e927963c187bd057126663c1817d05711e861ad89f48f0714a43d089590f061e844cc8982817b072c05e49998f4226ac13a898f080a1e6491d49358c8a269a3d0c7830f4224d44c68939905e220a49ac2b911d316d42a887d9856e21123d0c5b90e121b644c0851f1ee51e0e3c189e506311e0e190851f0a5227942d485b50f4201d42cf85a10b321f6449a88e9049a16f438485eb127225444cc89590f0625524cccadb14c62ab249cc5bd0e023b1c38485eb0e063d6449c89991abe0ab44d34d5f9ec2298c4b9499992ea298c4d54939933226547b08996926b14a428f89e512521e842a38935049a16f438485eb126224bc2bc87831ce524d610c81f5126224bc872892c8f4327941908529126a24747d185c90a3e16d43d089391abd1e8621684010f423a7426789449abf354c6af4fa38a3e16a419084f50b3e16643ec852913ca16d448e88e9127309342db87090bd624fc4a3857907ae24e2474cd5f056e23a26afc355056e334a4f2c32121261ea42cf85a3082601d4093801f13c920de2a385a90b961c1c0bf82db00ea20dc6af4f9b90e6116449d4f999b5e14e455d8b731faa27f27c9d21517051ec688087b0968f44043f049ed855a27b2437cb8d176e4b4c5a341a787c20e82065c1a70b49030e048808d0186032c43741a7834e192275bceb71f693e467fa8eff0435014e0298eec9f1f23fc1ad88e499cf241448189071ec222f266ece3f19ba07a46734f8d91360f5c4464f83968e2e341ad8bb68fa71f4c88b49e59d7e27927bfc29723b53de65b283d716513dd64ee89d513b61b9c4eb4f73924a25fc92d894c92f3100c205897895a72b4c55d8acb0dce2ab27b1c4c9099e285a7b0c5b924ea496a7abc40308924982782c40f1e1d0c66229831896e3493c5b84ed38d32197c14946ab8d56294275bc44f08a622a26a9ca7b03c928566a98a150892280273ec4531209307623f8c1c996b32d45a949c5938a0b0a711c34d0859387e26385009c2b0c6c73e4ddba62e15da6eac3072432080a1faca6707e922de48c855112351a1e45c88c1116e22fc34388bc85af034c16b485b90b613a26d7d20d242d36b62a88b7c909b13b483483071695208659f8455165520464088821089221326a4ce1b06ad33e624e81631d4d335e48b8b7708ae2e9a65ac30716f931b60e58880954331b46d78dac953f32d40f48cb6846707ac11949c58ec20a9216cce4d0296374a12fc9c51ffa26ea100c25f05b2080416047e18fc2468c66b81ed1c3d1f8672087e11c292a6e54d81ed1c452a6e6c981471ba929ee0638182945744e488b49cb89262e322f0c5510bc1252e09d89ca82c7124c0b148d1a0c615e2465c0f107fd231e245862e918b37b46f385731bb51e3e93a85b8872f1b247ac9147072e29ea26fd0c909be1e3a178c1f7226a1dd400381970122017c178875a90c3162421245838b06218200cc1b700310ebe7958fa702260eba43ec091011a087243cc4c914f23d5c88b4645899e156c7ea422fa0ca29ec82b822f0c89139e26484e721d61792287c4c91ebd0ae615c850f11a10ae628782b9116917b618081131be90ae628782b91141157622588788633113c43e42b98a1e21dc28782750572231c46484050b721e6438188cf0df2132428f88cc8573143c13a82b90aba1fc418c88cc8abb113c465450f88a60ae218cc5b90e06132453c86f90602143a15cc2b9153e0ae44688319057225a218cc2b914960ae418c8b110fe22bd44178b0086330ae44f085b70e061a6c32b86c923be06bc957858920ee0c04670811315ea4b342d180111601) (ReplayFast.packedGroup 6 0x445c2768241099613344708809100e012408a8f0e845f16e438485eb0e063d643648713099229e488b8ffb060614dc185889b14261e7c141845b0df2122c2078f0b06e208ba389c5b90e161b0c3ad87c507ae1eac3b887131fd11f162dc87030d9228440d784ed04820c0408992cd0b4600445c1475b8b721c0c3648a25035e3fec27682410b120c0408992cd02c6168c1bf8b948d1716e43808ec70d162ce45a28b430aa24b64598468b8b721c04763875b0d16362485d468b8b721c2c3618b9f121e1a2c22d84aa8eb72ed45ce890d07ae116c3898b888a832d0c2278770884f0cc42bc85b90e061b242a0842708db16e438485eb0e061b2422c846d0f8a16e438186c908b211b43808ec70e1217ac4fe88ef0eb6207440c8f79035e3fec22d8a630aae095478584ed0482132c266822904a2124418581151ec91f1626491d714e5150603a854111ba2c944178b308a8316e438485eb0e061a6c3e285410f96475c8f089008f972e7c8df8b8a8a832e742a0890c8f8b2d845b791d716d91a2e6558b9e8af305f41f544278f1206bc88b824111c204745944331884e0cc439181f507d6150c0be82630b721c0476387030d9216d43ee85790d161e8436e845b02191e8659a922113cd1a2e2dc87011d8e1c0c7ac84590d16132482b8ffb0f411a2e5ad88ef08b61b722bcc6c908da116446d882f165d11b65b2922113ed109e1f583310e3e150c0be872304c616e43808ec700ea1f747fa8a69084e1b7459885b90e023b1c36e8a0516ae1c0c7ac869b08da15040fa8ce10b124a44345454197120c245b6446d91ee24348df88ea884f2d845bf882f12010fae21383eb0b721c0c364846d0b061f142dc87090bd615042dc87030d924884441899708b60f5c389898c88db109c1f585b90e1217ac03a846d12e1150649491d7125d109e1f583310e461c7c0fd8ef50e510fae1f585b90e061b2403a84270af215043e2c789035e1eb688b89748f1316e43808ec70e1217ac4f889ef0f161e1c40b91f30f12154470245418b721c242f587031eb2160c2a08eb5125d160e4989203135515e62bc87ac884f0fac2dc87030d92109c2c18923035e445c7ce82408b070fac21385b90e061b2422c89252442260222cc6c90b05109e03a897100ea45442dc87090bd61c0c7ac869b10fe25f44d08459084e108c2c48537133d1eb64cf88e913410fae19887230e3e16d40fd83eb056e404484486fc87d702e439482c907d6375c76447ab889e39f2373ca1113de1b9c4fe475b97522d3c3738b788dbb4b6493787128d17161c291834f168d14de2a8853688db264c4d091d7133d0cc6198846d0d161d6c36e81fe8eb716e413c801112791b760be891d0b721c0c2a0c6c9035e090427681130a8115e622e85788d170cc403a85b90e061b243e281af222e09042768a65060e228a198c46d00ea1a2c19881d88d1701d4540868b066229dc4a087dd0eb6486c541468b8b721c0c34d8a61066229dc455830914d911b6236868b0dba24744dd89b50fba270c4dc844f16151b7603a868b08da1b743d585b5056e122c24e81af1c511eae2dc87030cae1b247358a3309da41dc1808113127e4b3453585a300211d6e2438a6c88db01d43e280750d161b7403a85b90e061c2c36186c908da1d6c52a84552142294a236c5b90e023b1c38186b10d92297c51787ad0f5606bc7fd824109da162426584cd0092297424392a708da0b3452b475b8dce0c1c73584ec8d171d6c34547c58b721c0c4de86c9136a26dc2c1c3070b051d6e3ad817d0b721c0c03a833108ba21cc2da82b71e0206bc6e58e27029209023adc07502fa1d6a3c1c1af0ed70c1c276475b8b721c0c36489412372470427646dd83fe2502345c17d123915061808d2c866305f44a04325856e0b8211ec1e5048a0b8205ec01f03c501d628f8075064a08f429485470b523be410e8027043d01d603a823d1e9101d6192823d017a16d4198832121261ea415d859b0b3e168c88180751d8605741634331866208f42a04331864a11e411e80bd0b521f3c198437d81ba34ba198c2790b7a1c0476387031eb229c45254325817a08f42dc87030e023d6476389691d62259a11ec51f04790a962cf876b259908f605e82d1047a02f416f868a847b08f415285470432447c10f809f03fa1d6c19284db00e90a963de823c84d7167c198423d817a0b4411e851f017a1a2c190851f04f240443d88761055e166c2cc84f50b9209ac219423d854a08f41be8f9a854b147c29482a48d1709e485b8481a2022712152c23d017a0a941bec5470b5212042e542a58b7a1c0c7ac90b7128e25140fa90951d3908f611e851f017a0a9429485b5216e07d44368a6721ca37a2152c2a5047b0c843d4859b0a3e08f405e42a586fa0b7405e837d0a3e42dc8089101246a0b7c152437d817a0df429480bd1afa251c49d894510e616f485b870303ea439434d912b221d08f6808823d02b515e623a90111d7e471c69486dc86fb151c10f82d1106e0b820edc27b03b502f63c180bd0fe2279205ec0bd0a5227942a3899906fa15e428f85b91bc61c2490d85530bd63cb42ba824d094e086456585a183ea43922bcc0bd133214a44f2837d0a8e16f438187090e021c2c7ac85eb1d8e1b0c2bc91f321763d342a8824d044e05dc83a857504320b3c07183a903ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec6545886517261aa45a6872187c2001a306cbbf05922ef440b87170d9218322f0c8170e3617ac8e78b0d1bb61782275c4eb0d422182306d221144515fe4d4817d0afe1644808860d177e26a4383c1ff0d0b0584427460d974e2ef4808815309aa1c5c3588fab172515fe85b8a8b03fa07ec13c82d10afe0784153457f85a21ec2299c6d104ea14ca270c4510d0912064958a1b141a120435d8ec70afd120650d8a0d090213842bfc4d51431138650e8a0d0e321c14250448194362834245848113d61dc42288894890328342bf89f90892138450d83ef090228122bfca05112a11441fb44e1891602942a48a191e7213544fc871d08921c821b3d151021a227a121c7f90fc102b68a28e03098611e4306870709c21724056857f043e1dcc1218728815b130c8a28e0308f21834383836706ca02b4095830b0a5a26621b3c4e10a5204ac18585c90a5a0d5c44f80eb009a3bac2bf801d0042087c8db836712be35dc5508d87132e360a270c12b061603241e483c523d214b4270871f1333227c5508a5a932f119c59b4707a28a130c23c87071c0604ac306830b0b9215fc294821f0a5a0cec44f895f1b02361421c8d868c1b15fc26184790b92380c8a28529038e06ec2918fbf0ee6065c0df805106ae0f243064409881216e24bec01f257d25d6044901e92e32d349118b5292c70494324495f9dfa2a124aec5b90e063d64358848706b633b489e9085059216240a98a7d0589255e2058493205d115e22b875a927f06a418147b184f21ec4656493d84f21652477c1b7036a00da474c22503d2414a451c3770cd7181434b86030ce63e0417281e70a2a0c4427b85710cd50de61bc8a46903306bc4f043c1a02e0f02236c46d24451de6224848b23151d2e2d488188a07131c28143a5874a1d2c3bc43a5874a0dc437f419b81a2066a1c1cfd11efd0e061c083828ff31fe445188e903d2337421e8cc691d3335421e8cc4914738fc0f781ed234d0e6e0a6839b029635aa441ce371d1207a473047ff889a11444fb47f98ffe10f46e487f91991218e1ab84c3078e48da41dcd9719c6051c6ec483781a63f3241acc6d10e920a68cb91d3042d208609d89cc903f03bc13748198a8a3b3a3ffccdd1c391ff609d89c68f9f16bc2e147cb876e0ed474d47c586aa388a238c59b08e11eae41a842e8f533e0c69247a182fa04423cfc4dd06561ea20edc1fd03b51e6e2308f3a89bb151c26e81b509e90cae2cf832b0c911e260eb916e8ee73b8c709476991960d5a3add0a11e623caa373c3d70dcb122c254877324451a1687d8faa8bc71af43b844818eea001c180835921550fde18d87751d7a0f3c1fb40b384f202cc85b82d10b621202006c5e3001a3402331c1af138517b60d788888b2b156c3ad90c10fa5160e0128f1b1f7902d613c82d1016a40422b4c1d70f35158e23e81251cde4b3226fc12506464b32238c59f0b463ab21fbc35907ed11b67c38304884f459421643c184f2137a18fc1fd232902ce16880b285231b5438b8426851f377c3b4422f8cc62f8c03c410d80560ae2050c47f014243ba024c159058d00ae04e802b009216ac23f817d0016172a015c09d009211fc086802b05ba44d40fb8ed9057e065c14b904e80570274024847f224604342a480a50b6a139415b80b9045e096c2b482611e2a00ac1f08007078241cc297422f88fe448c272913503ee47440e38197006e0c7c60e41c3a4923c64414402b805648e4003410d8b2a07fc04e4049860606a404e8049088e04342dc8703048217b4957410d8092070c2ca846d0219012618181a9038602742ca85bd0e061b24120811309da0c04024847d0866168c11780110f4108be117809c838f00d49004049860606a40e185950b7a1c0c12086c9222e11b494784ed099613344708049022a04743ff87fd1e1d04362da881f0219070e04e84e503861a0c2c041c38ae216d42c1826306060c940d482c90b2a13942dc8ec919da1c0c38083b70d92195c32f91170dce2b4c13a828f20ee49cc76a84ed21e60a440e381c3009203dc26585630dca177c21d881d08e220222cac17d0139160e272858183760c0a1f2c4551595027604e82b887230c6c1c8439987da0c6c31387a91a5a4b8c7a78398872316543d4409d8f3e16e438186c9222e06a43c487090d0a152414685830a92442413187230e3e20ec0fd809d0a9a211c1f283910b021d342cb808f05851e7e2dc87030f121a1476589811f86220a3c4c5b90e061b2427291b9222e25122b7c523221229ec77a8d550ade211a3add069224e1b1a342c685061606a476a84c912e91a2e2d187a88d0b0c2c0d485b91daa1c0c2c484c90d92195c358895709da41dc22c830102262604696898d132e06e41b8913c86170c0c03a896506062574345830304f2185c4b4875b12c6113c85385b706161c0476387031eb2113c24580111f2a3c2c34282c9217e415a3adc61712be16ac49b8475109e25ac4b484c90aa22584389c4931f11109618384248d170c0c15c457984ea3d7a29fc771168513860268e0f06ad109e91184391edd0fae0f683ea83b713840ed423b8b4635a2036c05500d9033e04880ce80c308ec030406b80aa01aa207c16d0a7d0fae1d388628217037c08543318992491a181c57906620fac2dc87030d9201d421384170d1608bc3c481af1ff6) (ReplayFast.packedGroup 6 0x3e46a18e4d0876020a021c1211c9e03e46a18e4d06b2010c725838501fd020e0418dd2824347e407c8d43071a0e2c1be404399b6038402140f982420d6407c8e4f1dbe004a090c353002503e666d80d900873934724806d1b16336c01e801501f2392c25383a900f617f434b83db06de010a07fc4391c8d03e607c80431c9903e661e8380808710e41b28e468027004c66d80150f69004e1a68e4b1c8a00543dd8cdb00da362c02180ff1c9a004c20e80f70686410430186731f0217fc1bb808500d20b940f383110bb206b413b883c81ef01b46c580f701f2374c3b08e0680274104301861501ba010c2888013024103fe82086030c2a037420f90070026144205dc3a706ee026205bc06d1b16381c66d80d9002a39143dd81ab073a392a036c0bb01fe391c03680b1867e392a036c0b119b601b407f8e47045a391461e82070756144c728406d845a391405b816f00aa035c61e82371c9e12ec25a8e4b02523e9466d8213040e350c1d5818704ce39447e887c3245a109c0364237816e10ec726422d8676391c07fc0b701fe3932109c015264d02de02a816f016d081e0b78055094a005409492f11f8e1bfa0b7c16f02ca350a0b7cfa502ba381c05d816d19b600542f9877c82db188c86b412981ae0dbc1bb82671a8503fe21e80bba35e374a058c0d70e210186978837105ce19c42fa4055802a12747918e4e805f4a640868d88802b00bc66d801505b239340a691af1b1501360958127020a10b200ac015069e392a017c01506a6392a00ac02f002a3fd466d4015809a005401780d7030612f423b8e4d04ce1fe2026c015005e30f40268cdb00c2005402a80b1017630f4017804d0b963f441098e3d19a63d4443240b788ba04aa02ac015005e30f40268cdb00aa01867a792811b1600740a389a880ab30f40178015009a336c07080551c8e0e9c0348fd10b9608341098060809b01347738630802b015472383a700d200bc61e816502be05a46c58e0701fe336c0a38dd3002a04a405b849d1c9e05a40b2814508e210cc08e8b54825305c424e8e4e816f336c0708c3d0b96016406b8715072a43f4138820d00c338f466992271c75005601781651b1603fc66d814d1c9a03840af8e0702d2015472383a700d2035c61e84b91c9e172c0b880151c8a016438a839504e202ac4328e3d041a17dc6548e3a802b00bc0af8e0702ca362c07f8cdb029a393425c8e4f02e2129401e805501f2021c723801500c2392423383a480c300bc0b48c3d0b9603fc66d80e102ca362c0af8e0701f2015472383a700d20e3405b83831c76334c7b380611c85005617280e1074e01f442490470f2a17f41108371002a1a5c3948e4907be0f142aa8e5081ff3fd40174055805e3fd401783cf187a336c07f81291b1609a47a7854902da015477d416d85b248cc7a7805502ca09a42158f548253336c0a683411c9903fe0178c3d01fe362c0a6833881ff0e4c134402f805e391407f812919b60d2416c4129805e245a07fc12901fe336a094cfbd003a1a9a07fd1af1b1600bc722814d10c1026606e9321013100be6a18c3d133200bc07f80611ef503fe4cb8cdb00c60ddc61e806101fe410430286970dfe12942c28fdf208217fc7218997187a0984094822d046a081c72885cb21721d7c1e281611b16393c72490031c0d04a672180dd010a1a040b9816f1ba6381c083861081ff30f40308e43132e336c031837701ba021406b90410bfe181434b83dd0ae209b411082370d0205cc0b78dd31c0e42d4822402f9332336c6a180ff0ce6266466d8d43005e03fe1bb86030dc100be71e8cdb00c60ddc02380851f0217dc0178cd303de26d46c5805b01fe04a472391af06820b62094cd8b05ca0e9c19a830f0622105c2638129235e21440ae8dd30daa381c0b68ccf1c3d03fe6c5806301ea03fc0808dd305b2381c0b68ccf0682391c17283a7066a0c44337885b1c3d26d60a681471c9a374c1af82e5062213948e88fbc933326646a149a99f7a374a4ccc355068a39348418e46932f0eac1d48e510ebe393a353c0d71dd514461bb85108d273fd46a140d78d4e035a33dcfad208112361bb929b20810d0e1a18e4686fb30f42e540d781e2392c727837d094e393406b835f8682391a06bc0c7019203c47258e4f0e52350c1af8e49132e031c06480f11c961ca46a180eb19b600ec03180ef1c7a0ea406b86e10c0618142fb8697005e0f74127848d0cf50d7e0788e4b018e03243948d4301d6336c1d482e906e634f42ff866d090a0d7a1bece4f01ce350c075869306fa3922349c0eb19b603c472583a901ae26641ed86930c021b824ccc0f11c9603244cbc36f06ee459c7224917869a3912432ccdb19a64cfc70848618692393219cc3391c991fe60a68d8a8f630cec722437d99b600ec078837d1c950e761a78e4c801b1324052839d079e00323adc5a70ce9115e4ff889b1426115c504460d88fe4c422bfcb1b13522a2c2bf868316ee4bac0be8ba719ae1d6c5c9457f935218345df8a8b0afe1ec406380d303f6096c162913502fa2d341ff8ba717260f5c0ae815f122e411410b8bbd06d20d6c6fd8f9f1b6e051c68247b1977a05f45df8ba70ff20d643d840a18a920f8405087528ff32efc3fc8ba68c1b2efc169860d17662ef44d485a91516151c51d8ba70f620d643fccd3f1725)) (q (ReplayFast.packedGroup 6 0x90449f89e28387070c1cf89d283872824001838d144a226c4f88a1306b60b62005c9c30706044c51289e30016274c13a81c3035241dc32a86af144a151c00189f1071a284c8198a0923ee27fa0e1ca250a8e0e3400189f1142601d4514851d2066288450489ff099e121c202835b205d002e00189f1071a284c05a8a0912ba28a2001c47f07060e340058675077240dc2d38a1b145204344f190110202000c0e14383871a0e4c2d589310cea0e744e983931262226c09d838d142611f40a285ab0916282424e8ebb1aea0a1c0a983831b9d0e761c68a13073a27c45048485144a4b4c3598705094228a41cfc0b513c50e761c6893107260e562d5867487270e344ff889b023a115a14cd1cd105109ae190879e8177166405d410982120a620d3c39f034d080613182008177164c1354047808e02ea1c6c9e302fa24c21c1c38302d50e2e01f87f511d10e168e8815a8703133c88a432585920c9207bc69b0d6203da1bec93f1da90de60d784ed22360a221b8c1cb24390d860e5835f802608f68e9823c86a3154c796434b81ba123219cc0d921aa345217fc1af14150b668fe8a5083730b64488401988c20064443845d0fba06e216cc1af113906e6223845d08c2006448d82d90372239448489190ee21aec174cec709a906e6230845d03720064484844711fe0fdc45942d98032118422e8909090a23fa0dcc01908c2221a00cc2e9037200644618279088e16dc00888fc803306e4174844705b2243c2db87030cae0c843a88275110a11f415282ff03520a24458811309ba006217fd08700e90b6622381b905d20b642db87030d620bfc19c8343a022054c7d588fc867306e417488d285ff06e4174802b11a50ba629482e905fe21fa188c279002223da174c2e9200a0c442b48ef086230ba41f7831b08ba1dd40ff430f8e023b1c3818f59055a237a174c44705b20ba417fc45d0fb90ba62de870b0d861c0c364830b0352445c85088fa85b311740dc890705b2148c48142d988ba241422385b70e063d640dc890724d60d6480288db06b623d20dcc45d0372241422385bb0e023b1c78b88f48373111c2db87011d8e06e426a90970a3e244a090c5b70e023b1c2ab87031eb21b2488b812105ea42ec51683d9031e124487c41b9888e16dc3808ec71ffa156426a82d90e061ac4086828b037223ea16cc4470b6e1c0476384d512190b4e2de87030d9224fc88b429183fe21ca0e4c307098e0c1430c86c9052106e622781b91f56121420583d507b2103c0e442b1864211d4849845d00b6013214cc2991f6109de44688910e262262138cf8f123109b668d8edf0b0d099e16082c505024b5a130ce211c5108de25e84b5015908b691f8df90c11084e96089b0840f257c61341ab8bda22aa006c55108fe152400641878aa217820b7c1a90fa505b6228848b24d9055e5518abd0dce2ae20a1cdf723c104fe44f8ec0825307ec16982c48243154417f40ff8396004a07ccd871b2a07ac66040f7880a0eba074c78f0a01035e4ac855312a9005600a8fdc816f33dc0f68e76816340fc67b4059816214b405b80d716c2016457740d78a5602c205bc525016302c45b08b6900da00ac57740b196d227dc0368ab50b721c2436c8b650c8a147c5b1406d95de2da45b2806d202225ec38385a925fe43b45b0406d96ca0a2c406880f16ce16e48f985510e1217c476485eb02ee089c2ba83a901c6413202ccb63101a203c5b3855300b22da49398ec9243616e4796840902ee1c2411281e908d501664fb81af16c634dc42f82b124f22ad202ac055149e2934523837903760aec45087a5148a1e9c22d8f41023a16f49478e270236045438184cd09960d3c9578e2507ae3c3a02ac0550376293c1bc82bb1c4e114c4504055949e117422385bd0e0629047e188a0808711dc23c830a803b35fc6cc81ef197500562a98551143d004e00987b100aa39340368d8b003a336c01e80130086392400a841f00c202c202ac341002500761a2801381ae004c0c1801d0026016461e814508e201b48e38e4d1b16005406b8181028a3cec2ae889e803b004c02c80431c92005406b87610cd2381c727846710f5004e02c80431c9201b46c58015016e336c01e801301ee1d847038055097213047278e4b02e2119c070815680270164009801d1f79004e7238e4d0872393c05b805500b201b461e8479097605147de801306ae11c40198d430f5620b477c8395065902de0a180599c8e374c02c843d1c9a3fd407c8d4280b3336c02c8dd31c8e110421e8e4f1c9a12e40368d8b007a010c7248e4705d20eb400a80b71c96038403d85f30bfa19dc3368697254a0d841ee854f2456394205bc4b91db901666e98e4700b2392c2208edf1c9d01661b780431c92391c1b983711a86391402c86fd1c0e02dc0708cdb06961fb205bc06d1b16391c00a843d1c9a0d2c66d803d00f605b42f94083831e4902021c043069e010c725835f002a020c72280ff19b64bc42fe86970be619dc2fb80e100c602dc6a1804303ce04a46e98fbd0ec20074703808701d205c409040e9874e024c06b860b044203541e28e5112ea15541148e3b0a2a38f41b780e88253010c2208121827e393a07fc0b70d2503e61a88012816f010c04180f900260d4405b40f980861d846e9813f1c9e11041af40838692010e02181211c9e) (ReplayFast.packedGroup 6 0xc4624e8ea6830f2e6c228890a824f002c50f8187142d04062e1859b0fd23cec0be83110c5a04c423a830100ba14b409381d707aa00c408093110f8a136437b81e309061cd416e8cd30016287c19e8a1687ab170c2cd8311026205f40ab87e91e76169c48e830108ea172c277895504ea0de45404237846e161a188c52b02fa055c2e187e907aa1b3c35083d90622250c2018259084a25ca1ecc17d0fd225fa1eac17d0fd225fc0be85c30fd20c440be894304b225cc98689a486231fa44ce430d860e48bc212415782ae0c443f485a7225605f41868ed91d390c360ab83110fd20c34593811d11bd0c360ab83110fd244ac0be852d07aa23b448a8903081a1124245830c87ab04745ba805907ae122c228830d9d463b7475341578a5a044c2e1859b06221fa43168191201e0c340ab899512e6262c4d3888105230f5c2058290878b072c42f43118fd23cec11e83c50622055c2e181130b361fa479d80130396249431691cb093a122c753845110e10f1618881570b86044c2cd87e91e7605f41868059047a004c0e5888f1296114442e435f8fd23cec1af431182ae0c4408e84030a5a14ac0e18327a31a243a188c1570fd23cec08e81c30396162c00982c9220246540f141579e76055c188811d10e90c460ab83271e7625320abc3c5064e14b43f48f3b0b4e05f41888abd00b222e42958451156e055c69b8ed904250c460be852d078a3cec08e831111790f1619387e91e762ae408e88c0864f044c2e1859b0fd23cec18689550b86166c0898f3b201e18b4218830d0a5a254418089590632122c236852b15510c662a983d709163c32188c11d1e76230c2a9877884ff112420b8f3b0b4e14b418882f9063218dc76c827e86333c7c51a43119e3e2b5217cc44922fa3c7c34d85e3155109fe09591511b7906de25281b684773334686844119fd06de0e3910523a2070c2248f3b0a4a06dc8e688bf1216122c0e58e60836f112420b8f3b0b4e14942df81b70476105417c423b8b4e0dbc791819b1a1a00dc99380571acd06de2018449082e1a1c7df918d11be122c1838eae816745bc21885a308264a5c477823a8087010c059831104fe111c19383210b6a3adc18c81b5036e11f4147931508590c460218311078a11d498843c5888e0c8409885a308a6229c1d7c0110b710c4605983af057216e42298310875f02cc0be845310fd02ce05983af021a080673285b8816713240218447040211f4059420186321324021844708ea02ce2dc8ed50e061c04364828309cd010e1ea8cdf021a16d40888447115e0fcc13c90b703fa02cc02183f507f208042a1858702fe1f0c056404387aa337c2da811110da13241ec804307890f660d48ed487ab114c2da81110aba189445743c58b721c0476387090bd616d408884470aa242ec2ba8483079e130a1d7c45311f50eae75d82d908d21aaa1cec39d233a33a21cecdd115350e6e107839b073a05246f743879bba051c674420f841e2a7c0f781ed1af5008e1c3814b00450e761cd919c8727057409543438a562b1c1a18392871b14ac1c68ac6872725443ad838d00b20e4c2928ac887272a9c18384ed0da219742638393023a22f21c9c2890b1a3752187cacb154e0d0c55f835b061e2b34086852d159d0c3e89d8307061e01621c6c30f15310d0e0d789cc861f28cc0158acf139a14940d78ac912a216ac56591170d8e1b4c3ee8ed9159a2a9c2a78381157d0b4e0d78d36852311448bf428d9a9a038c06d8cae82430a4484f8f59051a16e43808ec7021a09e415681210a4623e2148c28d021a09e484f8f590d920b4c14888790b721c1409084d706b6148c187429182420b4c146909f0d92445c0d4829106150b4e43984a503fd0a36252828d03fe21cc146c28d0a520482146c28d11ba257447b428d82420a3430682918b721c0476385430b6a129443b826323ea21ec7fb86dc851b150c25285b90e0223dc763887f119a1f741318a690db9048625283430b721c2438085eb1d8e0e342a891f323ae17442ba824d05920f3c148812111ba0bc443f412186860e342dc87090bd61c047638551217615d42538121094a0a44146854905a50e361a1890f09923fec0e14121919a1cc40904343894a16e438487010bd63b1c1a183930aa2475c96c8291073a21da1a1c38d213e0eac35883430b721c0476387090bd612942a891d725b20a441ce887a875716e43808ec70e1217ac395872f118615448f990bb0aae17442ba80e3044e1244826438d8b721c0432f8ec70e1217ac36c838d213e3d64252839304ea154483a90bb23ae15dc2e890f30aea12441138d11052219141ce839f8a3e22021cec60d11b10e4e47e838d890e16e43808ec7217622c44ae88e30c1a2212026c04d08690e0e36386b90a050c9e193807484ef047449241c39132222c43888890706224c1c68277112a169c1b1888d03860e4c44741c384ee225434185250386225a1c9c87104ee2254445838311260e342d38363111a1164376852d0a4a002c7c68765112d0e3613b8895113a0434808815320ba22421c1c87102fa222a13bc27710e2189444442778a562274449851f112e09dc294800a84ef486c24388908387002c1b784c71132153c13b41bd8816124c8ad92230e2e1b2435881bd0609002e49880038006002c0e18a2914360e0c08985b90e06))) (q (q (ReplayFast.packedGroup 6 0x5f479d81450376013c8dc80f8809f3cec00e81450a4a005c695805309b2128c0c380d303c9011602284770ad63cec0228145009e14ac058852523c60fb40bf83992372046c17b902900420c4c053411b825603e67e2914e816305f4022c04501f2013e29581ba808b149407c856b0b4e011400e85bf033614ac8e890cd037e015c0a78f3b1f6214b40278549016206a43ad811a829f0cfc70b411b893a0d5c1e7811b1e4636240c890690d9e1a8436191e100b21144257411b9b6a07448ad912a81633fd477f852b016103e63ad804f008a005c79d80f9028a14ac1a280ab093a005c08d8db5035e362207cc75b009e011424e852b002e3cec055811b035e362466080f903de14948e98d9e8237361c6c28f23021311342288058815745440de8f9d035e09d426491170d8e25e42f240798a4a40a2027c0450eb604aa022c5a70cea14ac23d856b1e7601e47d981130a4a013c4be81e3008a3cec4be81e30156114443940ab803a06ec1098016808b14ac0dd8f3b1cd60e3483b865b0c3e22a409d8151002e007409d814f05be0c3a00bc1c3008a02ac00b8451021211ec2b5839912510426292852b008a042413a892b125a248c493892f098e04561ad89568213011479d891e802f0114084892903863cec48f813b002e3ecc4938485093a3802084c045124e011448e80ab08ea070c79d8045123e04ec00b8fb303ae15ac491892f06d637f200bc01d008a3cec48f8275038602ac49381090236045400b89290c5a168c20982db02b60b0a00bc13b0eba1d6452883ab05b21ab417685ef1e520a4c1188193002e3d740e984c70a5624aa084c1c3123e04ec0a28d7281573cec00e8045021224940e182770256478434c865f123e04ec13a8f291ae60b2405541679e760512084c1c3008a1134492404583860114084817d0ffd04260e1804508a23cec23e852b0a4a04242178df508020c040be8a0d139a283c2638578827307f41604109803a049416d815d1ef60a3c01a87348157411408482c2808b14ac00e822f03863cec2d382db05be05140bc817d0156011409d81391042059c0b6816902be402c10682c482db3cec00e81c302fa169c16d82df028a0114410813b0e3e002c0b689d082cf27243bf80650b4e3e7c10a8311044232c46ae814701be089c0008f5302ce0e8c1e8925d07fe3592188cf9f070e367473c815d25ba37147048e41032e18d4734422186220884112822723ca394a188c0db0e1a3d4c01c803b07460f4423783ff1a1101166f88ddd044e01146e68f9f199a08549898d38842b085477c4045844e070c0228d391fea059477c820d199a190c41d40ab828a070c0dd83111b9a37c46ee8e6b044e011469c8ff502be02ac6668dc30072037c04388a510920e8c244849b1c010c4609d89b0845f169c2958ed906c626f2101c2030b121092027c12b009e08ba0c3c2df030d0c3e0a58dc703da3722169c1af11b9019e03392b4851332dc1448cb883630e740d881ed0513019c6618ccf197d09862d18ebf05850966326819f0a2d084e16f87e0839b44ac0de81d1078a45420dec875023a25320d8cd8d196e364c6c88d8f1b2a052c2538d6b074a41142338d78835b06bc18382890cb2196c36684ea830f0e6c3f04157861a16341bc413195b224545d88b75035e0474299884c820306bc4788abd04ea072c83486c70da2197c31f865d052607cc063c14720ed02e67fa8faf043d02c610f80510e1d00762968101016202e40ab85c30b363cec005801d06be072c6d380c7025605f4566848b0621031e0988cf8803b14b4058800b020202e40ab85c30b361fa479d818702fa04c4095801d01fe230c2268abc803b078c8e681e523a6007c0638eeb0039061e0058361118611445664127a3a24362080c52d020202c405c87e91e760d840054101820202c479d852b15a9040605881011e7614b405c85c30b3a002c0d7859515b504060ab830101720c14368865d20ee06bc058852d001502c605c81010602154c093852b016215c405c87e91e760d8449589bd02fa1202058c0b90aa604042b887e91e7614ac1a6833b030e273c0d692230e3617ac11e85650aee004c0f680b0835b124c5604187817204042a98301024f0c1436386c91d8e1bb40c341018a56040409381570b86166c79d81b0824f040405c81571e76169c169877b1a6e084c0d68283123e05f476c8127061d06c64a9817d22e62b1c79b8ab6830f45c416491328203170c2cd81010172055c3f48f3b06c2061c0d8914b0632248a0d8cf371249061e79d87e90b86055c05c852b06c2166c080823d0026019c0e69173030e3cdc4fc41878b4e0d8c13a8127898e34dc0d8848b0bf211b48ad922305ca0f5c38b878b0df23cdc78241018172170c3f48f3b0b4e14ac1b08101141a24a44dd8ed913d206f450141018b3605f4098892b04ea249420181c9107a248c12c91b8817314ac05c85c30fd20404507852d0016122c2ce8a1f1ec6049c8608f5a817304043f48f3b030e2b445648a37091606bc56b9117215a1b1c56c8ec70fde02e20c3c10102ae1fa40c381af20ee196436691171746061c0d7815704821c5c83b865b0d4219643668f8502023e5493b82c9067a06ec24e8260867b06bc88b815704821bb43f480b905c209345b98bbb1d96298c8e1418782021fa45cd848b030e) (ReplayFast.packedGroup 6 0x1cf4069880b0eda03e6057903281a70024223811d23c21a8c31080b50f9a04ec0a840d19096208c05a87d10012111c0438493088a1cfa05ec277038502c604580850112422c82f40ab980a2ff42b98c06814f3eec10f4079813a259201bc0370e724b82030c17d0575014e83581be809f0c7c0ff4023a66e352c01190d105c101165ff85ca8047002415b401d91464102004c5250011005e0ca8d168013007416f804f093a005c022804f00463cec0048053021201e4775801f03c63ebc441852b0916018203cc0eb0045014e0048f3b004605147fa804f008a005c1a6852d06a60d1429580610d0e09d40298079089223ac05388ec80f337fc6b28df31d6604f404291c5087e110425488d10d7a1b0412780db0df217ac2ba84f91a4d014e02980a7121e0f5c46e4053881a04c2011c52b1e76005c022804f001201e40118053009e002479d8017008a14b403080790046131c08091df0d8e3b1c84b40a7835e1a1c029921f04ea072c46b88f10d8e1b3c35c86c3107a140c21b9070804701e479d8017008a013c004852d00c2008c48788dd11d60f5c22486e4804701e479d801d002e011402780090a5a018401185bf0b4e04240538ab7164a2dbc09d81cb07ae37fc8c98e5c814f3cec00b8045009e0024030848b04fd01e679d8017008a013c004852d00c204c403c8b6b1216122c17c40799e76005c022804f001214b40308131004606bc03c88ed11be103422483071a121ed489f40799e76005c022804f001214b403081310046042403c8ab9164e04ec1eb81451bfd01e60d78403023a450c18682751555018602c840300c22e6c59d8903035e0474186406180a6240456391e104ea04ec0e58ed280a7100c0d7921f0d9e1a848f0868704ea20f2011c52d009e002402280171e76386c0f2814500460164201805302121a1c480918d1205014e02991e10d3e1b340308b9b0f062cea030d21f1e8a2b1a029c90111b6186c4814023808a013c29688cb0a5a002400b802308a2112447888eb118e23b2011c3bd0046007400491d121b23cec022804f0a5a051470d81e5067e0f3c11d8053036e23c437288ec80a7005c00e82df1535008e00e8f3b008a013c29681451c36079419f8079002d00262968525009e018405580531bea049400e8eed093a45cc208815d008a09a416f8f3b028a005c1508d35014e090c19f83370746008c79180088047014c0559173082237d4092801d1dda0b7c03080171e760514022804f0a4a14ac0538243067e1f8415082690802114401183431676463459c40a7814e35240f240ab9e760074055852504b102ae00e834d00c23cec0a28017067601e616f824280c3018402984f120650186029910500c245cc6fa8963032e01e2004c0531bea3cec00e8145082e005c05580b10012342c72f81ed1d09002606e904105b6057428885ff1b82002417386811d02089472c40b19a8a32cc0f68d4e815733f472a81ed1cf501e602991730b46457400e4061803a017c0df819703324572029c05300c23fd40288eff0a561c3c1a6804c80c3014c030805f09e647440df815b1e050186022804f0f1214942968ef5066e1da2029c053009e011400b8f3b00f202c40558f23082e10d421885c90b3e484c27a80bd1b9e38dc030843d068a38ba05ec1af10fd01866c38cd91b9e38dc716803d087a38bc1b2833f1c62018471a40b180f20074029804f002e3cec0558435086217242cf921309ea02c40c38a7b0a4a0792058c04f003a3fd41a9834501621d248dc40b1815238d47178e371a82420c71640ab9f4a00744be81d71e763ecc027801705be29ec77a81df0a4a0cdc1214079803a0b7c03c40a98916261a03cc0790a4a3cec0278d52814f169c28680a880f3059c1a680170676090a029c49d009f013c2e480790a563cec00e8053028a3fd4039847508f204ac2928017068a0b7c10f91b9014d01e67cf805380a6013c23a84790a4a007479d85a700f2078c0cf81a101a216fc2d24079803a3cec16f812b002e083c29580aa80a70074027847508f2149402280171e76014c16d82df097e47340d4812b0b4e16fc296852b0336071c8e891051f7e00dc7d882a100ae46dc1ab8dc11a6a4d5c0e68001154206c4993828880a711d4259852b038e3efc03c8356809f14ac00e8f3b0a4a013c12c80f8809f3cec00e80170a4a051416f80b101a602f4027817d1f3e014c6958ff500e63cec0a28525008a005c1a984c3014e06bc16991510a622a8207ccf3b003a005c292814505be02c406982db0486402c0dd80f904163bbc3b140d3806a00840e381e31dda090a058c01d017a05f416f8525002e3cec2d3832f015202c401081c705de3bb410781bd225645440e581af070641a205ec17d003a0b7c79d81450a4a005c7d281d712fa1bdc0f18243016301e497e404f803a3cec0a285250b4e013c05480b100f20cdc1f384c28163005c00e8021038e3bb40c340a983ca034c3d1404f82fe05f400e82df1e7605142928045002e013c7fa9265015202f4121404f803a0b6c0be804f04c210ba027c525003a3cec027829902fa0b7c0a280b101f3007416d8f7b05be149402281c71f3e3efc1ab852d20161bcc1058565049502c679d8299002e090c03980a7035e4544058813b12a502c66b681e91ad5029e8a781bd225645440e5863a809f)) (q (ReplayFast.packedGroup 6 0x169c2d585c5004e04ac08b82df05ba08c402282a70552227c13282391f7a00c48e881e1184e148c10e8f9d145a074208bc0ef0301025e1a0834f069212e46388c7518de31e422080e105ca303c08b80f51f79009e04b802701de169c15d931d03123ee463d826117d64c14653821d18ee0d041a78c7118ea038411980130472096a10ec5a90b4e16ac10e8007038606bc66f42618b4e0aec2d5826107e631da130c4a506820d3c1a484b90f9631d41a58c6e843b171c2e2814b029a303c8d78044812f169c2d582df04c1009e2e385a70b56171477f834d06aa0d141a98fa51fea05ac1d087611e86009c04b82df0f4231da04bc5a70576495c984930118ed009e2d485a70b8a001c0d58303012e009c10e42658b5604ac2e385a70b8a01145e8889f01da3bfc7fa824706a60e84185426182fa1e84627402f8b52169c01741a7834e0c0a103c5a90b4e06ec10342318b8e16a42d385ab0b8a04ac118425b903e025c790409ba536026a121c55b048509665d785511761092e2a989aa8487154c5da423b92be2fe2118c367008908be27b836081a747cc2a88ed7049a034a116c55104431b7c38c8a3881b7036c12942138e023b1c3818f5912ce0ab44b441db84ca4bca045c08b15e6147c578821315f216e438186c903b62bd2109c2210117084c57b822f01162bc4116852b15f105b607183a902d908b6116821315ee3b2416482790582168457a422f8a9e2bd2045c21315ee139427b8231045e022c4eb423184262bdc2a985d11082275a117c21315ee154c11782310ae908be1098af70aa608bc2bb82318dda1b2490f89d6845f0ea40bb822d05161f6c11380e30337412c0b640e98aa6131c14585b901d2486c1a892731d921c2447486d90bd63e2c7b78e67074e038c0cd422d85722be42958af1042a043457c4215842a08862928af2842b2bc454a821315ee0dc44eb4213842614a4578421384262bd42968af915e604342dc87030e023d647638eb083b7076c88b421395ea146c57884c90a42076c76a8af883b706bc4eb41b5865606d40ed420fa022172c08792d68333168c139912d086502160cc91aa80cf02140334209810a3db20efc0851a4d075e0428d22839f02143374005810a00120e6c08526b106e60428cce836f02147b241b1810a21220d0c0851a21045e0428116833f021440a419b810a39b20ccc0850bb9064e04285d8818302140604187810a1a020bcc0850c1505b6042860e82d302142ef4167810a192a0abd1e703c1053e18381af02ad04f60e5822c8237117c00440f9870a4042069c1f50ee502be1c8839881172bc43178af2801b26bc2a889ac800f246400688e5000e246c05789090d5223fa003c007015e1f74443400d800e47d4443808b1222246c48c800d1165022e443860d1165001e44388b30116001c3068270800f022c1ac88d50eae03e400380d303ea44d412d83e081a703e4045835901a6246c4888007079e02bc484891911fe0bd483384ac81f309c404540d391aa022c1ac827104c6150c23f80a503ee410c0539206811703e448d80d303ea22cc47989190386221c294891120ae06bc36f86c5011643a207cc0d31166221c48c81f50386046c488860d01f1046e82b90a5244103e648c857103ea02bc48488e5116e14ec928825481a7034c0dc80af1212235445980d303521c8c48d8547043a086404a824d110e1834472905f0d1e1bd453140d39166034c443891911aa02bc48480f904c6246c69f88fe81f3151c2d48ef90435034e45989191222235444380d3116e28aa069c5430e46098c698821b02be3c0a068c51f0afd02be46a817d110d022e180830723e22392044c48f0ac217c2043c1af0015021605785b902361c0c7ac80d1027a215438186b1015e021c04580f90112021401580d3104902160458085216e404410481bb23a2071c7788bf10d0a056a044c7030d623d640578089029e00aa044c0870112209442991f5100a3b342c4910c829f03e47ac906520221efc8e8868302b503e67ac86b1015e021c04580f920ca20ac181905523ea207207cc0af010e022c4129055102647d407c830a827b1c0c7ac852901160224434853d099e1d1a098c12b0b564af2068c1310e061ac40684131a3ba02ba08dc11b0fee022c04481310e063d6484687f2826316e4057411b826204f408d87ea827b06a43b380af00ea18343d341318fe604c429487ea8263445c8529064823706bc3c240d1810e022c3e0882a815f02bc06887668163117414740af81a21fec06880af0161042608e805881631e9c3ad810922d602c4042808b1a6a02246a382bf1ab6046c0b0925c8237021404580891a8e426c24f8d630b9a3582084d16b06d1034e82a881281630294043808b01621a0c29380d3100a200c40090850d6a1b6c832880881a71fac043808b010a034c411805920aa0c1c85140d38fc6021c0458085210a1ad434686db06f64194183881c81631fdc05287e50116034c043808b010a417c0588689252a20aa069c8091a7e2002068c0d101a604062318008815f02bc78440d38eee05f4068c0d101a61d5406880d31062022c0e740d381a602bc08081090e7640cc3934109820200240458461016a0b643e441018116021c82a86b50d1a1acc34e8009088e169c04283090e4e19d439b831d20be1d0c294874e81a7) (ReplayFast.packedGroup 6 0x7b425b92f6802f16a42d380170a5d007601385a90b8a06540994017803a01142d4850d002e06ec0238bdb179214245f085730cc62a0a023c50d002e007402280470a12169c2d481bb09ee0d24025806b0ae630dc652895f08964c0a035c00b03de01ac619407f853e0ada035c5a70b560fd2025cca1192230c411481ef007e04d42f985fb0cee194495280db19320e245f940478b52143400b81bb003a13dc0228509008e020c64840478096009c022930b09ee011c64b8c8f186e079c7f68134808f08a42b9800b03de30b40238c2a802f007427b80450b52169c00b8bdb0a122f842b9807f00d60d245e48bdd010e010c5dc407f97b615cc1148bd701c62f54023c1e71ee219f200bc01d008a16a403180471922142464b8573001607bc6388c2d00d6005c7b581dd190a2fbc63f8c1506ee05cc0dc40478a12007427b80450b5201fc0418047191e01040f386790cfe18042fe9041026a2fd400b8c36808f009c022930b003a13dc2d48573001607bc0488c2718de005c0238bea8123169c15b85730b520a6c14f80911812304c00b804717c9024611483a70b520244614823118fa005c7998bec812308a403181730b9a06e40eb81df0bce32341b782e30a62321a041c0272616169c6508c890452077c63a82b705360a7c6408173182d01fe01385c500d6087c10c838900fe30c464c803f1dee04d203fc07f186e326c01f81351fda3f4a03fd197045215cc00581ef185e309c2f3806f053e30a40b98c08803b13dc02280270b8a31945e7850d0a1203846308c6b003a02445f480830432465c62d806f053e3174606823502e6077c2f3807f18bd020e013804509ee2f3c2868c610a1231ac632809117d2038400e8c251cfe16a42d3805512be0c0c62d836f0126317c1c48c631fa63b0c33c8c4d1efa020a049c06301c2009c2d381e71f021a5415b851505360a7c2ac8c5d181a05cc0bc4091804e3194070801d184a171c2d485a70b8a025410f805512be0c0c1b783a10692319c2299326803b009c2d485a700d61e4400b8c5f007200745f4407f8712318a035c05f0f2101161a780450b4e01ac1de83e700fe010c94c9307186901fe03583bd07ce0eec1df85a70b5616a40228c3304e2329465181911b5e184c6c492fb1e0d01ae02285a90b4e01ac619833f04e214ba035c10b00fe011401381b1067e0d1c0258091012602fc2f9806b184a4d4c610406b804e04d461d81eb00d502fe01385c5043219dc7b4818f017e169c2d581ef25ee036421c8c49080e12ec0218a7e831f009c6128c21184607b472b40bf98c230ec62f82e503d602fa048c04500fe042c0d8833f068e012c048809381e21cb2048c245068e009c2e28219012617cc04885c70b52169c2e2872912be069c02a413583de04d2049c245068e19dc0c9818f18a2314c21c82e5254a315c19a8c55076a024c379922b18b1064e61692a5087230bc61a80930e49063e0318027031e07a46308c5f05ca064c21e80f5181a0a8c7d841e983de037c1118f5100f906c627b80a68217169c2d4810b09ee14ba085c33f17ae01145e48bdd004e2f3c03f85a90b2616442d3810b1796447412481b103d246a20d8d2a5260e2f641fd87b8821701145e4807f004e16a42d385c502160fb45e8806f0536086412d82b4821701145e4930717b903660138c6125ee310203fc34f014e13dc02280270b4e16ac19f807f184a2f246168c33068e012c61582e5087230d404885f30cee4a9419a8c2f076a30dc2848c2103da28541f691f88123009c61280df0b4e4d4c03d8c210296309c15b829f181101fe053802700fe2f3c5e980d903d202445e540d980fe0d1c053833f17ae09c402283cf0016036411984391e1903665e980918a122f8476f85cd17bd01fe19f80a709ee009c01f807f18c231fc0f780df044e01f42f98f6925ee31042848c97021608e46298c95012208fc392407f868e00fc053833f04e2009c03f8c7d18be089c0f780df01b2323425d930681b305dc0d8407f804e09fc98384bb087231a2035c02700fa01fc06c814d00d62ff213fc2e5007e13dc1e781ef01be002c03e85f30cee10e419a83b51e1909c627b802717ba319c6498347007e07bc06f8c8b00fa0b942f986771ed20cd41da8ca50a12311c05fc18d017d09966d68b7a83630ecc0d8423982ee0edc0d8423397aa2f5c5e492c31795036601380df01b22fa2053c5a90b4e14ba025c23917aa012c5e44045814e0cfc022823283bb009c2d485c5032a0a7c8cb81339a6206ea022c0450b52169c1a791050a5e099409982b7057609c42c8859705b60774392427182664ba4220843d194509962d485ab024e169c2d480450a5e13dc1388c0117ee010415b802717fa0a2c14f826517f509c62d491d1069e3ef42d385ab1832304c20f814d008623ca119c5a917ae0d3c8e88bdd087a3ef45e24045808a31bc053c05f004e16a42d585c50376071c827832d071e029a022c0270b52164c2c885a70b56071c62d8bd10a5e0cfc1a784f718e231dc02280130a3207b454883ad18e628541f68cfa808b009c62d80df0b8e17147fc823318f601141da814d209109960f6822526824d4a130ca01060e27ca12dc58112bd08e6020803f185508ce02d879084632f4c8248c7c843b29a45b84117990601bc63b4027849a171c2d485910b2e)))) (q (q (q (ReplayFast.packedGroup 6 0x5e00b80050b4e16ac1aa811118ed005e0078c750a9a00142e385a7068a0d541a68c7118ee130c63784830be2001c8418ff517d5003e1a98005800a003c01385c504d90016002834f000a003c1fc803f004e169c2d58041002e00bc0228523142a4c1c023801d18ba1734635401d83da007421c8c40803b440400e84391859011e0138c69186a07b4624910100390116007857d000900be002800f0afa328c00b8c830b9a329200bc041000a003c1f483f907fa005c0228ca3192600bc2208c18805f0a7401740458b56169c40882d50e9a0ad2020c33f0009005e002800f002e003c00285a70b56181c63b403f800a00fc1a78bdc807f003c00bc5a70b560fe40884005804e00fc9858063001e010400b85710b4e00146338c77193a328c60c862b056e0a7c1d48c83188e05dc1138046800b009c01f930b00c6003c02085710b4e16ac23284a5008a303c6068c1718360aec1d482db07be30443488227000901162d385ab08ca003c01385230b8a161c2d48145235e3ef4145803123a2436c02581c3008a09dc0be82bb194e025c0094045804e2fe45fe838b17f500fe00780270082005c2b885a70b562f3c5ed8bdf178a2f7401f83a906822f5c03484650ec22f442528bc70c560f7c0b88bd30d22089c0c34041804e003c2e285870b5201140e3805f1ff2005c2a685710b4e16ac02d8c9f17be31a464a8c49044a0e9c0f683eb0ca617c427d80410c32280202dc06502ea110402d405f8792403202dc00f0ae2009c6488c6117ae310401f83a9044a011e0f68166808b005c00780270b8a161c2a685a90b4e011402585092202081410c804712be3cfc2208c6103de2f5a023cc35088230b2022c0270b8a161c2a685710b8e169c2d5852300820114500857f098e18644f98a27072e1b5470f84ff0666110464f8c69044a194a022c0270b8a161c2a68523008216ac2db87090db201144fd84c71e7e110427f4045804e16dc38185c50b0e153402085c70c2e01141858397125d011601385c50b0e15342d3804504be07dc7fe89e8808b009c2e285870b4e02b40be834105764c92020c5a90b4e16ac50e89f90b6e1c0c7e181c2807f009c98580e3179d005e2e384470986169c2d58110801f005c0228027014e13dc023800f007e2f3c6268c3b2616395c7b485f3004e16a42d5903b00fa309401c803d23a204b45fe403f801e011c05384f7002e011401385a90b8a00fc0dd8d3103160104985805b188a089496792f480b7009c98585c50b5206ec698818b003e474400584f70b56016c03e803d025a2fec05583eb0a0e300a02dc5f30bf63da432892f504a6088c61c4041808e171401385a9007e06ec698818b0436003c00580a709ee005c0228bdb179615cc97a8be10c72141c33f8082801f011c0538017008a009c2d485c5009606ec10d800f00822f6c5e58bd1179a089407184f70b4e0adc14591570c723e2c33f864f04ae15cc5f08507010501062e280270b5206ec698818b003e086c0e391d10b564c2c0f68c45187201040938bfb028e3ef46054041844613dc2d485a70b56010461f92f10be617f432086770d2e07e40f38c410a0e0d046258c470ae6386468c804316fa3d5c5dc40418b5216ac19d83891f7e310462180a51fa604bc33f804117f5003e02385c5004e16a400b804b037634c40c5801f0436071c8e880a709ee01142d58c65179e313461d8c5b2616003c62f930f06920e247df8c6718c6029402d8fd3025e19fc5fe80418bfa3392007c4f7004e169c020800f18c2079c33e8f5d056e0a2c8ab400f8456009c1a08c6700b6003c03d405b804e16a42d5814d024e2ff2023c045004e169c02381971f6e413c01c805f00b601ac6328bcf17d2317c5fe930b20820ddc335932718c205341a08c6680d701ac0238197209e016c02f80391f6e029c00b8045004e169c146808703da31145f38c3f17f641041bb86050cd64c9c34b8c41029a386428383411949021e0138045008e3edc1468197209e017c01c80a70b4e2f6c5e18bd520820ddc302866b0d2e2f5c70c850717c101ae0238fb7008a065c827805f00b600e40538017004e169c005806b051a021c5ed8bc317aa15cc820837717c219ac2838bd6810f021c19c8bf2810f13dc2b98087187e323c1f585071909021e27b80f30be617d433b860103ce41045fa850717dd01ae0138c65179e2fa462f867b01e5011e013803f184a005c61d818d179e01149858c650b4e012c00580a709ee16ac81d81d5036617cc33b8f6903a645dc97c8f2d04ea141c5008c6103ce1ba420182eb1ebd00fe00b804b0016029c27b8045004e1714035803f17b62f2c2b992f717c218e402385070cfe087c041cbd7254a079c60f403f814e005c025800b00d613dc02280270b8a4c2c01f8c450ae6312c0238507043e310481d85f30cee3f4c0f38c43071230fa01fc0a7002e012c005806b007e13dc3fa92f680d713dc00b80451792308461883eb0ae630b42838c368097012c0358bc903da3082035c1ef0189012e0138bcf184a07ac61d4047814e13dc2d485a7008e005c02280270016012c5e78c2518764c2c81d895f0be63cb47b49176809713dc2b9804b1792308461b83eb0a0e30b2025c0e30b52169c4af8ec90be2089c1d48177033e2f2c01f81cc808f005c022802717b631146328c312616) (ReplayFast.packedGroup 6 0x3640688b6f009a2d1406d8bb90b721c0c3588f250005036e05a8b1281a303640688af701a209e405a8b7d0b72147c381870123aa2dd2068c0d10fe225aa068d01704d614ac02680d1216e40440fa81530006058c06d8b530c2628f206dc163000609e42dc87010e0a3b1c06d923f06b62d2a06dc00302c6135c91f8ba481b32ed42958bc1004716e413c802281a3405c13c81b5218d032e282850b00d5031e74a8e8f08ce382a062cf590d92132429b9146800b001410740bf800a0ec205cc005020502c600283c0815f001443140ab800a11c2053c0050b05028e00280ca804b001401240a1800a0d8a04bc0050acd025600292ba8127001476c4091800a3be2043c0052509020e002884e80ff00148da407d800a3d1a03dc00505f501e60028ee080d700142d2404d815e0e540268461001240dc2a4893680d3001433a404d800a013433a87d5009b013481b85450a9201a4086894080d340dc2a48948809b013403483ed07e20622034cecb009a0fb43cd855f00d207fc00181bb129201ac735848720fe06aa035c49d0152010c71b4069869e013603485491c2a028c18d847b1eaa1dd42b4804d08ba3bd41b64069800a11ec80e800508f601a42a285ca80d301a41cc806b03b20152035c52f00d31e6c1cc8f4880c3065c85b405f823a3a62025c0050b9500be005893512b1008e0088002802f237c09d8aaa8007000c2958003002e118c004852515fe00bc01187cf0a5a276454b83711605008e001801708c6002401789d90006118c004852515fe131c159852d1606477c362804a802f0014001806100121184223805f005e005c0118abf11762acc245877922fa153434d8a310d7a0d8c2548647154a0f5c561402380060184004846100be00bc0018009088e008c7918b550276019608e8fc30c3a0542011c0030012111c24e802300b223d409d81428047000c0048447004600148978275002e0d8c46c8307224a132447d402380060024473813b0b82008a030c05f093a000c57d8a9709162324228813b1e3e085423081451c01017e017806100be122c57d40618006017c2968b0313b218bc2928afe80bf02d4001402f80062bf4004846308c223dc5bf8b57225e02d4560401d8aa20072001c02f00060ae413c802f0b721c0476387031eb20184156800315fe148c02f406180062c0202fc0031602000c581802f00060ae42dc87011d8e1c242f5828b23e642ec40b8edb044e05dc3ef805b859e19940b6404b95fa2c042a88279044100fe26f80b0800700bc00b803f005616e438186c9009603a402d8003035e445c5ca405b800a005c942803f0096131c1be802e8097012c017803f0b721c0c364805b060606a488b8b950a462e3a02dc00500b6012c017803f0b721c0c7ac86c9002e21e49428b9480b700bc93e803e809700bc01f927d005e00fc01585b90e161b0c3818f59002e405c85b901103ea07f40fd815905ea028459a817d1706113c7f48770807f016c01f801702fa00bc02580170c1a017c59a84990a3e2cca02fc02f0096017c5c184990a3e2e0202fc04b005e16e438485eb23ae0f5c733851f171d012e002802f0a52005c30680750352151c5ca8a3b170a1fc45ae84550095016e00b817d14da2dfc017805b171616e438487010bd63b1c01780171712475c8f988171db62cc412682c9079e0bc202dc00516fe00bc00b92850fba0c0c5ab81a908aa2e24025ce99023a0482023c5b90e023b1c38485eb102e47cc76d90bb059a0b2c0d0404588aa38ca01fc7bd002d00be01f8b8d05fe2c1400b802f02fa2e1a017c02f166e00fc5c68047172e01145cc83d71d7101165628a75007e2e340178b37002e1a0c5af91c90da219740229076808f2e5c0178b37008e2e641eb803f1d722e32023c00514ea005c582884f00830584808403f81a2001453a80170a522e640178b370a8e28ec5c383d7172e3b6c3758ec70dde1b2c3768f591416496c7588ac4805f001400b836307722e32013c0051da1008e0a28dea803b1b14110401792c2007400b89910046262401385251315009e4a78275124e487c0d781cb0c761b1c368865f0cba21ec0638292804700244a789270a3a262c2e0822e802f263400e809d131214a44c78499002d00764b080b5131a264400e8989131a13247fd8926803b16e43808ec70e063d6413c82ad002f147c4c5400f851601e2002c017004e1714002800f0b0e3fd400e802f088e16a42c985910b4e0d1429785191e963d0c10f81ab08a6257a00ec0050b26005c1a285910b4e16a401385c506a6161c29785191e96007401784470b8e3fd41d0821f00aa008c2c0829f040d00be00b80270b8a00bc13e8004805f00bc00b80050b52164c2c885a706aa0d14297851900fe31da017c017000a009c2e2827d002e00fc652802718ce08a460c80050b52164c2c885a70b8a0d141a683531926322c64e857301c614bc00584f70a32077c7a581731866045c0d782191505005e00285a90b8a005c02881bb209e065c7c84017800a0d5401780470082005c2d385ab113e04442d38060808f010400280270b52169c2e28c3312be3fd410f4045823a001a017c0051f4a1714013802f043e01042d485a70475010600b800501d6009c2e385a90b4e171405c8ff5048e0aec5918580807f0d54002402f9fea001200ec34d0009)) (q (ReplayFast.packedGroup 6 0x15600785b90e1217ac36c80590046001401585291b5e016c02a860d00c209545bc88ad16e9018659388ad16510156015802300b636bc2dc87090db2015202dcab91576126455e4055930222b44bf4053804600ac2da812b056e36ac8958f9d0c8a06f2023c51f000900462948004801f00440028529001e011c4a385b5128a12642a88943108a35f415b4047801e001429485470e96000c95c8047127200142a38529001e1d2c00192b9008e20bc44280050a52003c2a3874b00064ae4023882f09320e7a023c9810b721c0c7ac898301a625ba008c2b9000a003c2dc82790a3e084a007c0050c4a003c015817d0b721c0476380112176292a008c01105720a2c0018497092a292c8f987a504a2093c0cd40118b721c0476388171495003e002852902fa2932002c00f002200144a0400f8022003c002899e801f00440028047134216e43808ec70e1217ac008802b0b6a42ec8f98edb0aa2205c128824f075205dc02982cf05161f640074053800a199c3b780c0808f011c008800512ca02b40414047802200144c9812101b241fa008c02b000a011c02985b90e061c2438086b10bd63b1c008828b02fa01548088153000601840368833173e42ec8f98edb102e125c127805a80db42bc7d4855101a10186002905d173901563de80528023014c0be81ff000a16e438586c30e06011c0088bb5173a000c243805516da01342a04055800a115407b853e8023000c2dc87011d8e014c00280470b6a00445cf91f3102e09341924011800a16e43808ec70e06014c02392d9240a1544164804f00aa0c0c5a28011037e46fc2d184df16dd015600280f7009a2dba029c047057216e43808ec70e1217ac145800500562c443f38b1323e63b6c40b90bb049e05dc02d4047808e11e40418087000a1604523404783fe011c01182b904c6000c15c85b5064a4812023c087000a16e43818f59173a2ce4001835b24d6148c5cd402b808e00ac02985290b72002c38487010bd63b1c030805504aa01b476d84a704121e1c026878c80db27f402689ee80ab011c294805480c3011c29485f100ab147c00a40538056115403b40478006011c2dd870b0d864284015404780560014319402b80a614a40158047124100ae01590b703ea002c02980470b721c0c7ac8929125e1d2c846800306b6248a029c047000a24aa023c005008e27740be8052808f014c0be8529001616e43808ec70e1217ac3c0804713c1014e3c98005141a16e43808ec70e1217ac50885290016011e85d881723e63b6c0bb8227034100ae15c8005005628340be892a80570ae4294800b005605f43c989cd008e2842015c52900161d6448f8047125d0016030810d000a042c04e830b018a01540368123024a00ac00180530506132408a40c580da0014085809d061601542dc87030d924b341809147103102760d4806d8b721c0c36484ed0602001488b805504822a1c4b440558b721c0c364800502160c0c0d484ed06020154966811304810156085830309ca03e2029c5b90e020a0c02984c70bca102c001405381622c5a015c0050216139402a806d08fa00ac02980618006168c1d7402b80aa00ac08580610605014e029830280db16e438186c902160c2c0d487ac80ab015415c85b904f21c14116810b15cd0156085806d061616e40d487030d92445c573800500aa042c036809d061606a42dc87030d92445c5a78f1d2022000c94e8b3c80db042c0368ae9005605f48088b3f253a000a036c0050d060152002c10d0216045c2dc806d000a185c382827915ce08b4574400580da16e4381869b0d92001410182870ed5001608580550606001410590b6800b042c2dc87030d9201b435881a9222e13a483484c5169209e480885b100d6054c0028b3d1f52000a036c06d0216045c59585b90e0a09e41168b2880db045c2dc87031eb201b45bc84c9000644340fa90b715ed01b6001806d0b721c242f58703018a4952036c12704f216e438186c90b6a13a42c4837f090e01b40be808a824f042c2dc87030d920c2c0d491171301045e2dc87030d92049c0d48117021604a43b585b90e061b2488b8ae68253045c2dc87030d92049c0d4911715e9049e02a810b0616025c085811709ca022c7ba86171ff61324573411782160c0c08b85b90e0606a436490690b721c0c36481a9222e148c5b941178352042c2dc8703255e0c1c364911704820474470410b80aa024c026810b022e009c02a411780aa152408b81d11e263e7208bc5b90e0609040d789290b721c0c12081af124a16e4381869b1486000a085c055021611dc041410b87de01542a4810b04c6161c29191690305042e2dc87030d923ddc4b440c3a20a030a07bc45501ed01560858055005616e438186c9222e06a418187011d8e3d6413c82ad014235f44df410b80aa1ef44a24055926e015452085b90e061b240d18a4b0992451c88b84190961015600185b909ca16d438186c902160c041828a490a460152085cf490d160042081cadf15ba1aa455840e996f62cb4132833081c306a418180db035e098206dca85176e000c06d8ba101c2268c58a8859010e2ee42a88d3f0f660d640a981290e4103864e580db17422c543d4886f0d6e1ac438e86bd134649dc341854d043a191a06dcb1502fa268a056c543096a01e425e80ad108d0366243800281a3) (ReplayFast.packedGroup 6 0x6c23c809f052e17a4737806f02f612e425d87af05aa0f1c1ab403f800a025c007817d005e120c16480db007e0b5c251403f804609e405882c7016607d42ea402f800a05f400d802f00a6158c0368037006a00fa037c279057a29bc10b406d806200fa029c00508f2003c06d80530a92029403c816b1dd244841808f1906b201240fa91ef0045014e002817d00a6035c002800f02fa036c183807680a700140078003012e036c0298279058e07d401184c910360112029c00502fa000c00780db0f5e09cc011840b0a1d011629c910d004900be2d18023058e07d42cf859b0592000c002809702fa006c00780db005e011402982f300f61044036807f0a9a009407c8519060e01ba03fc0db004613240fa85390db61c6c03f8f1701a101fe0fa929280db008c06d80b3239d014e2d1800502fa006c16381fd08f2014c106804a80a711e40b58963020a1052022c2fd06d500be2d182c703f611e42a480a5019e0f8c7378ee8800b000c03f802300d200bc002804500ea0d6c00780db0992014c2c68273227a0b0c35b82c90e3a4a9a017c069000a008c0178ae100d900be011800f01b6132435485710816024438b8f590df24824968400580d2054c03f8005008a01b424980810045001603f8153001e036c0178023099201a4011800504ea1edc029c11500e900be00780db005e037c35a86db00a601fc04e405380a642da04ec09d0d52008a06fc02f00833c94011402f890e01fc0a9806901223e5c797400f8a3e000c294800f0046183407180b300ee133c389400f80061fc498880c7008214a427b80b302fa008c306800f00da00bc04484870279003e1ad8099001e163a063c51f01c5031628f80da811f03142978547011e21f4025817f0e9a03540fd8266811f0314297817d000e1594158812b016636ac15b90b7202205fc0fd808e818b14bc00380c7018a03241f38faf019a09ac0be812b0e96499407b83a3094a02cc2b28dbb1986037c2798db081bf0ddc8208fa10dfd031e0718023099e14bc3a5817d0906000c20580b3248e017a062c0e30046133c1f3852f0e9602cc2b280c509b6000c1b583cd065e13fc36a86d91eb21c6c1c0849301bd03161f3854709ea1f5c18b836b0799014e0298022800f04040be8007018100962a88074800f031408993190b3e166c08d8d2d08ba0c8c0bf8025000e3bac09b40c582fa044c16d8d2d06460c5498c8ebf0e6902b623080088133133c1c0835b080a1b7c925922921c1024603a84d50045020e09580bd1b410126140804880df01bc063407f81060974043807e8107020c04382ba810702440418087015a06240738a8d004615c407e8003018a3a847528cf51ab20d741ad803b013102b60418087226d024604180872415020e2a1808300f208da043c0230a52036c131854301220fbc2c3854d010e431408181da810f024404380270305024629180ad0a86098c699884707fa060c071852904c6150c3418091009644640fa855b01b61f4c0709292815b150c131854d0a52036c02580ad0ade024488c871f020707d40b74053899207d488640238046014a002c005020503a600280e881f3001413240db800a036a006c0050019001e002800681ef001409f40e3800a15fa06fc00512e1035e0028af881a700144a440d1800a32d2062c00525310306002889e8167001430940a9800a25b204ec005164102260028ab080ef00145754075800a2d4a036c00516810186002893280bf00144bb405b800a266a02ac005135d014e0028b1e808f00145274045800a2eb2021c00515bd00be00289f2805700144ad4029800a2612011c00500462d44001802902fa2eac885802b000e00bc1488bc0805f0014003802316a200a40be87dd0a522dec06d811d029e289a011c023012600a2015c005135a001456e80072022054c0be8bab09c2000a014c0051359008e0028a8e8033090c12c4011a32e078c3789194801f121c02c400580060804008800f000a16d4190804d00ea06a402380230a5216cc2dc87030cae00a405480030b721c0435287030cae010c026807503520c842f880d720ee044c059886b003100a623e8199252e1374152832b00d5008e00781ff008e0014007852900b500460238011000a00bc30680750352003c29485b90e06195c02a80230056014c014907707ca3a62014c00f0046015400280110a5216e4017860d00ea06a40158053008a1c0432f87090c7a1c0c142811f023201b437c84d109a600a456d8ba910ce072c793808903e207cc16682cb01be06da014c00f0046015400280110a5216e4017860d00ea06a40158053008a0a14381806d0df2134c2688119023e1c242f5805f167a2b2c41f80291cce0d440b482cd0596038c1e9817880bf16e4381869b08aa108402f8807039d017e38485eb108501165dd8b49008a2e8a029c5b90e121b64029806108aa017c74c828500da1e6448a406d880a000a030cba51a2622b456640538b721c0476387090bd61c0c358865700a648542bb857504a2093c24c883916762b2485d881707a641dc0bb81190182000c314815523b1014e2dc82e90e0100be00780050a5216e43808ec70e121b640118053005e126485d80d91329014e00285290b721c2436c8565134a092c0294011801e07fc008805b9d3a251424c894680ab003c02a81ff1275))) (q (q (ReplayFast.packedGroup 6 0x2a3479e808501863aa476e8aed00ee156c03f40e18322159424180e10382455400286f081c3120c0028ea901c2038c065915481c70cec74982f71d3e0cdc006833f068a071c01c8cf32122154c10840e183c6079401a8e2a81873cf485440b580460cdc7f98411085902be05780b5066d001e00380c281bf001c52440db800e4a7a06cc0071199035e0038a6e81a7001c2c240d1800e20da067c00712c900163e780048197001c16b40c7800e2932062c00723d101c600380708183001c788401b800e006a05ec007151102d6003916a8167001c52c40b1800e259a056c463000902ae2df8004815316bc00240a58b5a001204fc461000902760038b08812f001c5884091800e2a4a047c00713b9022e00389d48113001c5724087800e2b8a042c00704dd020e00381888103001c0c0407f800e2c7203ec00713c101ee00388ce80f3001c5874077800e2c6203ac007153901ce00388b480df001c4ed406d800e277a034c5c1000901962e1800480c7001c523405f800e2a6202dc00724a602844ea405780fa055a029c007030901460028461004610d419d8db3000a1184011842f082636e421e8fbd1ae100ee003808a80730014003803b0072389429581c3035e233201cc00f00721d84002852b038e379c028805308763a8a029c34108823a5a028c0051d4a40a474b843d1d46118c24e4039800a00ec0e1852b00a606bc7128f03037e014401c805719e21bec6ab4053800e00ec466403d800e26ca01dc005000e00ec02d8cf1235e3ef46d2814d1d46118c94f85851ce200f41a08e96807b016c6788da5029a3a8c01e800501ea00c402d8cf100be0a2c03185250a56014c0f091d105ca004c8ff8e25044a0634042403b800e001402d8cf100be16bc14580631bce06740a58ea308c611840c2929f0b0a42cc1c981651ce238346ab80fb0076019474b85250a56014c0f082e5002602ac8ff8225010a02540c68e2480cb016c6788de702960d04751405b800a016c030c007226d017e003805f253e1614738806500c205146f3406580e647fc0f791e51c49018600387fc80bf001402dc463000a3a8c3e7805b1b4a3ecc6f3814b1f4a33c202dc14d029233c40a08de680ab00d439c81388093069410b4017800e47a425140098566001e00280090b82001405a800f002e012402a912b017a001c0de806501fd0156002805b020201940098055002e0124095800f001214b41a7835506820d246d28cbb1b46020c1d3806905ca03cc2f98677066a13f46d58ef50ad9016e05a800480ab0014004844700be100c02a84230d4618840a88005002e012409580611b460404220805a80d33cf40a28da9088235ba032c00f002e354a030c0050682002202ac005001e005c02a405f800a04040248059002e04ac245805b81ca36a202ac0b5047a20d40094017802e011e2498002802f001400b805502fa012402c805b0a4a02d402388bd15920424015c5530055011e002817d00920164292804712060724295890080ab00140be804900b202d40348aa7008e236a00bc0050a4a016c05a817d00d20154004844701b2051425586bb1d8e488c24e8ea51bd60f5c00b405b800a02d4024817d007e0024223805b00b223c455e82750a4a05145ba848b027612ac6f586bf0f3a3cf485486611bca37b427e857a80b7001429280b502fa01a401f852b0016100c02d811d008e2abc0a78ad480b7230c193891480ab00141a7800880a700142238349069e37ca024c0ad0009011e002813b0012111c0324045800a02d458340439d8a2dba020cded1d5610ec754403f8a5a0012014c5cd1ce90096665843d19dd008e002847d08ea00240c2400f8a4a0012006c52b000b00940018029000a0124011808708ea009c006931101b613240078075007e1acc020400f9e2e2b840078718807f4a0c0214005807e014c002403f807e034a002c005008900ae858910e80530124014800500a900a602d8025009201542b8808f000e011c014802b00c2009c13a805f035a031202dc025001a012202ac02500a60094022c04500a900be20185e4804b00bc054400da02202d4022815b001a16c480882d104f2041c08780cb055d003605a8087216e02cc2b28045004607d480881530006023c01280c102560032012c493147a0134012400d822211946df400580da021c002800d00de001402d806d010e0034011802b24ee1c5c7ac807901b60bd400186a900ee017c026802880f349dc38c86cb00c2496c06340779a7e121c2028535147d01be036901102a61ecc001406d800a02a2029c0870093034c023c005008e01160be803f800a07fa017c005008d003e9418088800b0014164802f0006054c94540058006102c002817d005e000c0a9800f01b600fc1608273004e008c26486d70d663b3403b403f800a00bc0018153012e003c06d81f50046132401380450dc61b6c35b871b1d9a3c5c03a4025804a1eca017c005012e003c06d8003005e0b1416181f503fa09cc1408023099200fc02286df08161b5a01fc4790a92029403c816b1dd21d4c1948f18805f00140138005005e014c00780db02fa008c26480970906000c00d803f0802168c16381f503fa011432486e301d21adc7728076807f00140178053001e036c01184c9012e120c1648003007e01240fa80450db61c6c2e9405382fa) (ReplayFast.packedGroup 5 0x1c011842f08260c8c18a800f09b2128c77980130002001488091948003008c003842f0b360134007800309b2005c009803f094603441e583a3019a0f0c2098fbd09060d341a384a50676168c2cf840106460c541908301055e0b240128153057e057c05181a9002a000401385db09da00640148ceb1aa23a1c1ce8373264d00a600c80291a06334421e8d0e805307b400c80d9029a398a013c4730d661b1427680191d06396c0f68d0680030004028802706e632f46c781ed1b35009e06e809a802b005486e85d6804b00dc8ed400585360012010c0690009001e003803f068e034c06882aa801302a40094007800a013418a800d085201748d78023001e02ac01f80b900ae008405f8009055e012c3a080070a950086002809504d2003c0048295009601ac2a5804909c5004e0048004802300140348356800b0014056800f002202a406d801310ae001404f80bb03c200c401a827b082a01aa009c0110152004c27280a680270034008801309160112009c005013e00fc009802100b22404084802b173d00860098005013e00fc2238021104e425a010c043121d004e0028b9b12163b1404f8b6a8023003c0108005013e00a4013803b00223c7c0e1802500f50046002844700ea01cc8f0869900223b1c3528013088613f493b40298042122c013c09d00de017c012c01101fd00860568005814a001401f800d004a011c0104025800a00f2010c0c7000a018c002862f01bd0016002814500c2029402a8021019602f406b802503861cb4040813702ba019c1634025802647b401c8337004a07b468f4021804200fc0528564804301840528055004e00a405a83370066008400681c7025a04dc0e1809119a500e6669800d038d00a601380c901060f1c1dd84c308f20312013c061007e015400980a5011a0244013915500520092013c041012202940468061007e0ef41ab800d093a009c032859d05820b0c01c804b0046021201cc03900aa004c105820d19a634ec00580151a4223143cb8cf680833dec0308041004e0194006859d05820b0c0fd86f301aa0d5c25192c50c4e02167ff92d68083024402a80a500260234030803f010a009424e8029808202dc0f68028812300fc06880ef0121010600a804080c300fc03080d101da035c048c7330582019e2ce806480c301840138061094a0d4c1a683451f3e3fd469d87c7042e130c07587c30122019c0a0808c80cf00e402a801303f6071468e837507b6019c348409181961cb2033c067059a0242046ce8d1d1610f46f04055814a030c002808d03c61bc400f8054818700140528298810b0214052c0a500c9021601f80e11d4e)) (q (ReplayFast.packedGroup 3 0x26000803b001206bc83486c70016131c142802e801700240d78241098e487c36786a10e2e1b5400285cf09fe100c79a4009807e001a001c0990005001e009800b0012003c006800706de016c0474007800e01b4047808b00fa09e400e841a80130034007801300da023c49e807c800f00ec000c00f0042008c0048001085a10d42d184111f4a001c0578010800f00840118001085a1044209859f086a002401f804d001a03c40388007003e00b401b854b206604c2003c0210046000421a80f1085a020400d8962800b156c2a9803f00fd00060038323062a000402980c10e8a000c01180530166054c816804e8003) (q (ReplayFast.packedGroup 1 0x2240a7811d00f50026001800f007e01da002c003001e01e2001c00d0012002c00880010076024c04380050006025a008c009001a033a005c00d00c6) (ReplayFast.packedGroup 0 0x3400280010006003c05080b08003001400480010ae200ec001800f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29984 : (runProg 6 (evenMask 217) (s29984,get4 s29984 0) p29984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h43 h63 h64 h76 h79 h80 h84 h90 h93 h100 h109 h116 h117 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u107 := (R u43 Z2189 43)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29984 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4523 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1072 u117 117),(R Z5155 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨Z3373,Z7287,Z3373,Z3373⟩⟩,⟨⟨(R Z166 u36 36),(R (R Z4746 u14 14) u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5298 u22 22),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2396 u109 109),Z6582,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3661,Z7720,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z418 65),(R Z4883 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1712,(R (R (R Z5628 u32 32) u109 109) u117 117),Z1712,Z1712⟩,⟨(R (R Z2635 u52 52) u59 59),Z6866,(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,Z3858⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R (R Z5017 u14 14) u117 117),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1952,(R Z5818 u109 109),Z1952,Z1952⟩,⟨(R u116 Z2916 116),Z7088,(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R (R Z4137 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4584,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R Z5184 u84 84),Z1129,Z1129⟩,⟨(R (R Z2157 u46 46) u58 58),Z6350,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3439,(R Z7522 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z291,(R (R (R Z4771 u22 22) u32 32) u76 76),Z291,Z291⟩,⟨Z1376,(R Z5440 u32 32),Z1376,Z1376⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z6686,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z3713,(R Z7756 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4908 u14 14) u32 32) u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u100 Z1752 100),(R Z5650 u32 32),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u116 Z2697 116),Z6892,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3915⟩,⟨⟨(R u65 Z853 65),(R Z5044 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1976,Z5841,Z1976,Z1976⟩,⟨(R u121 Z2962 121),(R Z7129 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4658 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),(R (R Z5237 u22 22) u32 32),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2207 43),Z6422,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3517,Z7584,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z317 7),(R Z4808 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5482 u109 109),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u80 Z2498 80),Z6745,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3761⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4931 u14 14) u22 22),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5736,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u126 Z2812 126),Z6956,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4026 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5069 u22 22) u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R Z5869 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z3117 116),Z7179,(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4243 u22 22)⟩⟩,⟨⟨⟨Z88,Z4702,Z88,Z88⟩,⟨Z1222,(R Z5271 u22 22),Z1222,Z1222⟩,⟨(R u100 Z2282 100),Z6506,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3575,Z7627,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4855 u76 76) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5600 u32 32) u109 109),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6823,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3806⟩,⟨⟨(R u80 Z682 80),(R (R (R Z4983 u14 14) u32 32) u109 109),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1894,Z5768,Z1894,Z1894⟩,⟨(R u63 Z2842 63),Z7024,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4055 u14 14) u22 22)⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5123 u32 32) u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z2057 100),Z6026,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3322,(R Z7248 u28 28),Z3322,Z3322⟩,(R (R Z4438 u32 32) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4539 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1108,(R (R Z5169 u84 84) u109 109),Z1108,Z1108⟩,⟨(R u57 Z2093 57),Z6178,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3384,Z7349,Z3384,Z3384⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5304 u22 22),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u43 Z2406 43),Z6610,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3671,Z7727,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z427 65),(R Z4887 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1730,(R Z5633 u32 32),Z1730,Z1730⟩,⟨(R u116 Z2646 116),Z6874,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3862⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R (R Z5030 u14 14) u109 109),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1957,(R (R Z5824 u109 109) u117 117),Z1957,Z1957⟩,⟨(R u57 Z2945 57),Z7096,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4634 u109 109) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1139 7),(R Z5190 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,Z6366,Z2171,Z2171⟩,⟨Z3446,(R Z7528 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z295,(R (R Z4777 u22 22) u76 76),Z295,Z295⟩,⟨Z1390,Z5458,Z1390,Z1390⟩,⟨(R (R Z2475 u46 46) u64 64),Z6713,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3719,(R Z7765 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4914 u14 14) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1756,(R Z5713 u117 117),Z1756,Z1756⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6896,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z864,(R Z5049 u14 14),Z864,Z864⟩,⟨(R u7 Z1986 7),(R Z5847 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7134 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4211 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4666,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1175 71),(R (R Z5242 u22 22) u32 32),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2243 43),Z6438,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3525,(R Z7591 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4830 u32 32) u76 76) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1553,Z5489,Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6753,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3776⟩,⟨⟨Z550,(R (R Z4935 u14 14) u22 22),Z550,Z550⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5743 u117 117),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u126 Z2818 126),(R Z6982 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨Z924,(R Z5091 u84 84),Z924,Z924⟩,⟨(R u71 Z2022 71),Z5974,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3207 126),Z7204,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4331⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4711 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5275 u22 22),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2313,Z6522,Z2313,Z2313⟩,⟨Z3611,Z7639,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z363 71),(R Z4861 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1672 1),(R Z5605 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6835,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3825⟩,⟨⟨(R u80 Z693 80),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5772,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z2874 u117 117),Z7039,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4078 u14 14)⟩,⟨⟨Z971,(R Z5141 u84 84),Z971,Z971⟩,⟨(R u100 Z2062 100),Z6058,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3328,(R Z7253 u28 28),Z3328,Z3328⟩,(R Z4446 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4564,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1115,(R (R Z5174 u84 84) u117 117),Z1115,Z1115⟩,⟨(R u121 Z2117 121),Z6198,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3390,(R Z7491 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4760 u76 76) u84 84) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z5310 u22 22),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u63 Z2411 63),Z6634,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3689,(R Z7743 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z436,(R Z4892 u76 76),Z436,Z436⟩,⟨(R Z1735 u36 36),(R (R Z5639 u32 32) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2655,Z6882,Z2655,Z2655⟩,Z3875⟩,⟨⟨(R u1 Z823 1),(R (R Z5034 u14 14) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1965,(R Z5829 u109 109),Z1965,Z1965⟩,⟨(R u121 Z2949 121),Z7102,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4643 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),(R (R Z5214 u22 22) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2186,Z6382,Z2186,Z2186⟩,⟨Z3498,Z7554,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4781 u22 22) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1427,Z5462,Z1427,Z1427⟩,⟨Z2481,Z6727,Z2481,Z2481⟩,⟨Z3735,Z7822,Z3735,Z3735⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4918 u14 14) u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u43 Z1779 43),(R Z5726 u109 109),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2731,(R Z6907 u28 28),Z2731,Z2731⟩,(R (R Z3997 u32 32) u76 76)⟩,⟨⟨(R u26 Z884 26),(R (R Z5058 u22 22) u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1993 7),Z5854,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),Z7151,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4223 u22 22) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4675,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1201,(R Z5258 u22 22),Z1201,Z1201⟩,⟨(R u43 Z2249 43),Z6462,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3550,(R Z7596 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4834 u32 32) u76 76) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1580 93),Z5494,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2521 57),Z6763,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3783⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4959 u14 14),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u100 Z1862 100),(R Z5748 u117 117),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u63 Z2827 63),Z6991,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4040 u76 76)⟩,⟨⟨Z938,(R (R Z5098 u84 84) u117 117),Z938,Z938⟩,⟨Z2032,(R Z5990 u28 28),Z2032,Z2032⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7216,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,Z4343⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1234 u84 84),(R (R (R Z5288 u22 22) u109 109) u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6542 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3633,(R Z7692 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4865 u76 76),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u65 Z1692 65),(R Z5611 u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2599 116),(R Z6843 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3829⟩,⟨⟨(R u7 Z720 7),(R Z5006 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1925,Z5777,Z1925,Z1925⟩,⟨Z2878,Z7048,Z2878,Z2878⟩,(R Z4099 u14 14)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5145 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u100 Z2069 100),Z6078,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3341,Z7261,Z3341,Z3341⟩,(R (R Z4454 u32 32) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4573 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1124 u94 94),(R (R Z5179 u84 84) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2138,Z6218,Z2138,Z2138⟩,⟨Z3427,Z7506,Z3427,Z3427⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1370,(R Z5436 u32 32),Z1370,Z1370⟩,⟨(R u63 (R u43 Z2418 43) 63),Z6654,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z3707,(R Z7750 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4899 u76 76) u117 117),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1743,(R Z5644 u32 32),Z1743,Z1743⟩,⟨Z2665,Z6888,Z2665,Z2665⟩,Z3883⟩,⟨⟨(R u65 Z845 65),(R Z5039 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1972,(R Z5835 u109 109),Z1972,Z1972⟩,⟨(R u121 Z2955 121),(R Z7118 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨Z35,Z4653,Z35,Z35⟩,⟨(R u71 Z1161 71),(R (R Z5218 u22 22) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2194 43),Z6402,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3506,Z7563,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z312 7),(R Z4803 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5468,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u80 Z2487 80),Z6737,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3756,Z7831,Z3756,Z3756⟩⟩,⟨⟨(R u43 Z500 43),(R (R Z4926 u14 14) u22 22),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R u100 Z1846 100),Z5732,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6913,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4010 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5065 u22 22) u84 84) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z5860,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z7163,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,(R Z4230 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1207 u32 32),(R Z5265 u22 22),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2258,Z6490,Z2258,Z2258⟩,⟨Z3568,Z7620,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4851 u76 76) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1637,Z5500,Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z6803,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3789⟩,⟨⟨(R u93 Z631 93),(R Z4963 u14 14),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1871,(R Z5763 u109 109),Z1871,Z1871⟩,⟨(R u63 Z2834 63),(R Z6998 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R (R Z4049 u14 14) u84 84)⟩,⟨⟨Z943,(R (R (R Z5119 u32 32) u84 84) u109 109),Z943,Z943⟩,⟨Z2050,Z6006,Z2050,Z2050⟩,⟨Z3317,Z7234,Z3317,Z3317⟩,Z4362⟩⟩,⟨⟨⟨Z162,(R (R Z4741 u14 14) u76 76),Z162,Z162⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5293 u22 22),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u126 Z2390 126),(R Z6558 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3644,Z7701,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4878 u76 76) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1700 65),(R Z5615 u32 32),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2625,Z6857,Z2625,Z2625⟩,Z3835⟩,⟨⟨(R u80 Z798 80),(R (R Z5013 u14 14) u109 109),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5783 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7055,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4123 u22 22) u84 84)⟩,⟨⟨(R Z1049 u29 29),(R Z5151 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u100 Z2073 100),Z6114,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3355,Z7275,Z3355,Z3355⟩,(R Z4462 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4527,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1103,(R (R Z5165 u84 84) u109 109),Z1103,Z1103⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6142,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3375,Z7289,Z3375,Z3375⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4747 u14 14) u76 76) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5300 u22 22),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2401,Z6586,Z2401,Z2401⟩,⟨Z3663,Z7722,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z421 65),(R Z4884 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1718,(R (R Z5629 u32 32) u109 109),Z1718,Z1718⟩,⟨(R (R Z2637 u52 52) u59 59),Z6868,(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,Z3859⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R Z5018 u14 14),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1953,(R (R Z5819 u109 109) u117 117),Z1953,Z1953⟩,⟨(R u116 Z2917 116),Z7089,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R Z4138 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4623 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1132 7),(R Z5185 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6354,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3441,(R Z7524 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z292,(R (R Z4773 u22 22) u76 76),Z292,Z292⟩,⟨Z1384,Z5454,Z1384,Z1384⟩,⟨(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127),Z6690,(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127)⟩,⟨Z3715,(R Z7759 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z473,(R (R Z4910 u14 14) u84 84),Z473,Z473⟩,⟨(R u100 Z1753 100),Z5710,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6893,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3967⟩,⟨⟨(R u65 Z854 65),(R Z5045 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,(R Z5843 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z7130 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4659 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),(R (R (R Z5239 u22 22) u32 32) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u43 Z2210 43) u59 59),Z6426,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3519,(R Z7588 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z318 71),(R Z4810 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5485 u109 109),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2501 u128 128),Z6747,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3762⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z4932 u14 14) u22 22),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u100 Z1853 100),(R Z5739 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z2813 126),(R Z6961 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4027 u76 76)⟩,⟨⟨Z919,(R (R Z5070 u22 22) u84 84),Z919,Z919⟩,⟨(R u71 Z2018 71),Z5954,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3120 u128 128),Z7184,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4318 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4703,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1223,(R Z5272 u22 22),Z1223,Z1223⟩,⟨(R u100 Z2285 100),Z6510,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3579,Z7629,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z344 7),(R Z4856 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1659,(R Z5602 u32 32),Z1659,Z1659⟩,⟨(R Z2556 u117 117),Z6825,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3808⟩,⟨⟨Z683,(R (R Z4984 u14 14) u32 32),Z683,Z683⟩,⟨Z1898,Z5769,Z1898,Z1898⟩,⟨Z2848,Z7026,Z2848,Z2848⟩,(R Z4062 u14 14)⟩,⟨⟨(R Z967 u84 84),(R (R Z5124 u32 32) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2058,Z6030,Z2058,Z2058⟩,⟨Z3323,(R Z7249 u28 28),Z3323,Z3323⟩,(R (R Z4439 u32 32) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4559 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1109,(R (R Z5170 u84 84) u109 109),Z1109,Z1109⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6182,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3385,(R Z7354 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4755 u32 32) u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1341,(R Z5305 u22 22),Z1341,Z1341⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6614,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3672,(R Z7734 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z428 65),(R Z4889 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1731,(R (R Z5634 u32 32) u117 117),Z1731,Z1731⟩,⟨(R u116 Z2648 116),Z6875,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3863⟩,⟨⟨Z811,(R (R Z5031 u14 14) u109 109),Z811,Z811⟩,⟨Z1959,(R Z5825 u109 109),Z1959,Z1959⟩,⟨(R u57 Z2946 57),(R Z7097 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4635 u109 109) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1141 7),(R (R Z5209 u22 22) u32 32),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2175,Z6370,Z2175,Z2175⟩,⟨Z3449,(R Z7530 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z296,(R (R Z4778 u22 22) u76 76),Z296,Z296⟩,⟨Z1391,Z5459,Z1391,Z1391⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6723,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3722,(R Z7767 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4915 u14 14) u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1758,Z5714,Z1758,Z1758⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6897,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,(R Z3989 u76 76)⟩,⟨⟨Z868,(R (R Z5051 u14 14) u117 117),Z868,Z868⟩,⟨(R u7 Z1987 7),(R Z5848 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7136 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4213 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4667,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1177,(R (R (R Z5243 u22 22) u32 32) u117 117),Z1177,Z1177⟩,⟨(R u43 Z2245 43),Z6446,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3545,(R Z7592 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4831 u32 32) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u63 Z1571 63),(R Z5490 u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 Z2515 57),(R Z6754 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3778⟩,⟨⟨Z555,(R (R Z4953 u14 14) u32 32),Z555,Z555⟩,⟨(R u100 Z1859 100),Z5744,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2821 u117 117),Z6986,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨Z926,(R Z5092 u84 84),Z926,Z926⟩,⟨(R u71 Z2023 71),Z5978,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7205 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,(R Z4337 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4714 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1230 u84 84),(R (R Z5285 u22 22) u109 109),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6530,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3613,Z7674,Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4862 u76 76),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u1 Z1675 1),(R Z5606 u32 32),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6838,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3826⟩,⟨⟨(R Z703 u94 94),(R (R Z4988 u14 14) u32 32),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5774,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7040,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4082 u14 14)⟩,⟨⟨Z973,(R Z5142 u84 84),Z973,Z973⟩,⟨Z2064,(R Z6062 u28 28),Z2064,Z2064⟩,⟨Z3335,(R Z7254 u28 28),Z3335,Z3335⟩,(R Z4447 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4567,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1118,(R Z5175 u84 84),Z1118,Z1118⟩,⟨(R u121 Z2119 121),Z6202,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3413,Z7494,Z3413,Z3413⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4761 u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z5432 u32 32),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6638,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3690,(R Z7744 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z440,(R (R Z4894 u76 76) u117 117),Z440,Z440⟩,⟨(R u100 Z1739 100),(R Z5640 u32 32),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2656,Z6884,Z2656,Z2656⟩,Z3880⟩,⟨⟨(R u1 Z827 1),(R Z5036 u14 14),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1968,(R Z5830 u109 109),Z1968,Z1968⟩,⟨(R u121 Z2951 121),Z7103,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4161 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),(R Z5215 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,Z6386,Z2187,Z2187⟩,⟨Z3500,Z7557,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4782 u22 22) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5465 u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2482,Z6728,Z2482,Z2482⟩,⟨Z3737,Z7823,Z3737,Z3737⟩⟩,⟨⟨Z493,(R (R Z4919 u14 14) u84 84),Z493,Z493⟩,⟨(R u43 Z1782 43),(R Z5727 u109 109),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2735,Z6909,Z2735,Z2735⟩,(R (R Z3998 u32 32) u76 76)⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5060 u22 22) u32 32) u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u7 Z1995 7),Z5855,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7153,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4226 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4679 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5260 u22 22) u109 109),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u43 Z2252 43),Z6466,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3551,Z7601,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4835 u32 32) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1581 93),(R Z5495 u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2522 57),(R Z6796 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3784⟩,⟨⟨Z599,(R Z4960 u14 14),Z599,Z599⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5750,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u63 Z2830 63),(R Z6993 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4042 u76 76)⟩,⟨⟨Z940,(R Z5099 u84 84),Z940,Z940⟩,⟨Z2033,Z5994,Z2033,Z2033⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z7217 u28 28),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,Z4346⟩⟩,⟨⟨⟨Z141,(R (R (R Z4734 u14 14) u22 22) u76 76),Z141,Z141⟩,⟨Z1235,(R (R Z5289 u22 22) u109 109),Z1235,Z1235⟩,⟨(R Z2321 u61 61),(R Z6546 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3635,(R Z7693 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z370 71),(R Z4866 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1694 65),(R Z5612 u32 32),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2602 116),(R Z6844 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3830⟩,⟨⟨(R u7 Z722 7),(R Z5007 u14 14),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1928,(R Z5779 u117 117),Z1928,Z1928⟩,⟨Z2888,Z7049,Z2888,Z2888⟩,(R Z4103 u14 14)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5146 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2070,Z6082,Z2070,Z2070⟩,⟨Z3351,Z7262,Z3351,Z3351⟩,(R (R Z4455 u32 32) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4574 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1126 u94 94),(R Z5180 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2140,Z6222,Z2140,Z2140⟩,⟨Z3428,(R Z7512 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4765 u76 76) u84 84),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1372,(R Z5437 u32 32),Z1372,Z1372⟩,⟨(R (R (R Z2449 u79 79) u107 107) u109 109),Z6670,(R (R (R Z2449 u79 79) u107 107) u109 109),(R (R (R Z2449 u79 79) u107 107) u109 109)⟩,⟨Z3708,(R Z7751 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u26 Z454 26),(R Z4901 u76 76),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R u100 Z1749 100),(R Z5645 u32 32),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u116 Z2693 116),Z6889,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3884⟩,⟨⟨(R u65 Z847 65),(R Z5040 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1973,Z5838,Z1973,Z1973⟩,⟨(R u121 Z2956 121),Z7122,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4654,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1163 71),(R Z5219 u22 22),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2196 43),Z6406,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3509,(R Z7568 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4805 u76 76) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5469 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u80 Z2489 80),(R Z6738 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3758,Z7847,Z3758,Z3758⟩⟩,⟨⟨(R u43 Z503 43),(R (R Z4927 u14 14) u22 22),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5733,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6926,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4011 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5066 u22 22) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),(R Z5863 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z7166,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,(R Z4231 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4695 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1210,(R Z5266 u22 22),Z1210,Z1210⟩,⟨Z2261,(R Z6494 u28 28),Z2261,Z2261⟩,⟨Z3569,Z7622,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z337 7),(R Z4852 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u80 Z1638 80),(R Z5503 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2541 121),(R Z6808 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3801⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4964 u14 14),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1879,(R (R Z5764 u109 109) u117 117),Z1879,Z1879⟩,⟨(R u63 Z2836 63),Z7003,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4050 u14 14) u84 84)⟩,⟨⟨Z958,(R (R Z5120 u32 32) u84 84),Z958,Z958⟩,⟨(R Z2052 u36 36),Z6010,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3318,(R Z7238 u28 28),Z3318,Z3318⟩,(R Z4429 u32 32)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4743 u14 14) u76 76) u109 109),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u121 Z1276 121),(R (R Z5294 u22 22) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2391 126),(R Z6566 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3645,Z7709,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1701 65),(R (R Z5625 u32 32) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2629,Z6858,Z2629,Z2629⟩,Z3837⟩,⟨⟨(R u80 Z799 80),(R Z5014 u14 14),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5784 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 Z2905 116),Z7082,(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z4129 u84 84)⟩,⟨⟨(R u93 Z1051 93),(R Z5152 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u100 Z2074 100),Z6118,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3357,Z7278,Z3357,Z3357⟩,(R Z4463 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4531,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1105,(R (R Z5166 u84 84) u109 109),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z6150,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3380,Z7291,Z3380,Z3380⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4748 u14 14) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5301 u22 22),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R u43 Z2402 43),Z6602,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3665,Z7724,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4885 u76 76) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1720,(R (R Z5630 u32 32) u109 109),Z1720,Z1720⟩,⟨(R u116 Z2643 116),Z6869,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3860⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R Z5019 u14 14),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1954,(R Z5820 u109 109),Z1954,Z1954⟩,⟨(R u116 Z2923 116),Z7091,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R (R Z4139 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4627 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1135 7),(R (R Z5187 u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6358,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3443,(R Z7526 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z293,(R (R Z4774 u22 22) u76 76),Z293,Z293⟩,⟨Z1388,(R Z5456 u109 109),Z1388,Z1388⟩,⟨Z2454,Z6698,Z2454,Z2454⟩,⟨Z3716,(R Z7760 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z484,(R (R Z4911 u14 14) u84 84),Z484,Z484⟩,⟨(R u100 Z1754 100),Z5711,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6894,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,(R (R Z3974 u14 14) u76 76)⟩,⟨⟨(R u65 Z856 65),(R (R Z5047 u14 14) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),Z5844,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7132 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4201 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4662,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1172 71),(R (R Z5240 u22 22) u32 32),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u43 Z2212 43) u59 59),Z6430,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3521,(R Z7589 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4827 u32 32) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5486 u109 109),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2507,Z6750,Z2507,Z2507⟩,Z3763⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z4933 u14 14) u22 22) u117 117),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5740,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u126 Z2815 126),Z6968,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4030 u76 76)⟩,⟨⟨Z921,(R (R Z5071 u22 22) u84 84),Z921,Z921⟩,⟨(R u71 Z2019 71),Z5962,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),Z7185,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4325⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4704,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1224,(R (R Z5273 u22 22) u117 117),Z1224,Z1224⟩,⟨(R (R Z2291 u76 76) u107 107),Z6514,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3609,Z7631,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z361 71),(R Z4857 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1663 1),(R Z5603 u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z6829 u28 28),Z2560,Z2560⟩,Z3821⟩,⟨⟨(R u80 Z689 80),(R (R Z4985 u14 14) u32 32),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1919 u109 109),(R Z5770 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7027,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4070 u14 14) u32 32)⟩,⟨⟨(R Z968 u84 84),(R (R Z5125 u32 32) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2059,Z6034,Z2059,Z2059⟩,⟨Z3325,(R Z7250 u28 28),Z3325,Z3325⟩,(R Z4443 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4561,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1112,(R Z5172 u84 84),Z1112,Z1112⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6190,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3386,(R Z7357 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4757 u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1358,(R (R Z5307 u22 22) u117 117),Z1358,Z1358⟩,⟨(R u43 Z2408 43),Z6618,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3675,(R Z7737 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4890 u76 76) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1732,(R Z5636 u32 32),Z1732,Z1732⟩,⟨(R u116 Z2649 116),Z6878,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3866⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5032 u14 14) u109 109) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1960,(R Z5826 u109 109),Z1960,Z1960⟩,⟨(R u57 Z2947 57),Z7099,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4149 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4639 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1143 7),(R Z5211 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,Z6374,Z2183,Z2183⟩,⟨Z3489,Z7543,Z3489,Z3489⟩⟩,⟨⟨Z297,(R (R Z4779 u22 22) u76 76),Z297,Z297⟩,⟨Z1392,(R Z5460 u117 117),Z1392,Z1392⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6725,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3724,Z7808,Z3724,Z3724⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4916 u14 14) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1763,Z5715,Z1763,Z1763⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6898,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u26 Z873 26),(R (R Z5052 u14 14) u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1990 7),Z5850,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z7146,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4215 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4668,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,(R (R Z5244 u22 22) u32 32),Z1182,Z1182⟩,⟨(R u43 Z2246 43),Z6450,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3546,(R Z7593 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4832 u32 32) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u63 Z1572 63),Z5491,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u57 Z2516 57),Z6760,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3780⟩,⟨⟨Z561,(R Z4956 u14 14),Z561,Z561⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5745,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2825,Z6987,Z2825,Z2825⟩,(R Z4038 u76 76)⟩,⟨⟨Z932,(R Z5095 u84 84),Z932,Z932⟩,⟨Z2024,Z5982,Z2024,Z2024⟩,⟨(R u63 Z3231 63),Z7211,(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R Z4339 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1231 u84 84),(R (R Z5286 u22 22) u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6534 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3620,Z7675,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z366 71),(R Z4863 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u1 Z1678 1),(R (R Z5609 u32 32) u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6840 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3827⟩,⟨⟨(R u7 Z716 7),(R (R Z4989 u14 14) u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5775 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R Z2876 u127 127),Z7042,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4091 u14 14) u109 109)⟩,⟨⟨Z976,(R Z5143 u84 84),Z976,Z976⟩,⟨(R u100 Z2067 100),Z6066,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3337,(R Z7256 u28 28),Z3337,Z3337⟩,(R Z4450 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1121,(R Z5176 u84 84),Z1121,Z1121⟩,⟨(R (R Z2131 u107 107) u109 109),Z6206,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3415,Z7497,Z3415,Z3415⟩⟩,⟨⟨Z247,(R (R Z4762 u76 76) u84 84),Z247,Z247⟩,⟨Z1368,(R Z5433 u32 32),Z1368,Z1368⟩,⟨(R u63 Z2415 63),Z6642,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3691,(R Z7745 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u26 Z443 26),(R Z4895 u76 76),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u100 Z1740 100),(R Z5641 u32 32),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2658,Z6885,Z2658,Z2658⟩,Z3881⟩,⟨⟨(R u65 Z840 65),(R Z5037 u14 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1969,(R (R Z5832 u109 109) u117 117),Z1969,Z1969⟩,⟨(R u121 Z2952 121),Z7104,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4650,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),(R Z5216 u22 22),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2188,Z6390,Z2188,Z2188⟩,⟨Z3501,Z7558,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4800 u32 32) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5466,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u80 Z2484 80),Z6734,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3738,Z7824,Z3738,Z3738⟩⟩,⟨⟨(R u43 Z497 43),(R (R Z4922 u14 14) u22 22),(R u43 Z497 43),(R u43 Z497 43)⟩,⟨(R Z1788 u36 36),(R (R Z5728 u109 109) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2738,Z6911,Z2738,Z2738⟩,(R Z4006 u76 76)⟩,⟨⟨Z897,(R (R Z5062 u22 22) u84 84),Z897,Z897⟩,⟨(R u7 Z1996 7),(R Z5857 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z7155,Z3071,Z3071⟩,(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4683,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1205 u22 22),(R Z5261 u22 22),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2254,Z6470,Z2254,Z2254⟩,⟨Z3563,Z7609,Z3563,Z3563⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4836 u32 32) u76 76),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u93 Z1590 93),Z5496,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2524 57),Z6799,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3786⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4961 u14 14),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5761 u109 109),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2832,(R Z6995 u28 28),Z2832,Z2832⟩,(R Z4043 u76 76)⟩,⟨⟨Z941,(R (R Z5116 u32 32) u84 84),Z941,Z941⟩,⟨Z2038,Z5998,Z2038,Z2038⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7223,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,Z4350⟩⟩,⟨⟨⟨Z155,(R (R Z4736 u14 14) u76 76),Z155,Z155⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5290 u22 22) u109 109),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u126 Z2386 126),(R Z6550 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3641,(R Z7694 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z387,(R (R Z4876 u76 76) u109 109),Z387,Z387⟩,⟨(R u65 Z1695 65),(R (R Z5613 u32 32) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,(R Z6845 u28 28),Z2611,Z2611⟩,Z3831⟩,⟨⟨(R u7 Z723 7),(R (R Z5008 u14 14) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1931,Z5780,Z1931,Z1931⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7050,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4107 u14 14) u117 117)⟩,⟨⟨Z1023,(R (R Z5149 u84 84) u109 109),Z1023,Z1023⟩,⟨Z2071,Z6098,Z2071,Z2071⟩,⟨Z3352,Z7266,Z3352,Z3352⟩,(R Z4458 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4575 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1127 u94 94),(R Z5181 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2145,Z6230,Z2145,Z2145⟩,⟨Z3433,Z7515,Z3433,Z3433⟩⟩,⟨⟨Z289,(R (R Z4766 u76 76) u84 84),Z289,Z289⟩,⟨Z1373,(R Z5438 u32 32),Z1373,Z1373⟩,⟨(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127),Z6674,(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127),(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127)⟩,⟨Z3710,(R Z7754 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u100 Z1750 100),(R (R Z5647 u32 32) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u116 Z2694 116),Z6890,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3885⟩,⟨⟨(R u65 Z849 65),(R Z5042 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1974,(R Z5839 u117 117),Z1974,Z1974⟩,⟨(R u121 Z2957 121),Z7124,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4655,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1165 71),(R Z5220 u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2198 43),(R Z6410 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3512,(R Z7578 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z315 7),(R Z4806 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u93 Z1484 93),Z5470,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2493 80),Z6742,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3759⟩,⟨⟨(R u43 Z512 43),(R (R (R Z4929 u14 14) u22 22) u109 109),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R u100 Z1849 100),(R Z5734 u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6947,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4019 u76 76) u109 109)⟩,⟨⟨(R Z913 u84 84),(R (R Z5067 u22 22) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2012 71),(R Z5864 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7167,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4237 u22 22) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4698,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1212,(R (R Z5269 u22 22) u109 109),Z1212,Z1212⟩,⟨(R u100 Z2279 100),Z6498,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3570,Z7623,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z338 7),(R Z4853 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u80 Z1640 80),(R Z5504 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2542 121),Z6811,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3803⟩,⟨⟨(R u80 Z679 80),(R (R Z4980 u14 14) u32 32),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1885,(R Z5765 u109 109),Z1885,Z1885⟩,⟨Z2837,Z7005,Z2837,Z2837⟩,(R (R Z4051 u14 14) u84 84)⟩,⟨⟨Z961,(R (R Z5121 u32 32) u84 84),Z961,Z961⟩,⟨(R Z2053 u36 36),Z6014,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3319,Z7244,Z3319,Z3319⟩,(R Z4431 u32 32)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4744 u14 14) u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u121 Z1277 121),(R Z5295 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2393 126),Z6570,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3649,Z7715,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4880 u76 76) u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u65 Z1703 65),(R (R Z5626 u32 32) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z6860,Z2632,Z2632⟩,Z3840⟩,⟨⟨(R u80 Z800 80),(R Z5015 u14 14),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5786,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u116 Z2910 116),Z7084,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4130 u84 84)⟩,⟨⟨(R u93 Z1054 93),(R (R Z5153 u84 84) u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u100 Z2075 100),Z6126,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3359,Z7279,Z3359,Z3359⟩,Z4513⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4537 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1106,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1106,Z1106⟩,⟨(R u57 Z2091 57),Z6166,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3382,(R Z7322 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4749 u14 14) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z5303 u22 22) u117 117),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u63 Z2404 63),Z6606,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3670,Z7726,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z424 65),(R Z4886 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1729,(R Z5632 u32 32),Z1729,Z1729⟩,⟨(R u116 Z2645 116),Z6873,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3861⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R Z5029 u14 14) u109 109),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1955,(R Z5821 u109 109),Z1955,Z1955⟩,⟨(R Z2928 u128 128),Z7092,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4145 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4631 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1137 7),(R (R Z5188 u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6362 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3445,(R Z7527 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z294,(R (R (R Z4776 u22 22) u76 76) u109 109),Z294,Z294⟩,⟨Z1389,Z5457,Z1389,Z1389⟩,⟨Z2459,Z6706,Z2459,Z2459⟩,⟨Z3718,(R Z7763 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4913 u14 14) u84 84) u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1755,Z5712,Z1755,Z1755⟩,⟨(R u116 Z2703 116),Z6895,(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R (R Z3975 u14 14) u76 76)⟩,⟨⟨Z859,(R Z5048 u14 14),Z859,Z859⟩,⟨(R u7 Z1984 7),Z5845,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7133 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4203 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4663,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1174 71),(R (R Z5241 u22 22) u32 32),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,⟨Z3524,(R Z7590 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4828 u32 32) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5488,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z6751,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3775⟩,⟨⟨Z548,(R (R Z4934 u14 14) u22 22),Z548,Z548⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5741,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u126 Z2816 126),Z6976,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4031 u76 76)⟩,⟨⟨Z922,(R (R Z5089 u32 32) u84 84),Z922,Z922⟩,⟨(R u71 Z2021 71),Z5966,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3205 126),Z7202,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4330⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4709 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1228,(R Z5274 u22 22),Z1228,Z1228⟩,⟨Z2310,Z6518,Z2310,Z2310⟩,⟨Z3610,Z7637,Z3610,Z3610⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4860 u76 76) u109 109),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u1 Z1666 1),(R (R Z5604 u32 32) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6832,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R u80 Z691 80),(R (R Z4986 u14 14) u32 32),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1920 u117 117),Z5771,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7031,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R Z4071 u14 14) u32 32)⟩,⟨⟨Z969,(R (R Z5140 u84 84) u109 109),Z969,Z969⟩,⟨(R u100 Z2061 100),Z6050,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3326,(R Z7252 u28 28),Z3326,Z3326⟩,(R Z4445 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4563,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1114,(R Z5173 u84 84),Z1114,Z1114⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6194 u28 28),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3388,Z7367,Z3388,Z3388⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4758 u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R Z5308 u22 22) u117 117),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R u63 Z2409 63),Z6626,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3677,(R Z7742 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z431 65),(R Z4891 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1734 u36 36),(R Z5638 u32 32),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2651,Z6880,Z2651,Z2651⟩,Z3868⟩,⟨⟨(R u1 Z817 1),(R (R Z5033 u14 14) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1963,(R (R Z5828 u109 109) u117 117),Z1963,Z1963⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z7101,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4642 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1145 7),(R Z5212 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2185,Z6378,Z2185,Z2185⟩,⟨Z3495,Z7549,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4780 u22 22) u76 76) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1393,Z5461,Z1393,Z1393⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6726,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3733,Z7812,Z3733,Z3733⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4917 u14 14) u84 84) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1765,(R Z5725 u109 109),Z1765,Z1765⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6900,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,(R Z3991 u76 76)⟩,⟨⟨(R u26 Z879 26),(R Z5054 u14 14),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1992 7),(R Z5853 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),Z7147,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4221 u22 22) u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4674,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1189,(R (R Z5245 u22 22) u32 32),Z1189,Z1189⟩,⟨(R u43 Z2248 43),(R Z6454 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3547,(R Z7594 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4833 u32 32) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1574 u29 29) u32 32),Z5492,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u57 Z2518 57),Z6761,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3782⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R (R Z4958 u14 14) u109 109),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5747 u117 117),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2826,Z6989,Z2826,Z2826⟩,(R Z4039 u76 76)⟩,⟨⟨Z935,(R Z5096 u84 84),Z935,Z935⟩,⟨Z2030,Z5986,Z2030,Z2030⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7212,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4722,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1233 u84 84),(R (R Z5287 u22 22) u109 109),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6538 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3632,(R Z7690 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4864 u76 76) u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u65 Z1689 65),(R Z5610 u32 32),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2598 116),(R Z6841 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3828⟩,⟨⟨(R u7 Z719 7),(R Z5002 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1924,Z5776,Z1924,Z1924⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7043 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4097 u14 14)⟩,⟨⟨Z982,(R (R Z5144 u84 84) u117 117),Z982,Z982⟩,⟨(R u100 Z2068 100),Z6074,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z3339,Z7258,Z3339,Z3339⟩,(R Z4451 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4571,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1123 u94 94),(R Z5178 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,Z6214,Z2136,Z2136⟩,⟨Z3422,Z7498,Z3422,Z3422⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4763 u76 76) u84 84),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1369,(R (R Z5435 u32 32) u109 109),Z1369,Z1369⟩,⟨(R u63 Z2417 63),Z6650,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3696,(R Z7749 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z444,(R Z4896 u76 76),Z444,Z444⟩,⟨(R u100 Z1741 100),(R (R Z5643 u32 32) u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2659,Z6887,Z2659,Z2659⟩,Z3882⟩,⟨⟨(R u65 Z843 65),(R (R Z5038 u14 14) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1971,(R (R Z5833 u109 109) u117 117),Z1971,Z1971⟩,⟨(R u121 Z2953 121),Z7114,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1158 71),(R Z5217 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2191 43),Z6398,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z3505,Z7561,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z310 7),(R Z4802 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5467,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2485,Z6735,Z2485,Z2485⟩,⟨Z3739,Z7829,Z3739,Z3739⟩⟩,⟨⟨Z499,(R (R (R Z4924 u14 14) u22 22) u32 32),Z499,Z499⟩,⟨(R Z1817 u107 107),(R Z5730 u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6912,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4007 u76 76)⟩,⟨⟨Z909,(R (R Z5063 u22 22) u84 84),Z909,Z909⟩,⟨(R u7 Z1997 7),(R Z5858 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),Z7158,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩,(R Z4228 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4686,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5264 u22 22) u117 117),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2255,Z6482,Z2255,Z2255⟩,⟨Z3564,Z7615,Z3564,Z3564⟩⟩,⟨⟨Z334,(R Z4849 u76 76),Z334,Z334⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5499 u117 117),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u57 Z2525 57),Z6802,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3787⟩,⟨⟨(R Z625 u29 29),(R (R Z4962 u14 14) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u100 Z1866 100),(R Z5762 u109 109),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u63 Z2833 63),(R Z6996 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4044 u76 76)⟩,⟨⟨Z942,(R (R Z5117 u32 32) u84 84),Z942,Z942⟩,⟨Z2044,Z6002,Z2044,Z2044⟩,⟨(R u63 (R (R Z3237 u59 59) u61 61) 63),Z7224,(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,Z4358⟩⟩,⟨⟨⟨Z158,(R (R (R Z4738 u14 14) u32 32) u76 76),Z158,Z158⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5292 u22 22),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u126 Z2388 126),(R Z6554 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3642,(R Z7696 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4877 u76 76) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1698 65),(R Z5614 u32 32),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z6847 u28 28),Z2613,Z2613⟩,Z3833⟩,⟨⟨(R u7 Z725 7),(R Z5010 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1937,Z5781,Z1937,Z1937⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7054,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4115 u14 14)⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R Z5150 u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2072,Z6102,Z2072,Z2072⟩,⟨Z3353,Z7267,Z3353,Z3353⟩,(R Z4459 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1128 u94 94),(R (R Z5183 u84 84) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2151,(R Z6254 u28 28),Z2151,Z2151⟩,⟨Z3437,Z7518,Z3437,Z3437⟩⟩,⟨⟨Z290,(R (R Z4769 u22 22) u76 76),Z290,Z290⟩,⟨Z1375,(R (R Z5439 u32 32) u117 117),Z1375,Z1375⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6678,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3712,(R Z7755 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4906 u14 14) u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u100 Z1751 100),(R (R Z5648 u32 32) u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z6891 u28 28),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R Z5043 u14 14) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1975,Z5840,Z1975,Z1975⟩,⟨(R u121 Z2961 121),Z7125,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4177 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4657 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1167 71),(R (R Z5236 u22 22) u32 32),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2204 43),Z6418,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3515,Z7581,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z316 7),(R Z4807 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1487 93),(R Z5481 u109 109),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2495 80),Z6743,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3760⟩,⟨⟨Z514,(R (R Z4930 u14 14) u22 22),Z514,Z514⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5735,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u126 Z2809 126),Z6953,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4023 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5068 u22 22) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),Z5866,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z3106 116),Z7169,(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R Z4239 u22 22) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4699,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1217,(R Z5270 u22 22),Z1217,Z1217⟩,⟨Z2280,Z6502,Z2280,Z2280⟩,⟨Z3572,Z7624,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z340 7),(R Z4854 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u80 Z1649 80),Z5506,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2547 121),Z6814,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3805⟩,⟨⟨(R u80 Z680 80),(R (R Z4981 u14 14) u32 32),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1893,(R Z5766 u109 109),Z1893,Z1893⟩,⟨(R u63 Z2840 63),Z7023,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R Z4054 u14 14) u22 22)⟩,⟨⟨(R Z964 u84 84),(R (R Z5122 u32 32) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2055 u36 36),Z6018,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3321,Z7245,Z3321,Z3321⟩,(R (R Z4437 u32 32) u109 109)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4745 u14 14) u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5296 u22 22),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2394 126),Z6574,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3651,Z7717,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4881 u76 76) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1704 65),(R (R Z5627 u32 32) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2634 u52 52) u59 59),Z6865,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,Z3854⟩,⟨⟨(R u80 Z804 80),(R Z5016 u14 14),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1951,(R Z5817 u109 109),Z1951,Z1951⟩,⟨(R u116 Z2911 116),(R Z7085 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4131 u84 84)⟩,⟨⟨(R u93 Z1060 93),(R Z5154 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2080,(R Z6130 u28 28),Z2080,Z2080⟩,⟨Z3372,Z7283,Z3372,Z3372⟩,Z4515⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29984 ok29984)
