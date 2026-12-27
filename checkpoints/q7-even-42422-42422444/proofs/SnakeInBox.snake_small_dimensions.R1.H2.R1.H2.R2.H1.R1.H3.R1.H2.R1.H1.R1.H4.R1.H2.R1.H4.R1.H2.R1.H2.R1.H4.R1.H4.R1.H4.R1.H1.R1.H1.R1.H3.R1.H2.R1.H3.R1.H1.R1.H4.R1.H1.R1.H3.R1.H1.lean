import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s39150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473719) (lf 855768598575562778) (lf 57349)) (node (lf 12013838499) (lf 1117009264881107028) (lf 12013838499) (lf 12013838499)) (node (lf 140200686117047) (lf 7896107278036934131756) (lf 140200686117047) (lf 140200686117047)) (node (lf 1558297154224209946) (lf 8412670172889455689804) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 13490135177) (lf 3342703) (lf 909834889216999492) (lf 13490135177)) (node (lf 90067113590792198824411146) (lf 8412526029114077249560) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125908377182341) (lf 8043681235024925491252) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099004218327990436) (lf 134703463465030) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10403094675) (lf 125351036682251) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 9372062965723380514840) (lf 12953460909) (lf 12953460909)) (node (lf 14698520779) (lf 9150503894947532996662) (lf 14698520779) (lf 14698520779)) (node (lf 2007221) (lf 7305793433487435923464) (lf 2007221) (lf 2007221))) (node (node (lf 101715094462601) (lf 1144014369366392843) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 1026932871938015260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430150867) (lf 7822320312737077985344) (lf 14430150867) (lf 14430150867)) (node (lf 3383707) (lf 693635713455046676) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597573) (lf 3522881) (lf 882806692772347936) (lf 1597573)) (node (lf 12148056227) (lf 1117012562409111563) (lf 12148056227) (lf 12148056227)) (node (lf 175926222913568) (lf 9150539918246993887276) (lf 175926222913568) (lf 175926222913568)) (node (lf 121510666338508) (lf 8412679184486756958292) (lf 121510666338508) (lf 121510666338508))) (node (node (lf 112159850864772) (lf 3359103) (lf 891817186803892286) (lf 112159850864772)) (node (lf 3020251149) (lf 7527109335172172431384) (lf 3020251149) (lf 3020251149)) (node (lf 118211393167559) (lf 9150539922645040398388) (lf 118211393167559) (lf 118211393167559)) (node (lf 135255433986214) (lf 5903624711100845686792) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 83418980732527781374738436) (lf 954857684640038923) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388643) (lf 918833285130780700) (lf 12282388643) (lf 12282388643)) (node (lf 114912724082885) (lf 9150611981338590085174) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114783975) (lf 5682263784414951669772) (lf 17114783975) (lf 17114783975))) (node (node (lf 85232590831888008332066826) (lf 900825487650652224) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136901614280857) (lf 1035947767908483100) (lf 136901614280857) (lf 136901614280857)) (node (lf 1098995421161226388) (lf 8412670166292385923136) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326223) (lf 6272586621870053474326) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 891800694129475616) (lf 4630814725)) (node (lf 56628540137507) (lf 810731499300290584) (lf 56628540137507) (lf 56628540137507)) (node (lf 9445602263833815416992) (lf 6863008549512073887796) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 122610177982670) (lf 9371927891819419615318) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 1433735) (lf 864774695634010123) (lf 909835983359918150) (lf 1433735)) (node (lf 1433647) (lf 9371810764144247308312) (lf 1433647) (lf 1433647)) (node (lf 57729796874311) (lf 9372062981116543303732) (lf 57729796874311) (lf 57729796874311)) (node (lf 630829) (lf 7231817306008113594376) (lf 630829) (lf 630829))) (node (node (lf 47832447000599) (lf 918833289090400308) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 1035927976698888220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376005711) (lf 8043681238323460374586) (lf 6376005711) (lf 6376005711)) (node (lf 2105533) (lf 6493929530858903093260) (lf 2105533) (lf 2105533))) (node (node (lf 2214846491) (lf 1144019866924613643) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276715) (lf 8486313016404165951532) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976533143) (lf 9150620994035402981440) (lf 122609976533143) (lf 122609976533143)) (node (lf 3440925) (lf 8191102048734865047574) (lf 3440925) (lf 3440925)))) (node (node (node (lf 581639) (lf 3490145) (lf 855775196047982630) (lf 581639)) (node (lf 12416508069) (lf 7379472332187444281368) (lf 12416508069) (lf 12416508069)) (node (lf 97926681079912863791333380) (lf 8412553066105004310580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 134702523547656) (lf 1892579) (lf 1892579))) (node (node (lf 11879456909) (lf 98965106622492) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 8412670144302153367576) (lf 12819226791) (lf 12819226791)) (node (lf 110514274869385) (lf 8412580088802280210486) (lf 110514274869385) (lf 110514274869385)) (node (lf 811059) (lf 7305658325498614562824) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 837769590141796363) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 963875879145439260) (lf 101717107957911) (lf 101717107957911)) (node (lf 12396576851988690042896) (lf 9150539925943575281722) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140204243140798) (lf 765688909446594572) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 4362346521) (lf 963882479503720524) (lf 4362346521) (lf 4362346521)) (node (lf 35738356244535) (lf 7822257251347178405932) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120885321) (lf 8412679177889687191624) (lf 8120885321) (lf 8120885321)) (node (lf 3309867) (lf 7010483408616565243930) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548869) (lf 3440955) (lf 8191246166121964421146) (lf 548869)) (node (lf 15235080355) (lf 981902375571374166) (lf 15235080355) (lf 15235080355)) (node (lf 140200551866543) (lf 9150485875051465343020) (lf 140200551866543) (lf 140200551866543)) (node (lf 121510733373595) (lf 8486466156383682871372) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 352267) (lf 3424627) (lf 108864000032838) (lf 352267)) (node (lf 11745468587) (lf 6863008534118911098904) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 9371846808334429126708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616103) (lf 1103496271069052996) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12013723795) (lf 139646432673803) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 900814488306286620) (lf 12953460881) (lf 12953460881)) (node (lf 981897982156300482) (lf 8486457137089800208438) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8121147479) (lf 882780300735184904) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715631349897) (lf 918836583665713159) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107974297) (lf 963886874261880860) (lf 101717107974297) (lf 101717107974297)) (node (lf 14698602707) (lf 8486403099391829803072) (lf 14698602707) (lf 14698602707)) (node (lf 3260681) (lf 7674566191972782178324) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3211591) (lf 999900283084193824) (lf 1597587)) (node (lf 125906229436579) (lf 1035953265466703883) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691389089) (lf 8486466138791496826924) (lf 106115691389089) (lf 106115691389089)) (node (lf 8523604059) (lf 8412697198885266473044) (lf 8523604059) (lf 8523604059))) (node (node (lf 139271) (lf 3506559) (lf 936853183077679166) (lf 139271)) (node (lf 11068262641749675245580) (lf 8412553050711841521688) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 127008023109831) (lf 8486466143189543338036) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755017) (lf 666607518621007880) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117110136283283) (lf 1026915282100977708) (lf 117110136283283) (lf 117110136283283)) (node (lf 6863008549520194945170) (lf 1026919677798285340) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 112713566560397) (lf 9372062982216054931510) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 6272559594774731063308) (lf 16577781943) (lf 16577781943))) (node (node (lf 14631002258) (lf 954868683179196480) (lf 14631002258) (lf 14631002258)) (node (lf 16711622809) (lf 1144039658134208540) (lf 16711622809) (lf 16711622809)) (node (lf 5839151175) (lf 8043744292016778559552) (lf 5839151175) (lf 5839151175)) (node (lf 3162391) (lf 7453178242589612261398) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3539285) (lf 7453250307880231714852) (lf 13221568645)) (node (lf 10847144912193109417990) (lf 918817891967795224) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13356277955) (lf 7822239241346715402292) (lf 13356277955) (lf 13356277955)) (node (lf 1144036915530088654) (lf 9150621006130030886998) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1187857) (lf 918817895927611416) (lf 108859033976902) (lf 1187857)) (node (lf 7449485359) (lf 8043681219631762702360) (lf 7449485359) (lf 7449485359)) (node (lf 57729259986953) (lf 7822257256844736544822) (lf 57729259986953) (lf 57729259986953)) (node (lf 1648378493358686254) (lf 693629116385280008) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 84023517546404981246148614) (lf 963869285364187188) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424645268) (lf 900822184887795740) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7449731147) (lf 9371846811632964010042) (lf 7449731147) (lf 7449731147)) (node (lf 140753864720572) (lf 828747003226963980) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 2080595991) (lf 963880280480464968) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844221082) (lf 7084369473998944649260) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999917328870719638) (lf 7896125307828606435400) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195173) (lf 8191210135125922136086) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1630343) (lf 3359079) (lf 936839988938145830) (lf 1630343)) (node (lf 12416508041) (lf 8043555118842196099096) (lf 12416508041) (lf 12416508041)) (node (lf 117111747289283) (lf 7379562419573154644020) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859747) (lf 134699302060040) (lf 1859747) (lf 1859747))) (node (node (lf 14026940553) (lf 105557411463179) (lf 14026940553) (lf 14026940553)) (node (lf 1369121227842879504) (lf 8043744270026546003992) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 936859236700815496) (lf 7527172402059630149686) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007267) (lf 882806691161735176) (lf 2007267) (lf 2007267))) (node (node (lf 18143619768329) (lf 918834388602028086) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802102669479) (lf 1116998268757737500) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027432137) (lf 8486466146488078221370) (lf 14027432137) (lf 14027432137)) (node (lf 2105593) (lf 936849886958714892) (lf 2105593) (lf 2105593))) (node (node (lf 105563922038928) (lf 1026932871938015243) (lf 105563922038928) (lf 105563922038928)) (node (lf 35738356211743) (lf 9371783753541599313964) (lf 35738356211743) (lf 35738356211743)) (node (lf 991317) (lf 8412697192288196706376) (lf 991317) (lf 991317)) (node (lf 3211569) (lf 720660609754202138) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3244351) (lf 999883787054333978) (lf 548875)) (node (lf 1351717) (lf 1035945568885194763) (lf 1351717) (lf 1351717)) (node (lf 1144019871287689390) (lf 8043699245025388494892) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 999920078253867210) (lf 9150566957436944203852) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 24740957921293) (lf 3424633) (lf 114361558220880) (lf 24740957921293)) (node (lf 11745452195) (lf 7822239225953552613400) (lf 11745452195) (lf 11745452195)) (node (lf 56630687899719) (lf 8412634130898297126964) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 134703462858822) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7748434236364146507923) (lf 864785695515344940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 981879282806915100) (lf 3959873587) (lf 3959873587)) (node (lf 44535388921869) (lf 8412679167994082541622) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800631) (lf 891787499989942280) (lf 8523800631) (lf 8523800631))) (node (node (lf 828746454143238280) (lf 963872583899070522) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136902151184567) (lf 1117009263874179100) (lf 136902151184567) (lf 136902151184567)) (node (lf 14698569875) (lf 7896125303430559924288) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 855785094202769428) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3342663) (lf 7674701306558673305632) (lf 872488965)) (node (lf 12148056197) (lf 1144039658738401380) (lf 12148056197) (lf 12148056197)) (node (lf 106115557171361) (lf 9150566939844758159404) (lf 106115557171361) (lf 106115557171361)) (node (lf 69825364451415) (lf 9150611997831264501844) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 253963) (lf 774702701744422923) (lf 7674737355146901635140) (lf 253963)) (node (lf 95119232770189) (lf 7379562404179991855128) (lf 95119232770189) (lf 95119232770189)) (node (lf 8486466157489772093574) (lf 8486484157588052852788) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15235375275) (lf 7010438362724686807048) (lf 15235375275) (lf 15235375275))) (node (node (lf 117110136283269) (lf 1116987273641295883) (lf 117110136283269) (lf 117110136283269)) (node (lf 169328347856916) (lf 837769590141796380) (lf 169328347856916) (lf 169328347856916)) (node (lf 121509793800333) (lf 7896071256936496496698) (lf 121509793800333) (lf 121509793800333)) (node (lf 206716307161192) (lf 7231790286609372577804) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143888236557) (lf 981890277923356683) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629418) (lf 6715425585324827770924) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 5839052823) (lf 9371909865326282195008) (lf 5839052823) (lf 5839052823)) (node (lf 3293463) (lf 828750302432985110) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 855785095410728998) (lf 11074183301)) (node (lf 15503515811) (lf 1026904284635299864) (lf 15503515811) (lf 15503515811)) (node (lf 13624729795) (lf 8486322028001467220020) (lf 13624729795) (lf 13624729795)) (node (lf 663585) (lf 9371972930014716657754) (lf 663585) (lf 663585))) (node (node (lf 2214731785) (lf 1026904284635267083) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 9371846792941266337816) (lf 4228243495) (lf 4228243495)) (node (lf 7047028805) (lf 8486340043499488362550) (lf 7047028805) (lf 7047028805)) (node (lf 17248690353) (lf 828750301493461000) (lf 17248690353) (lf 17248690353))) (node (node (lf 118207768879251) (lf 1026919677798285323) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 981886979388424220) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027448523) (lf 8412634134196832010298) (lf 14027448523) (lf 14027448523)) (node (lf 1720444884563640414) (lf 693631315811188748) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375596055) (lf 1026930675263766600) (lf 6375596055) (lf 6375596055)) (node (lf 12953559227) (lf 7896026213243641315372) (lf 12953559227) (lf 12953559227)) (node (lf 9076798001593970114710) (lf 9150503904843137646664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227943) (lf 7674737329858134196246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760533807327459983364) (lf 3178857) (lf 101166479114282) (lf 79791760533807327459983364)) (node (lf 12416589961) (lf 6715425574329711493144) (lf 12416589961) (lf 12416589961)) (node (lf 125907840344261) (lf 8043645206227906461748) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778806309) (lf 1103490769752735756) (lf 6778806309) (lf 6778806309))) (node (node (lf 7674638256168252833928) (lf 116557292929052) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 9371909843336049639448) (lf 11879702701) (lf 11879702701)) (node (lf 114362699776136) (lf 8412616117599299239990) (lf 114362699776136) (lf 114362699776136)) (node (lf 2023603) (lf 999900281473581064) (lf 2023603) (lf 2023603))) (node (node (lf 2214797333) (lf 954863182198259723) (lf 2214797333) (lf 2214797333)) (node (lf 100617327796375) (lf 963880277192015900) (lf 100617327796375) (lf 100617327796375)) (node (lf 941365585509941392) (lf 9150566947541339553850) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195139) (lf 7453376395475658784780) (lf 3195139) (lf 3195139))) (node (node (lf 105563922038928) (lf 1117004865827602443) (lf 105563922038928) (lf 105563922038928)) (node (lf 69823216705591) (lf 7896071249239915102252) (lf 69823216705591) (lf 69823216705591)) (node (lf 991305) (lf 8486529204579442917448) (lf 991305) (lf 991305)) (node (lf 3391797) (lf 8191102050933888303130) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 747685506053357600) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 1144031961552699403) (lf 55528894275589) (lf 55528894275589)) (node (lf 35738356162593) (lf 9371864818334892130348) (lf 35738356162593) (lf 35738356162593)) (node (lf 999919527894007962) (lf 9150621000632472748108) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 95117487743109) (lf 3539321) (lf 7305793463174249873470) (lf 95117487743109)) (node (lf 1417261) (lf 9150404799263056248856) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768226848774) (lf 7896161325630509187124) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135255434215622) (lf 5903588682303826657288) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 46731190542357) (lf 900814488306286603) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550840499) (lf 819754091852234780) (lf 12550840499) (lf 12550840499)) (node (lf 44535388872717) (lf 8412697182392592056374) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114800375) (lf 8191291192222633558024) (lf 17114800375) (lf 17114800375))) (node (node (lf 32437673631771) (lf 1035930175722176523) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526453) (lf 1035945568885194780) (lf 12953526453) (lf 12953526453)) (node (lf 1531270608053633044) (lf 9150503900445091135552) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211535) (lf 909808495569223700) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 7305793446681575456800) (lf 1409392645)) (node (lf 125905692565637) (lf 1144040757645852683) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197630113) (lf 9371972904725949218860) (lf 141300197630113) (lf 141300197630113)) (node (lf 122610245099727) (lf 9372062998708729348180) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 81605370723245044590002182) (lf 819738704125280280) (lf 909834883848290372) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 8043645190834743672856) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 4899528773) (lf 9150611980239078457396) (lf 4899528773) (lf 4899528773)) (node (lf 15168258218) (lf 5903651732698609958920) (lf 15168258218) (lf 15168258218))) (node (node (lf 954862087049461892) (lf 864790093561856052) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 954863182198259740) (lf 99517816152213) (lf 99517816152213)) (node (lf 990906280989720716) (lf 9371810782835944980538) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136905708437688) (lf 8191020978444014092300) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1279039888305635348) (lf 1035933474257109003) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105016045559979) (lf 7527082324569524437036) (lf 105016045559979) (lf 105016045559979)) (node (lf 122609976631495) (lf 9371927879724791709760) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244315) (lf 720658410730946582) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3277151) (lf 101166210727974) (lf 1105927)) (node (lf 127005875298467) (lf 6641602569237720039448) (lf 127005875298467) (lf 127005875298467)) (node (lf 15235375299) (lf 7379535397975390371892) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 9371981942711529554020) (lf 15504023779) (lf 15504023779))) (node (node (lf 5436088337) (lf 1116976278524854283) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 8486421091800106762264) (lf 11879702695) (lf 11879702695)) (node (lf 5436416009) (lf 7527136373262611120182) (lf 5436416009) (lf 5436416009)) (node (lf 17181573296) (lf 7674566185375712411656) (lf 17181573296) (lf 17181573296))) (node (node (lf 963853893275631750) (lf 1116991671687872523) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11437512780695877238806) (lf 1144016568389681180) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14966972619) (lf 7896161328929044070458) (lf 14966972619) (lf 14966972619)) (node (lf 140754603131102) (lf 7674566187574735667212) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 2214830105) (lf 1117002667811340360) (lf 2214830105) (lf 2214830105)) (node (lf 12953559213) (lf 9371765739143089799212) (lf 12953559213) (lf 12953559213)) (node (lf 5839167513) (lf 8412670170690432434248) (lf 5839167513) (lf 5839167513)) (node (lf 3162411) (lf 999881587628425238) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10268778629) (lf 3162479) (lf 936853188446388286) (lf 10268778629)) (node (lf 101166211170440) (lf 7527082313574408159256) (lf 101166211170440) (lf 101166211170440)) (node (lf 125907571875973) (lf 9371810779537410097204) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134550210374361710628) (lf 134702523744288) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 5570207763) (lf 119852807454727) (lf 5570207763) (lf 5570207763)) (node (lf 12953460909) (lf 8486529178191163850776) (lf 12953460909) (lf 12953460909)) (node (lf 120410416455883) (lf 7822338321638029361206) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108019663920054450) (lf 7674701293364533772296) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 84122774184073) (lf 1026920777309929483) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968320663) (lf 1117002666804314140) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704933443) (lf 9150620990736868098106) (lf 5704933443) (lf 5704933443)) (node (lf 3293443) (lf 828744804740546580) (lf 3293443) (lf 3293443))) (node (node (lf 2886000675) (lf 981901276059746388) (lf 2886000675) (lf 2886000675)) (node (lf 106115691405495) (lf 9150449846254446313516) (lf 106115691405495) (lf 106115691405495)) (node (lf 1794139) (lf 9371981927318366765128) (lf 1794139) (lf 1794139)) (node (lf 3522869) (lf 828759098794573850) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 90117) (lf 3522871) (lf 7305793443383040573466) (lf 90117)) (node (lf 15235063971) (lf 1117009263874179083) (lf 15235063971) (lf 15235063971)) (node (lf 140200686117039) (lf 8043681230626878980140) (lf 140200686117039) (lf 140200686117039)) (node (lf 1558295504352788506) (lf 9150539935839179931724) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 7379382255801213173892) (lf 3482023) (lf 936856486981271620) (lf 7379382255801213173892)) (node (lf 10994466657705893576714) (lf 8486313005409049673752) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8412670172896167502018) (lf 8412616116499787612212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 134155788124324) (lf 134704134553680) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 12013707411) (lf 126450682527755) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 810742494416699420) (lf 11879686289) (lf 11879686289)) (node (lf 13893198019) (lf 9371864823832450269238) (lf 13893198019) (lf 13893198019)) (node (lf 2023543) (lf 7453367386077380771848) (lf 2023543) (lf 2023543))) (node (node (lf 88520954912905) (lf 864793387331960843) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651826838) (lf 1035940071326973980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698586323) (lf 7896107289032050409536) (lf 14698586323) (lf 14698586323)) (node (lf 3178761) (lf 828750302298767380) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3547567) (lf 891813892027105312) (lf 1204359)) (node (lf 15369281699) (lf 1144034161180262490) (lf 15369281699) (lf 15369281699)) (node (lf 106115691421881) (lf 9371900847131911159852) (lf 106115691421881) (lf 106115691421881)) (node (lf 1826911) (lf 8486466160781729382484) (lf 1826911) (lf 1826911))) (node (node (lf 918828891648401540) (lf 3383707) (lf 891817187206545470) (lf 918828891648401540)) (node (lf 3288703013) (lf 7822257240352062128152) (lf 3288703013) (lf 3288703013)) (node (lf 127008023060679) (lf 9371900851529957670964) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108012517094375590) (lf 828743704423596040) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 83418980840614172431630340) (lf 963864884028997643) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282388627) (lf 954862082686615580) (lf 12282388627) (lf 12282388627)) (node (lf 121510062301387) (lf 9371972910223507357750) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114783959) (lf 5903624713299868942348) (lf 17114783959) (lf 17114783959))) (node (node (lf 85232590957989897410068490) (lf 900825483422728203) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526425) (lf 1117012562409111580) (lf 12953526425) (lf 12953526425)) (node (lf 9003002017000365523092) (lf 8486457142587358347328) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178773) (lf 828747003898052630) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 909815092638990368) (lf 9463472261)) (node (lf 56628540203047) (lf 837753097467166744) (lf 56628540203047) (lf 56628540203047)) (node (lf 4765294659) (lf 7084369478396991160372) (lf 4765294659) (lf 4765294659)) (node (lf 139652943790294) (lf 8486529212276024311894) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 1695879) (lf 900803493189844999) (lf 936857581124190278) (lf 1695879)) (node (lf 3288719403) (lf 7527172385566955733016) (lf 3288719403) (lf 3288719403)) (node (lf 44535120453641) (lf 7084387493895012302902) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291535) (lf 7305604282303086018568) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 47832447049751) (lf 918833285130780683) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 1116992771199516700) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7449747535) (lf 8412616119798322495546) (lf 7449747535) (lf 7449747535)) (node (lf 2007261) (lf 7305586270103599759372) (lf 2007261) (lf 2007261))) (node (node (lf 2214846487) (lf 918844284206678088) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 9150395803058917769260) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804653068439) (lf 9371981922920320254016) (lf 135804653068439) (lf 135804653068439)) (node (lf 3490077) (lf 999900282413105174) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122439) (lf 3514795) (lf 7305793449980110340134) (lf 1122439)) (node (lf 11208532105) (lf 7527046284777389129752) (lf 11208532105) (lf 11208532105)) (node (lf 112713432342723) (lf 8486340042399976734772) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007363) (lf 1103489669972656136) (lf 15504007363) (lf 15504007363))) (node (node (lf 14026940557) (lf 98959536390155) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 8486457120597125791768) (lf 1450033) (lf 1450033)) (node (lf 114912455614601) (lf 8486367065097252634678) (lf 114912455614601) (lf 114912455614601)) (node (lf 679987) (lf 8191102041038283653128) (lf 679987) (lf 679987))) (node (node (lf 18143619768341) (lf 864791188308672523) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091751) (lf 981890277923356700) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912858317001) (lf 9371900854828492554298) (lf 114912858317001) (lf 114912858317001)) (node (lf 17249067257) (lf 7305703363693911605260) (lf 17249067257) (lf 17249067257))) (node (node (lf 4362346513) (lf 963882476215304203) (lf 4362346513) (lf 4362346513)) (node (lf 35738356244527) (lf 8043618180232095678508) (lf 35738356244527) (lf 35738356244527)) (node (lf 5839069209) (lf 8486466154184659615816) (lf 5839069209) (lf 5839069209)) (node (lf 3326251) (lf 7305631313796454940698) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286727) (lf 3506491) (lf 891797395997245466) (lf 286727)) (node (lf 12013887651) (lf 1026938371845161046) (lf 12013887651) (lf 12013887651)) (node (lf 140200551833775) (lf 9371846803936382615596) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610245066955) (lf 9150548943038434689100) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 614411) (lf 3252619) (lf 108864000081990) (lf 614411)) (node (lf 102815948431523) (lf 7084369463003828371480) (lf 102815948431523) (lf 102815948431523)) (node (lf 8412670172895966150788) (lf 7822338320538517733428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 134703328591940) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161207443) (lf 810742494416699403) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 918828887084204060) (lf 1466419) (lf 1466419)) (node (lf 1679437) (lf 9150539923744552026166) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 7453376393276635529224) (lf 8121147447) (lf 8121147447))) (node (node (lf 6789122479188201341064) (lf 918836583665713163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614297269) (lf 981901273039798300) (lf 136901614297269) (lf 136901614297269)) (node (lf 14430134467) (lf 9150485886046581620800) (lf 14430134467) (lf 14430134467)) (node (lf 3293449) (lf 8191075026037589147668) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3227975) (lf 101165808025632) (lf 1597603)) (node (lf 12148121765) (lf 1117018059967332359) (lf 12148121765) (lf 12148121765)) (node (lf 141300197744825) (lf 9150548925446248644652) (lf 141300197744825) (lf 141300197744825)) (node (lf 8523604055) (lf 9150566961834990714964) (lf 8523604055) (lf 8523604055))) (node (node (lf 253969) (lf 3539327) (lf 999903577860980798) (lf 253969)) (node (lf 97318390292645) (lf 8486340027006813945880) (lf 97318390292645) (lf 97318390292645)) (node (lf 7896134315035445444742) (lf 9150548929844295155764) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738633) (lf 5903633718300100444168) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 99516071190661) (lf 1026915279751708683) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 1035926877187244060) (lf 1482805) (lf 1482805)) (node (lf 121510062301381) (lf 7379562422871689527354) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577650871) (lf 6493920523659648335884) (lf 16577650871) (lf 16577650871))) (node (node (lf 14631256219) (lf 954868679756480523) (lf 14631256219) (lf 14631256219)) (node (lf 9150449853405433594008) (lf 1117019159478976540) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 5839151127) (lf 8412679173491640680512) (lf 5839151127) (lf 5839151127)) (node (lf 3211543) (lf 693636813369327638) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 855785095276511268) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 954846689523630104) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624713411) (lf 7896026217641687826484) (lf 13624713411) (lf 13624713411)) (node (lf 778321) (lf 9371981935014948159574) (lf 778321) (lf 778321))) (node (node (lf 1140957193) (lf 954846692946640920) (lf 936859780147445834) (lf 1140957193)) (node (lf 3154468903) (lf 8412616101106624823320) (lf 3154468903) (lf 3154468903)) (node (lf 5436416069) (lf 7896044233139708969014) (lf 5436416069) (lf 5436416069)) (node (lf 1648386740299874350) (lf 693629116787933192) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 84023517546408279848181766) (lf 963869282075574283) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499191) (lf 918836583665713180) (lf 1499191) (lf 1499191)) (node (lf 6375989319) (lf 7822338323837052616762) (lf 6375989319) (lf 6375989319)) (node (lf 2089087) (lf 7305604284502109274124) (lf 2089087) (lf 2089087))) (node (node (lf 4228112411) (lf 963880277192015883) (lf 4228112411) (lf 4228112411)) (node (lf 855787295844155546) (lf 7379517379178834346028) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1108007568553951382) (lf 8043699260418551283784) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227941) (lf 855766399552307222) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3408231) (lf 999890383721447462) (lf 1122313)) (node (lf 12416589989) (lf 8412490000317058220056) (lf 12416589989) (lf 12416589989)) (node (lf 125907840311491) (lf 7527136372163099492404) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 1103463281961631756) (lf 1876069) (lf 1876069))) (node (node (lf 11879587985) (lf 109955994845191) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 8412679151501408124952) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 936859236700815496) (lf 7822320307239519846454) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007219) (lf 891813890416492552) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 918834384642424843) (lf 2214797335) (lf 2214797335)) (node (lf 135802102669463) (lf 1144019866924613660) (lf 135802102669463) (lf 135802102669463)) (node (lf 114912724066449) (lf 9150548933142830039098) (lf 114912724066449) (lf 114912724066449)) (node (lf 17249018049) (lf 101164465848332) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805772432) (lf 1035940073541779532) (lf 10805772432) (lf 10805772432)) (node (lf 69823350956087) (lf 7379562415175108132908) (lf 69823350956087) (lf 69823350956087)) (node (lf 696345) (lf 8486484168583169130568) (lf 696345) (lf 696345)) (node (lf 3244337) (lf 6272640667264605274138) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3277119) (lf 828752502127362080) (lf 286739)) (node (lf 55528894275619) (lf 1117010364392734806) (lf 55528894275619) (lf 55528894275619)) (node (lf 1144019871287656622) (lf 8412634126500250615852) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 999920078253867162) (lf 9371927886321861476428) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 42334217805837) (lf 3449251) (lf 122058139566174) (lf 42334217805837)) (node (lf 12550791339) (lf 8043600154838469885976) (lf 12550791339) (lf 12550791339)) (node (lf 98530627489893313900199942) (lf 8486421107193269551156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214755541699262988326) (lf 134704133898320) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1220629) (lf 864785690750451723) (lf 1220629) (lf 1220629)) (node (lf 3691405347) (lf 1026915279751708700) (lf 3691405347) (lf 3691405347)) (node (lf 5167996997) (lf 8486466144289054965814) (lf 5167996997) (lf 5167996997)) (node (lf 7986798679) (lf 891787500392595464) (lf 7986798679) (lf 7986798679))) (node (node (lf 828750302635278472) (lf 963872580610506763) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416639129) (lf 1144030862041055260) (lf 12416639129) (lf 12416639129)) (node (lf 8043744303020015894674) (lf 8043699256020504772672) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3244301) (lf 7305766418486741418004) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 8191210140623480274976) (lf 1409359877)) (node (lf 15369412773) (lf 1144039658134208523) (lf 15369412773) (lf 15369412773)) (node (lf 106115557105825) (lf 9371927868729675431980) (lf 106115557105825) (lf 106115557105825)) (node (lf 69825364451407) (lf 9371972926716181774420) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 385035) (lf 810731499300257799) (lf 891820485338775620) (lf 385035)) (node (lf 97318390243469) (lf 7527136356769936703512) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466157489704943750) (lf 9150566944242804670516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1851594) (lf 7305586267904576503816) (lf 1851594) (lf 1851594))) (node (node (lf 810731505810817156) (lf 1144008871808172043) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1387137825643986964) (lf 864791188308672540) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 990906280989769924) (lf 8412580091001303466042) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140754200477940) (lf 7305577262904345001996) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 15944730714125) (lf 1026926277217255488) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629402) (lf 6862999537914772619308) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232641470487) (lf 8412697187890150195264) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326231) (lf 7010483406417541988374) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 891813892429758502) (lf 13221666949)) (node (lf 12282355879) (lf 1035911484024258584) (lf 12282355879) (lf 12282355879)) (node (lf 14161600707) (lf 9150404814656219037748) (lf 14161600707) (lf 14161600707)) (node (lf 193520355377184) (lf 9150621008329054142554) (lf 193520355377184) (lf 193520355377184))) (node (node (lf 3288473609) (lf 1035911486239457304) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 7822338305145354944536) (lf 7449468967) (lf 7449468967)) (node (lf 4899512329) (lf 9150422830154240180278) (lf 4899512329) (lf 4899512329)) (node (lf 2097360) (lf 7010483398720960593928) (lf 2097360) (lf 2097360))) (node (node (lf 118209782161559) (lf 1035926877187244043) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437260579116744491030) (lf 1026922976333217820) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14027448519) (lf 8486421110491804434490) (lf 14027448519) (lf 14027448519)) (node (lf 1720444884563640382) (lf 828750301761896460) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6375858207) (lf 1026930672914726923) (lf 6375858207) (lf 6375858207)) (node (lf 12685107381) (lf 8043600165833586163756) (lf 12685107381) (lf 12685107381)) (node (lf 712789) (lf 9371864833728054919240) (lf 712789) (lf 712789)) (node (lf 3260711) (lf 8191246163922941165590) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205138888510980100) (lf 3228009) (lf 855780693606121520) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 6862999526919656341528) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713432342661) (lf 8412580087702768582708) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 1103496267310956556) (lf 7047258149) (lf 7047258149))) (node (node (lf 1204243) (lf 116553869918219) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 8412697165899917639704) (lf 12953460911) (lf 12953460911)) (node (lf 1663051) (lf 8486403093894271664182) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 101164197412872) (lf 1859795) (lf 1859795))) (node (node (lf 1677893641) (lf 963870384875814966) (lf 1677893641) (lf 1677893641)) (node (lf 105015642742935) (lf 981894675969933340) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728595) (lf 9371927876426256826426) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 891789699013197836) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 1144026464598868044) (lf 1335331) (lf 1335331)) (node (lf 96111964126363120197550110) (lf 8043645201829859950636) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 598041) (lf 9150611991234194735176) (lf 598041) (lf 598041)) (node (lf 3424565) (lf 6494019610548032061466) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 828759099197227040) (lf 1106053)) (node (lf 10773132750418740527108) (lf 1026940568519524363) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 175926223028272) (lf 7896161321232462676012) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832853205) (lf 9371981929517390020684) (lf 14832853205) (lf 14832853205))) (node (node (lf 112711552868493) (lf 3187075) (lf 7674728344649111994430) (lf 112711552868493)) (node (lf 26941055131685) (lf 9371765728147973521432) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821735768159698950) (lf 8043735278220454035508) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135255434215590) (lf 7305541231908302716936) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 46732801155093) (lf 918828891043889196) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170915) (lf 837768490630152220) (lf 12148170915) (lf 12148170915)) (node (lf 5436448781) (lf 8486484158687564480566) (lf 5436448781) (lf 5436448781)) (node (lf 16712130791) (lf 936823496263729160) (lf 16712130791) (lf 16712130791))) (node (node (lf 50029859676187) (lf 1116994971229945914) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115288703129) (lf 1117010363385823260) (lf 106115288703129) (lf 106115288703129)) (node (lf 121510330671253) (lf 9371864829330008408128) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244303) (lf 999880488116797460) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 882793494874718240) (lf 2483134469)) (node (lf 125906229436549) (lf 1144050653854679160) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595545776) (lf 9150620983040286703660) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140202699612375) (lf 8412697199984778100822) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1187975) (lf 819738698689216523) (lf 8191291225207982391364) (lf 1187975)) (node (lf 846773498580123788) (lf 8412580072309605793816) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 57729259987013) (lf 9371972909123995729972) (lf 57729259987013) (lf 57729259987013)) (node (lf 15168258218) (lf 6125012661583527231496) (lf 15168258218) (lf 15168258218))) (node (node (lf 954862087250813060) (lf 864790088797028363) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916265447573) (lf 963870381587218460) (lf 103916265447573) (lf 103916265447573)) (node (lf 1695823) (lf 7527172404258653405242) (lf 1695823) (lf 1695823)) (node (lf 140754200461496) (lf 666609717644263436) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1279039888305635340) (lf 1116998269764829248) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105016045559963) (lf 7822230229749414133804) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609976631447) (lf 8486529200181396406336) (lf 122609976631447) (lf 122609976631447)) (node (lf 3277083) (lf 828753600967917590) (lf 3277083) (lf 3277083)))) (node (node (node (lf 73735) (lf 3318163) (lf 7305766428382346068006) (lf 73735)) (node (lf 127005875364007) (lf 6715389545532692463640) (lf 127005875364007) (lf 127005875364007)) (node (lf 8338874188302428700867) (lf 7527109350565335220276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876195) (lf 9372063007504822370404) (lf 1876195) (lf 1876195))) (node (node (lf 5436219409) (lf 1143997877296545816) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 9150503878454858579992) (lf 12819243183) (lf 12819243183)) (node (lf 57729796874249) (lf 7822284278442500816950) (lf 57729796874249) (lf 57729796874249)) (node (lf 17181573296) (lf 8191075019440519381000) (lf 17181573296) (lf 17181573296))) (node (node (lf 7896026202252887867526) (lf 1144013270459334708) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512784544503480342) (lf 900825483422728220) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14966972615) (lf 8043735281518988918842) (lf 14966972615) (lf 14966972615)) (node (lf 140754603131070) (lf 6272631652368769122316) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 35736342732817) (lf 1117002666804314123) (lf 35736342732817) (lf 35736342732817)) (node (lf 12685058221) (lf 7084387488397454164012) (lf 12685058221) (lf 12685058221)) (node (lf 712777) (lf 8486457146985404858440) (lf 712777) (lf 712777)) (node (lf 3195179) (lf 6125039693076896153626) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13490004101) (lf 3244399) (lf 999903583229689918) (lf 13490004101)) (node (lf 101166882275464) (lf 7822230218754297856024) (lf 101166882275464) (lf 101166882275464)) (node (lf 125908377247941) (lf 7527172400960118521908) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 1103490771497566246) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1812127763) (lf 119852807454731) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 9150611964845915668504) (lf 11879686289) (lf 11879686289)) (node (lf 13893214411) (lf 7896125297933001785398) (lf 13893214411) (lf 13893214411)) (node (lf 2040053) (lf 8191210127429340741640) (lf 2040053) (lf 2040053))) (node (node (lf 101715094462613) (lf 1116992772206690358) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 1144024264971190300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107619411) (lf 9371981919621785370682) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 828747003763834900) (lf 3318163) (lf 3318163))) (node (node (lf 3422904355) (lf 981901273039798283) (lf 3422904355) (lf 3422904355)) (node (lf 106115691405487) (lf 9371810775139363586092) (lf 106115691405487) (lf 106115691405487)) (node (lf 52232909840411) (lf 9372062992111659581512) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359031) (lf 7305703371390492999706) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 7674728324857902694426) (lf 155653)) (node (lf 11476983971) (lf 1144030862645379156) (lf 11476983971) (lf 11476983971)) (node (lf 105015911309487) (lf 8412616112101741101100) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610379350219) (lf 9371900864724097204300) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 106507) (lf 3359091) (lf 936857586492899398) (lf 106507)) (node (lf 10994520702000933650442) (lf 9150395792063801491480) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7822338331541218279556) (lf 8486403092794760036404) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 16443179112) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 136348502523932) (lf 14161191059) (lf 14161191059)) (node (lf 1581233) (lf 837764092583575580) (lf 1581233) (lf 1581233)) (node (lf 14698537163) (lf 8043735279319965663286) (lf 14698537163) (lf 14698537163)) (node (lf 8523817079) (lf 7674728314962298044424) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715631349909) (lf 900822189115768890) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653868811560468630) (lf 1117004865827602460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916739) (lf 8043681241621995257920) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 7010483405318030360596) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3227973) (lf 909828290536620064) (lf 1597575)) (node (lf 99517413499043) (lf 1144034160575987723) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115691421873) (lf 8043744281021662281772) (lf 106115691421873) (lf 106115691421873)) (node (lf 6376087639) (lf 9150548947436481200212) (lf 6376087639) (lf 6376087639))) (node (node (lf 112161729937549) (lf 3408255) (lf 909831585313407038) (lf 112161729937549)) (node (lf 3288702989) (lf 7896044216647034552344) (lf 3288702989) (lf 3288702989)) (node (lf 118211393151171) (lf 8043744285419708792884) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755045) (lf 7305577260705321746440) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516071190675) (lf 981879282806915083) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824099) (lf 963869282075574300) (lf 12550824099) (lf 12550824099)) (node (lf 114912724082829) (lf 9150620988537844842550) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114783927) (lf 6051198665889813790732) (lf 17114783927) (lf 17114783927))) (node (node (lf 120409073868947) (lf 918839886160166976) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711688377) (lf 1035953265466703900) (lf 16711688377) (lf 16711688377)) (node (lf 1098999269653250196) (lf 9150539929242110165056) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3195157) (lf 7010456384819777716246) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 936836690403262496) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 864774695634042904) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5033730115) (lf 7379517383576880857140) (lf 5033730115) (lf 5033730115)) (node (lf 139652943790286) (lf 9150611998930776129622) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 1695919) (lf 900803497418096664) (lf 999907975907491910) (lf 1695919)) (node (lf 3288719399) (lf 7822320290746845429784) (lf 3288719399) (lf 3288719399)) (node (lf 7047028807) (lf 7379535399074901999670) (lf 7047028807) (lf 7047028807)) (node (lf 69826438291503) (lf 7453178234893030866952) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 84022336846697872777953286) (lf 954862086109429812) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002839869819446395028) (lf 1144014369366392860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5302214727) (lf 8486403096093294919738) (lf 5302214727) (lf 5302214727)) (node (lf 2007229) (lf 6125012663782550487052) (lf 2007229) (lf 2007229))) (node (node (lf 4228128799) (lf 954873081225707592) (lf 4228128799) (lf 4228128799)) (node (lf 102816351084699) (lf 9371756731943835041836) (lf 102816351084699) (lf 102816351084699)) (node (lf 135804116066455) (lf 9372062987713613070400) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522845) (lf 101165136936982) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1237127) (lf 3539297) (lf 8191246172719034187814) (lf 1237127)) (node (lf 12416589991) (lf 7822194189957278826520) (lf 12416589991) (lf 12416589991)) (node (lf 117111478853827) (lf 9150422829054728552500) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007331) (lf 1103490769484300296) (lf 15504007331) (lf 15504007331))) (node (node (lf 10805715081) (lf 100059182235659) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 9150539907251877609496) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912455598217) (lf 9150449851752004452406) (lf 114912455598217) (lf 114912455598217)) (node (lf 1666396739890462770) (lf 747672312316477448) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 13745439023113) (lf 900819990092513334) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091735) (lf 1026926274868150300) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027448525) (lf 8043744288718243676218) (lf 14027448525) (lf 14027448525)) (node (lf 2105599) (lf 882806691430170636) (lf 2105599) (lf 2105599))) (node (node (lf 87045020344130017658339344) (lf 981896874993221643) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356244511) (lf 8412553061706957799468) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120885273) (lf 9150548940839411433544) (lf 8120885273) (lf 8120885273)) (node (lf 3457325) (lf 7453205266386399789082) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 936833391868379162) (lf 155659)) (node (lf 15235113123) (lf 1026938369496236043) (lf 15235113123) (lf 15235113123)) (node (lf 864796144299327662) (lf 7822338316140471222316) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 122610245066907) (lf 9371909871923351961676) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1155085) (lf 3375481) (lf 936859785516154954) (lf 1155085)) (node (lf 11611234467) (lf 7379517368183718068248) (lf 11611234467) (lf 11611234467)) (node (lf 8412670172896167501956) (lf 7896125296833490157620) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808365607) (lf 1103496271203270726) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 12013756563) (lf 819749693805658123) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 954857684640038940) (lf 3691421747) (lf 3691421747)) (node (lf 44535388921925) (lf 9371900852629469298742) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800679) (lf 7674737322161552801800) (lf 8523800679) (lf 8523800679))) (node (node (lf 720660063086346376) (lf 954865384644313146) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526455) (lf 1026937269984591900) (lf 12953526455) (lf 12953526455)) (node (lf 14430134419) (lf 9371846814931498893376) (lf 14430134419) (lf 14430134419)) (node (lf 3326217) (lf 7010510426915794632724) (lf 3326217) (lf 3326217)))) (node (node (node (lf 873787397950718084) (lf 3260743) (lf 101165808074784) (lf 873787397950718084)) (node (lf 11611185285) (lf 1117018060974129252) (lf 11611185285) (lf 11611185285)) (node (lf 106115691323553) (lf 9371909854331165917228) (lf 106115691323553) (lf 106115691323553)) (node (lf 8523604047) (lf 9371927890719907987540) (lf 8523604047) (lf 8523604047))) (node (node (lf 385041) (lf 83571943637016) (lf 104460987465790) (lf 385041)) (node (lf 103915728511147) (lf 9150422813661565763608) (lf 103915728511147) (lf 103915728511147)) (node (lf 8486430125394151096454) (lf 9371909858729212428340) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621353597059760200) (lf 6051207670890045292552) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117108257235077) (lf 1035922479140667403) (lf 117108257235077) (lf 117108257235077)) (node (lf 29140480991253) (lf 1116991671687872540) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724033677) (lf 7527136375461634375738) (lf 114912724033677) (lf 114912724033677)) (node (lf 9372063017957162926262) (lf 828743704692031500) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 119859250946194) (lf 963875882433953856) (lf 119859250946194) (lf 119859250946194)) (node (lf 1531963) (lf 1144040757645852700) (lf 1531963) (lf 1531963)) (node (lf 6376054855) (lf 8486466149786613104704) (lf 6376054855) (lf 6376054855)) (node (lf 3227927) (lf 6051252714582900473878) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 891802893152731172) (lf 11074117765)) (node (lf 11745419427) (lf 963853888912588824) (lf 11745419427) (lf 11745419427)) (node (lf 14161584323) (lf 8043600170231632674868) (lf 14161584323) (lf 14161584323)) (node (lf 778273) (lf 9372062999808240975958) (lf 778273) (lf 778273))) (node (node (lf 2214731789) (lf 963853892201398296) (lf 999913473465630800) (lf 2214731789)) (node (lf 4228243499) (lf 8486403077401597247512) (lf 4228243499) (lf 4228243499)) (node (lf 57729796874309) (lf 8043618185729653817398) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584176538181550126) (lf 6051252706886319079432) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 84023517546408279781031942) (lf 981883680853491723) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 954865381221548060) (lf 30239992635415) (lf 30239992635415)) (node (lf 7449731143) (lf 7896125300132025040954) (lf 7449731143) (lf 7449731143)) (node (lf 69826975227999) (lf 7453178237092054122508) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 6375596059) (lf 981894678989979720) (lf 6375596059) (lf 6375596059)) (node (lf 846779546229620890) (lf 7527091331768779194412) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1108003719927611542) (lf 8412634141893413404744) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162407) (lf 855766399954960406) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852209157) (lf 3457383) (lf 999890384124100646) (lf 40133852209157)) (node (lf 11879620745) (lf 9150359763266782461976) (lf 11879620745) (lf 11879620745)) (node (lf 125908377182403) (lf 7822284277342989189172) (lf 125908377182403) (lf 125908377182403)) (node (lf 7047258211) (lf 134702523580428) (lf 7047258211) (lf 7047258211))) (node (node (lf 14027071633) (lf 109960223064092) (lf 14027071633) (lf 14027071633)) (node (lf 1369129474381430800) (lf 8486466127796380549144) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 110514207752328) (lf 7896107283534492270646) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023651) (lf 909828288926007304) (lf 2023651) (lf 2023651))) (node (node (lf 1677910025) (lf 954863182198259719) (lf 1677910025) (lf 1677910025)) (node (lf 105015642841255) (lf 918844280247222300) (lf 105015642841255) (lf 105015642841255)) (node (lf 14027432081) (lf 9371909862027747311674) (lf 14027432081) (lf 14027432081)) (node (lf 2105537) (lf 855760901994168332) (lf 2105537) (lf 2105537))) (node (node (lf 12886220952) (lf 1035940071326973963) (lf 12886220952) (lf 12886220952)) (node (lf 69823350956079) (lf 7527136367765052981292) (lf 69823350956079) (lf 69823350956079)) (node (lf 8120868937) (lf 9150566955237920948296) (lf 8120868937) (lf 8120868937)) (node (lf 3309873) (lf 7231871359099246788634) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3309887) (lf 828753601639006240) (lf 548883)) (node (lf 29140078338053) (lf 1117010363385823243) (lf 29140078338053) (lf 29140078338053)) (node (lf 1144019321196298414) (lf 8486421102795223040044) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 999920078253801626) (lf 9150611993433217990732) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 122058139615326) (lf 81000833945388945089052676)) (node (lf 12550758563) (lf 8412535036313332006936) (lf 12550758563) (lf 12550758563)) (node (lf 98531217785703672605851654) (lf 9150503893848021368884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 5460866824533992112136) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 46732801122323) (lf 900814488306286599) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691405331) (lf 1116987273641295900) (lf 3691405331) (lf 3691405331)) (node (lf 42336231399437) (lf 9150548930943806783542) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798647) (lf 7674755336560062316552) (lf 7986798647) (lf 7986798647))) (node (node (lf 828750302635262088) (lf 981886979388424203) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622839) (lf 981902372551442460) (lf 16711622839) (lf 16711622839)) (node (lf 1744981) (lf 8412634137495366893632) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 7674737328758622568468) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 855771897110446112) (lf 2483101701)) (node (lf 15369281669) (lf 1117019160485757030) (lf 15369281669) (lf 15369281669)) (node (lf 106115288670369) (lf 8486529189186280128556) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825364451359) (lf 9150621005030519259220) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 385055) (lf 810731504870522904) (lf 891820485741428804) (lf 385055)) (node (lf 103915460010125) (lf 7822284261949826400280) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646665) (lf 9371927873127721943092) (lf 1646665) (lf 1646665)) (node (lf 1851562) (lf 8191029983444245594120) (lf 1851562) (lf 1851562))) (node (node (lf 954846693886673028) (lf 819754091852234763) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 169328347742228) (lf 900819985864507420) (lf 169328347742228) (lf 169328347742228)) (node (lf 990906280989769868) (lf 8486367067296275890234) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1153058410315284664) (lf 7453151215494289850380) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143888187405) (lf 1026926274868150283) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814563866) (lf 7084360466799689891884) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232641372183) (lf 8486484164185122619456) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162395) (lf 7305631311597431685142) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 999900283486847014) (lf 13221798021)) (node (lf 15503581351) (lf 1116976278524887064) (lf 15503581351) (lf 15503581351)) (node (lf 15235342531) (lf 9371765743541136310324) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 9372063002007264231514) (lf 1859683) (lf 1859683))) (node (node (lf 5435957257) (lf 1035911484024225803) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 7896125281440327368728) (lf 7449600047) (lf 7449600047)) (node (lf 57729259970569) (lf 9371783759039157452854) (lf 57729259970569) (lf 57729259970569)) (node (lf 2097328) (lf 7231844327605877866504) (lf 2097328) (lf 2097328))) (node (node (lf 118209782145171) (lf 1116991671687872519) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578662) (lf 1035930175722176540) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14966989007) (lf 9150503897146556252218) (lf 14966989007) (lf 14966989007)) (node (lf 1720444884563509310) (lf 7010483400919983849484) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1318945) (lf 1035937874518523976) (lf 1318945) (lf 1318945)) (node (lf 12685107373) (lf 8412535047308448284716) (lf 12685107373) (lf 12685107373)) (node (lf 5839167561) (lf 7896161336625625464904) (lf 5839167561) (lf 5839167561)) (node (lf 3309863) (lf 891795196571336726) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205143286557491204) (lf 3309929) (lf 891809490222497840) (lf 9740205143286557491204)) (node (lf 101166882275492) (lf 7084360455804573614104) (lf 101166882275492) (lf 101166882275492)) (node (lf 125908377215173) (lf 8486367063997741006900) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139018789) (lf 134699570495500) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1543675923) (lf 117656804573212) (lf 1543675923) (lf 1543675923)) (node (lf 1450159) (lf 9150566928849641881624) (lf 1450159) (lf 1450159)) (node (lf 12175202411205714526218) (lf 9150485880549023481910) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1859763) (lf 7231979435594699227144) (lf 1859763) (lf 1859763))) (node (node (lf 2214797321) (lf 981884780365135883) (lf 2214797321) (lf 2214797321)) (node (lf 135802505322663) (lf 1026930672914726940) (lf 135802505322663) (lf 135802505322663)) (node (lf 5839167571) (lf 9150611983537613340730) (lf 5839167571) (lf 5839167571)) (node (lf 3252619) (lf 891789699415851020) (lf 3252619) (lf 3252619))) (node (node (lf 2617548835) (lf 1144026463994478603) (lf 2617548835) (lf 2617548835)) (node (lf 96114251527134608856825886) (lf 8412580083304722071596) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 991257) (lf 9371972920119112007752) (lf 991257) (lf 991257)) (node (lf 3473717) (lf 828755800259641370) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 792721502327144480) (lf 1204357)) (node (lf 10773348923200854310916) (lf 1035947767908483083) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 175926223028256) (lf 8043735273822407524396) (lf 175926223028256) (lf 175926223028256)) (node (lf 14832853197) (lf 9372062994310682837068) (lf 14832853197) (lf 14832853197))) (node (node (lf 112711552835717) (lf 3219847) (lf 882809987549134910) (lf 112711552835717)) (node (lf 3288703019) (lf 7084387477402337886232) (lf 3288703019) (lf 3288703019)) (node (lf 118210990497987) (lf 8412670159695316156468) (lf 118210990497987) (lf 118210990497987)) (node (lf 127008761233574) (lf 5534689829625983565832) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 29139004465157) (lf 918828887084204043) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170899) (lf 864790088797028380) (lf 12148170899) (lf 12148170899)) (node (lf 5167947789) (lf 9150566945342316298294) (lf 5167947789) (lf 5167947789)) (node (lf 16712130775) (lf 999873891047030792) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738724379) (lf 1116994970222805003) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622745) (lf 1144031961552699420) (lf 12416622745) (lf 12416622745)) (node (lf 1098999269653364932) (lf 7896161332227578953792) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260687) (lf 5903651740395191353366) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 7674737335355692335136) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 1144050653250650123) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545760) (lf 9371981911925203976236) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140202699612367) (lf 8486484176279750525014) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1433745) (lf 837753097467133963) (lf 936856481612562500) (lf 1433745)) (node (lf 846771849111306380) (lf 8486367048604578218008) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 40136939708425) (lf 9150620987438333214772) (lf 40136939708425) (lf 40136939708425)) (node (lf 827469) (lf 6272586614173472079880) (lf 827469) (lf 827469))) (node (node (lf 1237015) (lf 900818886352863239) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 981884780365135900) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436465227) (lf 7822320309438543102010) (lf 5436465227) (lf 5436465227)) (node (lf 2105589) (lf 666609718046916620) (lf 2105589) (lf 2105589))) (node (node (lf 1279038238836817932) (lf 1116998268757737483) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916399648923) (lf 7896017206044386557996) (lf 103916399648923) (lf 103916399648923)) (node (lf 118211661586583) (lf 9150611986836148224064) (lf 118211661586583) (lf 118211661586583)) (node (lf 3375389) (lf 7010510428015306260502) (lf 3375389) (lf 3375389)))) (node (node (node (lf 188423) (lf 3408225) (lf 8191210143922015158310) (lf 188423)) (node (lf 8486322024707295297670) (lf 6862963498122637312024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 7822257255745224917044) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 9372063008604333998182) (lf 15369789635) (lf 15369789635))) (node (node (lf 9731940489) (lf 1143997876691730443) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 9371864807339775852568) (lf 11745452199) (lf 11745452199)) (node (lf 7047028745) (lf 7896071254737473241142) (lf 7047028745) (lf 7047028745)) (node (lf 974931) (lf 720650714149552136) (lf 974931) (lf 974931))) (node (node (lf 963870386017198214) (lf 1144013269854748683) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015777091763) (lf 918839882200645660) (lf 105015777091763) (lf 105015777091763)) (node (lf 1712209) (lf 8412670162993851039802) (lf 1712209) (lf 1712209)) (node (lf 1153061708849987774) (lf 828752500785184780) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 2214830097) (lf 1144024265575612488) (lf 2214830097) (lf 2214830097)) (node (lf 864795044787683500) (lf 7379535393577343860780) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 991319) (lf 9150539933640156676168) (lf 991319) (lf 991319)) (node (lf 3244331) (lf 6272613645666841002010) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10268844169) (lf 3285391) (lf 104465953521726) (lf 10268844169)) (node (lf 101166882259080) (lf 7896017195049270280216) (lf 101166882259080) (lf 101166882259080)) (node (lf 117111747289221) (lf 7822320306140008218676) (lf 117111747289221) (lf 117111747289221)) (node (lf 134155788370116) (lf 134701315375142) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 5570224147) (lf 125351036682247) (lf 5570224147) (lf 5570224147)) (node (lf 1450157) (lf 9371972893730832941080) (lf 1450157) (lf 1450157)) (node (lf 120410282221763) (lf 8412634131997808754742) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007269) (lf 855758702970912776) (lf 2007269) (lf 2007269))) (node (node (lf 88520954929289) (lf 1116992771199516683) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651925158) (lf 954875276826345500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839151171) (lf 9372062984415078187066) (lf 5839151171) (lf 5839151171)) (node (lf 3449251) (lf 7305604288900155785236) (lf 3449251) (lf 3449251))) (node (node (lf 11208532131) (lf 1026937269984591883) (lf 11208532131) (lf 11208532131)) (node (lf 140200686117051) (lf 7527172396562072010796) (lf 140200686117051) (lf 140200686117051)) (node (lf 1558297154224275530) (lf 7896161338824648720460) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3408183) (lf 7453277323980437848090) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 882790196339834906) (lf 286725)) (node (lf 12013854883) (lf 1144030862041055243) (lf 12013854883) (lf 12013854883)) (node (lf 140200551866551) (lf 8486403088396713525292) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610379350171) (lf 8412679180088710447180) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 221195) (lf 3391859) (lf 999907981276201030) (lf 221195)) (node (lf 102816082665643) (lf 9371756720948718764056) (lf 102816082665643) (lf 102816082665643)) (node (lf 8412634141899923931268) (lf 9150485879449511854132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616135) (lf 1103490773510832196) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10403111059) (lf 136347495137291) (lf 10403111059) (lf 10403111059)) (node (lf 1450129) (lf 864785690750451740) (lf 1450129) (lf 1450129)) (node (lf 14698504387) (lf 8412670160794827784246) (lf 14698504387) (lf 14698504387)) (node (lf 8121147495) (lf 8191237149027105013768) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715094446217) (lf 900822184887795723) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639157) (lf 1144026463994478620) (lf 12416639157) (lf 12416639157)) (node (lf 14295916691) (lf 8412616123096857378880) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 7305631310497920057364) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3162439) (lf 936849888300892192) (lf 1335443)) (node (lf 125905692565667) (lf 1035953267681312868) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691389105) (lf 8412679162496524402732) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376087631) (lf 9371909876321398472788) (lf 6376087631) (lf 6376087631))) (node (node (lf 139275) (lf 3441023) (lf 8191291221909447508030) (lf 139275)) (node (lf 3020201997) (lf 8043618169236979400728) (lf 3020201997) (lf 3020201997)) (node (lf 127008023044291) (lf 8412679166894570913844) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498697) (lf 7674512142180183867400) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117108257235091) (lf 1026915279751708679) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824083) (lf 981883680853491740) (lf 12550824083) (lf 12550824083)) (node (lf 121509793849541) (lf 9371981917422762115126) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577781975) (lf 6124985642184786214924) (lf 16577781975) (lf 16577781975))) (node (node (lf 12483518610) (lf 918839882200645643) (lf 12483518610) (lf 12483518610)) (node (lf 136902151184537) (lf 1117018059967332380) (lf 136902151184537) (lf 136902151184537)) (node (lf 1761367) (lf 9371900858127027437632) (lf 1761367) (lf 1761367)) (node (lf 3227925) (lf 7305604289999667413014) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074084997) (lf 3490133) (lf 999887085186564128) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 900803493189877784) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5033746499) (lf 7527091336166825705524) (lf 5033746499) (lf 5033746499)) (node (lf 139652943757518) (lf 9371972927815693402198) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 113261375783046) (lf 900803493189845003) (lf 999907976310145094) (lf 113261375783046)) (node (lf 4228259887) (lf 7896107267041817853976) (lf 4228259887) (lf 4228259887)) (node (lf 4899528713) (lf 7527109351664846848054) (lf 4899528713) (lf 4899528713)) (node (lf 1648386740300070958) (lf 7674539163777948139528) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 84023517438318590189256710) (lf 954862082686615563) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857884217955877012) (lf 864793387331960860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6375989323) (lf 9150485882748046737466) (lf 6375989323) (lf 6375989323)) (node (lf 1810621) (lf 6272586616372495335436) (lf 1810621) (lf 1810621))) (node (node (lf 6375612447) (lf 963880277192015879) (lf 6375612447) (lf 6375612447)) (node (lf 855787295844221098) (lf 6863008545114027376684) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1108007568553951430) (lf 7822338331533634011208) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3277089) (lf 7305766419586253045782) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3391845) (lf 891803992664358950) (lf 1368199)) (node (lf 11879637129) (lf 7895981166252251250712) (lf 11879637129) (lf 11879637129)) (node (lf 125907571876035) (lf 9371783757939645825076) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859779) (lf 1103496267042521096) (lf 1859779) (lf 1859779))) (node (node (lf 11879456905) (lf 102258473926667) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 9371900836136794882072) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114362699792580) (lf 9371810780636921724982) (lf 114362699792580) (lf 114362699792580)) (node (lf 2023669) (lf 855785093397463048) (lf 2023669) (lf 2023669))) (node (node (lf 1677910037) (lf 900819985864507403) (lf 1677910037) (lf 1677910037)) (node (lf 101717107859607) (lf 1035933474257109020) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027448521) (lf 8412679170193105797178) (lf 14027448521) (lf 14027448521)) (node (lf 17249067201) (lf 909828289194442764) (lf 17249067201) (lf 17249067201))) (node (node (lf 106113677861009) (lf 1026932874287022156) (lf 106113677861009) (lf 106113677861009)) (node (lf 69823350956091) (lf 9150422824656682041388) (lf 69823350956091) (lf 69823350956091)) (node (lf 696393) (lf 9371909869724328706120) (lf 696393) (lf 696393)) (node (lf 3178801) (lf 7674566195271317061658) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3162431) (lf 936833392271032346) (lf 286731)) (node (lf 8338730055520019054755) (lf 1035945571099918422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1144019871287689398) (lf 7896125292435443646508) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 122610245001371) (lf 8412697194487219961932) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 15944059559941) (lf 3408249) (lf 114361558171728) (lf 15944059559941)) (node (lf 12550774955) (lf 7527091320773662916632) (lf 12550774955) (lf 12550774955)) (node (lf 1630279) (lf 8043699249423435006004) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 134703462809670) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161240211) (lf 837764092583575563) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 963864884028997660) (lf 3959857203) (lf 3959857203)) (node (lf 5436448843) (lf 8043744286519220420662) (lf 5436448843) (lf 5436448843)) (node (lf 8523800663) (lf 8191246156226359771144) (lf 8523800663) (lf 8523800663))) (node (node (lf 828750302635278484) (lf 954865381221548043) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115288719513) (lf 1035944469373550620) (lf 106115288719513) (lf 106115288719513)) (node (lf 14698569923) (lf 7822338327135587500096) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 7453250299084138692628) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3293511) (lf 7305766425083811184672) (lf 1089541)) (node (lf 15369347237) (lf 1117018059967332363) (lf 15369347237) (lf 15369347237)) (node (lf 141300197744817) (lf 8412697176895033917484) (lf 141300197744817) (lf 141300197744817)) (node (lf 8523603999) (lf 8486529211176512684116) (lf 8523603999) (lf 8523603999))) (node (node (lf 647185) (lf 83564762955787) (lf 7453376426261984362564) (lf 647185)) (node (lf 97318390292621) (lf 9371783742546483036184) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486466154191170060422) (lf 8412697181293080428596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621361843598311496) (lf 828744803935240200) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 117110136316053) (lf 1116987274648551468) (lf 117110136316053) (lf 117110136316053)) (node (lf 169328347856932) (lf 1144013269854748700) (lf 169328347856932) (lf 169328347856932)) (node (lf 121510062301325) (lf 7822284280641524072506) (lf 121510062301325) (lf 121510062301325)) (node (lf 2039929) (lf 7010429357724455305228) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236565) (lf 963875879145439243) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 1144050653250650140) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376054807) (lf 9150548936441364922432) (lf 6376054807) (lf 6376054807)) (node (lf 3277079) (lf 6493974572352735019030) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 936838889426518052) (lf 13221601413)) (node (lf 12282290339) (lf 981868287690506264) (lf 12282290339) (lf 12282290339)) (node (lf 15235326147) (lf 8412535051706494795828) (lf 15235326147) (lf 15235326147)) (node (lf 6376005665) (lf 9150612001129799385178) (lf 6376005665) (lf 6376005665))) (node (node (lf 3288473613) (lf 1026904286984699928) (lf 122053173510238) (lf 3288473613)) (node (lf 7449468971) (lf 9150485864056349065240) (lf 7449468971) (lf 7449468971)) (node (lf 44535120437257) (lf 8412553067204515938358) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538181550126) (lf 6493974564656153624584) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 100615582834835) (lf 1026919680147488820) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307581975) (lf 963872580610506780) (lf 34638307581975) (lf 34638307581975)) (node (lf 7449862223) (lf 8043699252721969889338) (lf 7449862223) (lf 7449862223)) (node (lf 69826438225983) (lf 7674539165976971395084) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112407) (lf 1026930672914726919) (lf 4228112407) (lf 4228112407)) (node (lf 855786745484361882) (lf 7822239236948668891180) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1108007568553853078) (lf 8486421118188385828936) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211559) (lf 7305793441184017317910) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9739988966106397196292) (lf 3539303) (lf 999900283755282474) (lf 9739988966106397196292)) (node (lf 12416491657) (lf 9371720692151699734552) (lf 12416491657) (lf 12416491657)) (node (lf 117111747322053) (lf 7896071253637961613364) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778806341) (lf 1103489670241091596) (lf 6778806341) (lf 6778806341))) (node (node (lf 14027202705) (lf 112155286536203) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 9150548914451132366872) (lf 11879702701) (lf 11879702701)) (node (lf 114362699792520) (lf 8043681236124437119030) (lf 114362699792520) (lf 114362699792520)) (node (lf 2023635) (lf 936849886690279432) (lf 2023635) (lf 2023635))) (node (node (lf 18143619751945) (lf 954863185621057590) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841239) (lf 954873077803057180) (lf 105015642841239) (lf 105015642841239)) (node (lf 14027399313) (lf 8412697184591615311930) (lf 14027399313) (lf 14027399313)) (node (lf 3187075) (lf 7305793435686459179020) (lf 3187075) (lf 3187075))) (node (node (lf 12886220944) (lf 1117004866834595916) (lf 12886220944) (lf 12886220944)) (node (lf 69823350956063) (lf 7822284272944942678060) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120868889) (lf 9371927884122838220872) (lf 8120868889) (lf 8120868889)) (node (lf 3375413) (lf 7674593216869081333786) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 7010510433512864399392) (lf 548899)) (node (lf 55528894341157) (lf 1144031962157006934) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 9150503889449974857772) (lf 1581121) (lf 1581121)) (node (lf 990912328639266970) (lf 9371972922318135263308) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 81000834017446539126980612) (lf 3506553) (lf 12348932200) (lf 81000834017446539126980612)) (node (lf 837765199746654370) (lf 8486322012608304431128) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 98531217821732469624815622) (lf 9371864822732938641460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805189808295) (lf 5682227753418909384712) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 29139004497941) (lf 900814492534374444) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 1144008871808172060) (lf 12282405043) (lf 12282405043)) (node (lf 5167996941) (lf 9371909859828724056118) (lf 5167996941) (lf 5167996941)) (node (lf 7986667575) (lf 909801898499457032) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 1026922976333217803) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 1026938369496236060) (lf 136901614297241) (lf 136901614297241)) (node (lf 5704818709) (lf 8486421113790339317824) (lf 5704818709) (lf 5704818709)) (node (lf 3162383) (lf 891794097059708948) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 855771897513099296) (lf 4630585349)) (node (lf 125906229502117) (lf 1117019159478976523) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695649) (lf 9150611975841031946284) (lf 141300197695649) (lf 141300197695649)) (node (lf 105785658223678075989245982) (lf 9371981933915436531796) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 647199) (lf 810731499300257803) (lf 7674755369545411149892) (lf 647199)) (node (lf 846773498580123812) (lf 7896071238244798824472) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535120453701) (lf 8486529193584326639668) (lf 44535120453701) (lf 44535120453701)) (node (lf 1654954) (lf 675614717875765256) (lf 1654954) (lf 1654954))) (node (node (lf 954862087250813074) (lf 837768490630152203) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103915996995733) (lf 918834384642424860) (lf 103915996995733) (lf 103915996995733)) (node (lf 990904631520952460) (lf 9150449853951027707962) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1153058410315284664) (lf 7674512144379207122956) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10477894764999764770828) (lf 1035933476472012864) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1414162721943142426) (lf 7379508371979579588652) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 103367511432038389123694614) (lf 9150566950839874437184) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195163) (lf 8191075027137100775446) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7231862348606289805445) (lf 3539291) (lf 101166210678822) (lf 7231862348606289805445)) (node (lf 15503646887) (lf 1143997876691763224) (lf 15503646887) (lf 15503646887)) (node (lf 14161633475) (lf 7084387492795500675124) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 9150621013826612281444) (lf 6913040483) (lf 6913040483))) (node (node (lf 3288604689) (lf 1116976279532273688) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 8412634115505134338072) (lf 11879702699) (lf 11879702699)) (node (lf 7047094345) (lf 7379562420672666271798) (lf 7047094345) (lf 7047094345)) (node (lf 1704112) (lf 7305631303900850290696) (lf 1704112) (lf 1704112))) (node (node (lf 819738705199775878) (lf 1116991672695062580) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11437512784544503578646) (lf 1116994970222805020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 13893198023) (lf 9371864826031473524794) (lf 13893198023) (lf 13893198023)) (node (lf 141304358756543) (lf 7305631306099873546252) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 35736342732825) (lf 1035937872303685643) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559221) (lf 9150404810258172526636) (lf 12953559221) (lf 12953559221)) (node (lf 8120885333) (lf 8043735289215570313288) (lf 8120885333) (lf 8120885333)) (node (lf 3326247) (lf 936831192845123606) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205143287027277830) (lf 3342697) (lf 891817192172601406) (lf 9740205143287027277830)) (node (lf 96768164659336) (lf 7379508360984463310872) (lf 96768164659336) (lf 96768164659336)) (node (lf 117111478853765) (lf 9150449850652492824628) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 1103490770423824406) (lf 6778560549) (lf 6778560549))) (node (node (lf 1812111379) (lf 117653515763723) (lf 1812111379) (lf 1812111379)) (node (lf 12953460911) (lf 9371927857734559154200) (lf 12953460911) (lf 12953460911)) (node (lf 12175256455500754599946) (lf 9371846809433940754486) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1728691) (lf 7305766411889671651336) (lf 1728691) (lf 1728691))) (node (node (lf 88520954929301) (lf 1026920779659116598) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802505322647) (lf 1035937872303685660) (lf 135802505322647) (lf 135802505322647)) (node (lf 6107603027) (lf 9371972912422530613306) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 5903633724897170210836) (lf 3260675) (lf 3260675))) (node (node (lf 2885984291) (lf 963886877550231636) (lf 2885984291) (lf 2885984291)) (node (lf 96114251522628260181950494) (lf 8486367059599694495788) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 8120770585) (lf 9150620998433449492552) (lf 8120770585) (lf 8120770585)) (node (lf 3506485) (lf 7453250302382673575962) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 855785095008075808) (lf 1335429)) (node (lf 11611185315) (lf 1117012563415990362) (lf 11611185315) (lf 11611185315)) (node (lf 1441187619047604256) (lf 8412670155297269645356) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832804045) (lf 8043744303011894837332) (lf 14832804045) (lf 14832804045))) (node (node (lf 94567664820356) (lf 3416479) (lf 7674737351848366751806) (lf 94567664820356)) (node (lf 3020251173) (lf 7379535382582227583000) (lf 3020251173) (lf 3020251173)) (node (lf 127007083520195) (lf 8486457135990288580660) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108012517094375590) (lf 5682263782215928414216) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 46732801187861) (lf 954857684640038919) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 900818886352863260) (lf 12550856883) (lf 12550856883)) (node (lf 12248998395249496195084) (lf 9371927874227233570870) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712130743) (lf 5534689831825006821388) (lf 16712130743) (lf 16712130743))) (node (node (lf 85231410240267290920763402) (lf 1144016568389681163) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 1026940568519524380) (lf 16711622837) (lf 16711622837)) (node (lf 1098999269653364884) (lf 8043735284817523802176) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3293455) (lf 6125012669280108625942) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3293521) (lf 8191246169420499304480) (lf 4630683653)) (node (lf 1368103) (lf 774702701744455704) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595480224) (lf 9372062976718496792620) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140202699579599) (lf 9150566962934502342742) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1695889) (lf 864774700399067160) (lf 999906876395864132) (lf 1695889)) (node (lf 846773498580074636) (lf 9150449835259330035736) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436416071) (lf 9371981916323250487348) (lf 5436416071) (lf 5436416071)) (node (lf 827437) (lf 828747002958528520) (lf 827437) (lf 827437))) (node (node (lf 30238650343447) (lf 900818890580885556) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996881045) (lf 1026920777309929500) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436465223) (lf 7896107285733515526202) (lf 5436465223) (lf 5436465223)) (node (lf 2105565) (lf 5903633720499123699724) (lf 2105565) (lf 2105565))) (node (node (lf 1279039888305586188) (lf 1144019867529101376) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 103916399583387) (lf 8412526040109193527340) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804653068487) (lf 9371972915721065496640) (lf 135804653068487) (lf 135804653068487)) (node (lf 3391773) (lf 7305658333195195957270) (lf 3391773) (lf 3391773)))) (node (node (node (lf 319495) (lf 3440993) (lf 855775195645329446) (lf 319495)) (node (lf 11879637157) (lf 7084324427007554584600) (lf 11879637157) (lf 11879637157)) (node (lf 55531042054213) (lf 7896044232040197341236) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 1103458883646619656) (lf 15369789603) (lf 15369789603))) (node (node (lf 10805715085) (lf 94560953008139) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 7896161310237346398232) (lf 12819226795) (lf 12819226795)) (node (lf 114912455614661) (lf 8043645207327418089526) (lf 114912455614661) (lf 114912455614661)) (node (lf 974899) (lf 828753600028393480) (lf 974899) (lf 974899))) (node (node (lf 963870385950048390) (lf 837769590141796359) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107957927) (lf 954868679756480540) (lf 101717107957927) (lf 101717107957927)) (node (lf 5436448841) (lf 8486457139288823463994) (lf 5436448841) (lf 5436448841)) (node (lf 140754602934462) (lf 7305658327697637818380) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 4362346525) (lf 1144024264971190283) (lf 4362346525) (lf 4362346525)) (node (lf 1564735) (lf 7527109346167288709164) (lf 1564735) (lf 1564735)) (node (lf 712729) (lf 9371900862525073948744) (lf 712729) (lf 712729)) (node (lf 3260715) (lf 828750302701420570) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13490069641) (lf 3309935) (lf 891820490707484740) (lf 13490069641)) (node (lf 1400875) (lf 8043591147639215128600) (lf 1400875) (lf 1400875)) (node (lf 125907840311429) (lf 7896107282434980642868) (lf 125907840311429) (lf 125907840311429)) (node (lf 134155788370084) (lf 134703329247300) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 10134659219) (lf 125353386082332) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 9371981900930087698456) (lf 106114751766673) (lf 106114751766673)) (node (lf 13758980291) (lf 8486421108292781178934) (lf 13758980291) (lf 13758980291)) (node (lf 2007253) (lf 855758703373565960) (lf 2007253) (lf 2007253))) (node (node (lf 101715631349911) (lf 1144014369970962486) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653869361651925142) (lf 963882476215304220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107586627) (lf 7527172407557188288576) (lf 6107586627) (lf 6107586627)) (node (lf 3547567) (lf 7674539170375017906196) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 1035944469373550603) (lf 11476967587) (lf 11476967587)) (node (lf 106115691372719) (lf 7822320301741961707564) (lf 106115691372719) (lf 106115691372719)) (node (lf 1558297154224275482) (lf 8043735291414593568844) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424567) (lf 855785094605422618) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p39150 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x124877424780be091a3cec5550db102e63ce80b8a4b703bc92cc553018d495e07792558aaa031a929cb3107d62d1a928c307247920ee41387828f2f02e441d8796a49f0bd406348298f6e20a2926c17f03d1492e1c9837ca493111c27b51bda37a02e2923c2cb233549164148833913a20ca921c2d7018d490602d80b90f2e226c3c18073000e467291fc303018d46fe3a78636905702e48df81468f3702e43cb879b1136222c3c1882b00e20024249523d80ce0b64063523b8aba1b6a91cc34f0fa948de01880968f3f02e43cf885b10fe1b3291ac0d30a8a48a2919c0e10db548c62b680c68f431e8405c522f8e9e0fda916c0b90f2e226c3c18072a457016c0b48146a45313248eac05b23a9489e3cb80b8a33b46741234887913e221c372522180b64882912d1f30fd5488e068807780b601da910c03500dd487e0b480d1058a1f5290ec05b006e135403851a588320bb23eac05b238a216c3ea82450026001c8d251c580b61e2c3d891c4a37b46f4124481390fa204a90dc7ad0f711f8642d87e0904b222c4124831902e20c290cd1f30f25485e2bd86250bfd485616d841085030224140521387ce106a908c8a5100f227c40347df90fa1f7a907c891103948363828730a2cf2294427c89f109d20168b388049123224c448520b8f3e02e2421c89f108548260b18330a40f0c3c1985205876645be20d916f1009480e8c2832ea4031c3c3158754a3ff0c3c19751fd860a10ea8fdc31107e20eca8fcc0df232d228645188a1231147de18783b3100a228c44687308f9b03743e651ef861e47ba3ccc28301721e643ed47d991361f628fac88b0fa147ce4458786a3c7017c8f151f180ba02e48df814c8edf02e43cb876f0fce0bb28f7c32f22b60eca8f6c8a310091dd63e8877523d721ec36451e9865e47968c287308f2347943c851e78fb647963f482e8830701140c151e3806601ba8f0d1870e61477e44e8790a3bb0b248e451cd8112017c0fc91cd05061f3c8edc89d0fb546f68de87d0a3b3017c8e651b981c6027a3e6c043013d1dee3e687d50ede1dec3c1882f2371475e3cd80b8a3ab02e43cb879b0ede1dd43c1882b237346e403951d3911620aa8e8c7d510b620ba8e7c7ed05d147360fc8246a397111c2da849aa39302e43cb876f238f1f9c17451c580de00140a247e9913a1fa28e1c551018d47068df80b8a37746ec05c47ad91161eb28dfc7ad237b222c3cd51bb8f3a44640a247ed8ef61fb28dcc00909291ea644d87a8a36f017401a80d102d2466603780b923321e0a8dac41705d946ce43e87baa363137c24351a1a3421f328d7c1c9028946b61708380a357226c3e647b7913a1eda413c89b104d46a605c87b70f3322743cc51a781fe055a3d7c7af10fa1f4a8d2c14500de468e3d491a191361e0a3d2c89d0f49467e3bd87d4a33b1f5405c877b0f3d466e0fc8244a333226c3cb51978096027a8cac0bd0829439638290e4a3271d943ad48038dfe11bc30f859c8eff1dfc401515ba2b620128c8c6ff0e6d081e10382090df14596182884d8eda1b6a3c0d1650f022014426918f87661b8c2ff518d82a60e028c5c19d037146263828754a28f451c40251878662461644787f1913e1fc28bfc70122fd1df6448877d103a106a8c1c2e3083520ee3b7883b0ac1460607681eea2ff0c5c1a1517d88220314323517b8ed21c7c8a2517982260cc239ac6fb0ed21cd28bbc72b22eb1bec3b48732a2e71b8c1985171a22200b28b7c781103145b62bb85fea2d71c443aa516983c210728b3c78122cb206420e5163883a0d5c8b0c8190ff7228c3fd515f83be10723f9c7f3083a1df440e515d9142456e45187eea2b30c341985157810213ba8aac6ff063204bc1a151538c3a1d228a8c14106ad222644486e4a29f15b436c4845912621128a6c84d11461ef28a5c85510c6202a8a4c8a31099451e451888ca28b1bec39951438efa1ffc1ab51418f8244fe44987f285ef0c2417b80c6a27b0b7c14b513b8c3a1404299467d8dfa19f289cc71107d60d5289bc01d0052121289ac20103fe0f32899c5c10b720442898c339020604ca87bc45121ed44be380839907ae0d02896c0ff026544ae88f8f1b098a3c32894c2e9224f1f3444d87e6a24b0f541e65115817e4452407c89b101d448e3b3912187b21d2288fc4d7097e3c4288ac641222a173288ec069095a1c9c255418380c603940c18082a23720b488cc87d0f5d445e1e983190681445632087230c89444e061802ca223080410186f88b931c9c2e480690aae12b2887c0690aae12aa886c7190e3a190a885c0690e661c6c38e84b2a21303940be81e8a20f1bb437985caa20b1554320473b8ed61cea39cc71b0e71440e3148652a20303fc09a50ff817607ba87ecbf907aa34da87dc6fb0e7543e637d87190e6d08960928225005943de2ab85088b9f173c37785c8a1eb1c041198682a1db112c87650f38aa601a426f8449095943c6031855309c612b2877c06301d2139404150ed8a4243ae2a885088477154c27184aa845308ec114802ca1d3081414b4867913e219a873c6f70dde0e4c12b8380a1cb1cc43a9888d21c7228c45050e1821e06a286fc5850b0e00b286ec6df065d436e18883e10761436610282dd04b9435e312857b0bf943562ee85f11b05434e2ee85f119d943466d785db1b15) (ReplayFast.packedGroup 6 0x47b43de5333a646021c04580890d8227b432d86b30eb24ccc3ad5337a6464cdc51486fd0e92196c35a83b90eb54cde35f892d07aa0a3c3a486e90d694cd614786b4a667188c1ef8501076a2874405933190aa1802997c65b0cfd4cb6043808907be0ed41fe8998a6570a3c1e353299332254c993c30f076d10ee17c843aa64b021c0429320a6471c8c50887190bba28da990c1df03754c7e2bb8602a63b0b7c1e18414a6371c8c3b0531980be20bc8e9919f23ae003c123531781161524431531581be031a989c7470a654c4630e8616a61f013c050530d888e1324985c495107601ca984c0ed24a9446e02e85b50a8e446c0a65307858e10641f95305806e034c26a8072a60719843595301858e1064905881507e54bfe41d8070a5fb010c05052fb804606a297cc63925ef162430852f5820e069a979c60d21c14bc634386c8a5df1cec0f752ed839e0d3c0a252eb8202069a950c4490b824a82974c1a70356043c30851cfa39e1ec2973c34b0fe94b9601a8072a4db19a4936524783f20b2c1d782850fba47d41a79246a5c71c943ac52e1885a07a296fc16103d14b7622a84530df14b6e4188492a343476c1424439a342091a219c43908661d2296cc55309594b5e2c0859ca5ab21dc42885fca5a715dc2fe52d1862e0d02967c55b0965465e0709196a59b05ec09952cba2c2106a964c42708194b1e32d867ca58b1dd48ec527b859607e4044805f23ae482c8fa87e124f54b0e03280c6a5831b443a452bf819600c403752bd818a15c295dc61f0e914ae6209831f07994ade16d9256a56b04d409d810306814ace2c08802a563110c24952af81fe057a956c37706de1be2955c2c50d121b22954c55b0b8212c2953c65b0d714a963d38792a5471ebc12452a18ab612aa915d1f30f4e1eb49158070a53f0c3c1d8529d8c3e167a94dc55309554a6619787f11036106a3bbc14722321dda94bc5530ae14a5626c8076a5271e0c3f4529181c614bc050442b88561d22947c02b090d4a3626e8076a5171d0436d5289858a1a24894d129048d1e8e0a387a90f454a1e2da814ca50b009c11e45978b2e04820f2c0d703c94a0e1d18412a5030c641938132a437051c90d81a0a4ff1ae432d8669047949f622484b2a4f70914142834b24f30eb420652778b4e1a142595275a22208f2939d1f300e5472e37287ee8f8f1e5420747b58aa612ca3cac7230eb11e3e2b486da856b0ad404f41e58586472a0cfc0fb03821e4c3c787950f5a1ed43e38145033e07941a59271875a105c206525ba3e601ba924c0e30a5a028a91bc449091148d68e7878aa45704842ea8146a44f03b40f551cd8586473290fc821083947de227844d0df143e63b190f8a3cf1fec3f751d185860a6c8e6c1f72397479c14151bf8ed243ea8dec0ed0ae146de8db8158a35f05a48d751b78e560df21c1d1f504890dee1bd86f1070546968e88494a33b017c8ce511f80be46f2885c70b23ed434604592348ef701843bd48a3838646da2e4c5c90b950896095822487ef017c1fb489f858e469244ec08b2491226e2a791be8a8f151c8e548938df6442a445d0d521a12226034925a910b070c91548838386487a440c085246d21fe16591cc90fb136488f407380b601ca037c05b00dd01d602d807480e3016c038419f810e067a122c05f0489025e04280968507022414141a1810e06820d1c0870345125e0308496892b018424a44f5811613d2249c0610925126e030849a8933018424c424b80be092a124c05f0491053602e814c828f01740a3414980ba05220a5c05d0295051602e8144812b021404a428581120a1227bc08b09ed1cce37d873290f305fc9304877912622223ffc8930ffd1efe44f87be8ee7222c3b94873911621ca3e5c88b0f951e9e44587a690c7226c9134823913621e2410c82310412036411880c8ff3208c3fc47c590461f12430c86310c121564318854908f218c42347c390c61f0a436c88310d920e644188388dcb228c3724869914621a240bc817110121d640b88769083205c420485b90b621fa42cc85b10e91f2643e88588f8f21f43e34771913a1dc23bcc89d0f911b9644286e480331de400c47778eee00623b9c77300311dc63b88018a48f017c92351af81f601748d7526f8e3645128c8c71d232145561e991548e731bec39c513180a244c239dc6fb0e7508ee034823a8cff1bf433f43458e020d121a3c701068d0976033825c8b3f1bfc2cf44ad80d212b20aec06502b9057e032815e8107018c041415b80ca056a0acc06502b11a0e37e86828d031bf434045a58dfe16922d0c6ff0b41167637f859c8b471bfc2d143438e020d0a1a4c70106910d0638083408e6f1bec39b44af80d212ba258c069096112ae03484aaa34f1c6c8ba51178e02445a887c451221d436603390d882af01940bf815682ef01940bb91a6a4db199c01651e381fe1fd603281568f0f1e1c44587eb05d91f963fa88830fc91fa606991e28e671c7439942eb858e035c17547db8fd21f6a175c41905d549ae2d38640a4d3105c0f644b380d212ca933c7ad1021499632286472337162430b47df8eca1d7a3ddc7df0f75205642d88148fa31cfc3a3843a87ef0b440e583af23360fdc3e8888b102120de40b8836a4c715a429947b591361ed2930c06706ce055a92fc14f0221497625185cca1df)) (q (ReplayFast.packedGroup 6 0x3ad41a78efaa0cb431c83590650d0e41b2863d0cf218a1a2486350cf8d161a3c86753cf8182019c032837b0e3e0e049e7831f082151461f5916b289f106ca26c8211155512e10882e304ed217e89f885ea82b01a403386a0916b505445a54498cb21a7aa23c493001201c2a22c6b10d314c1e0e29306a8870b148ce477b8ef6091a8b1c1c90396458aa20d161083950fe1ea83c8a87b110c25c8492a87717745cb543983ea49ce1698246907b49cc41e54378086037404148358042009401590df0b4120964128834a86b1d943ac54338a5250c62258508a85f1c943ad460d8c1a06b2a16c3fd0c7606b2a15c5fb034548be0e982d5245d50a60e480fb0299509e02e81d12415509606f809ea847162ca10c4590df1507e30790f6a83b0b2c125541b839e053297cc61d09f24be290dc1c901f606bc0b1921aa8331204028868094730f4451c5417822e047c57048b5915a232c08f88b4a82b5054470811b11e1505608c81171289504e54b86a5152950462ff940fa29a06eaa06c3d10e91502e3908758a8131604a03c72b0df11ed627687b509e1501639585caa807140429b54018cb219f29c1c67f0cfa01549c153ff8cb64ff614486b4a7f71cac2e353f9863a04a41a345fd8c5217f223cc46708f200b29fbc39d010206429fac3eb08394fce1158348887310e403953f18c46194a9f7c08104f94fb61ef93eb8e42464a9f4c3050db54f9e119867e9ef73e0c7bd81b11e594f96186811706614976393925c8f3f15243cf53e3911e1fc48ff51518e2e45429f0c76927a94f7e1d493d4a61b151498653dd86221c2c9ee5143a286229a9eec3b3228620229b2c70126c94f6e31485fea7b31c2c188833123ce0d5a9ebc70b06220f848b153d58e3a1cda7a7c1b5035e3d3a9e9c877114d11061ec8440a7a31c749e7c76b0e6d4f36391875ca797468c0a242a78fe20a9c19a420b8416083437c53c981120b0c90553c78a8a111c24d9245a48a13da9e2c549088e1a3c24d53c38d1e12629e0c0cf01ae3a629dfc64d0ca23c629dec12b06914eee0b6814aa7730f0c0d353b78e1a1d4a9dac0eb018d4ece16b82ab276307fc14b53af808e020a9d6c6bf18754eae39386630d352286450888ca753162c2df84550df14e9e24e802c8fc701943f153a58a22143479853a3a5fe124a9d0c16d1e3d4e7e8b385fe8fc701a42e7435b81da037c79b435386a61b7c1ad4597902e1f8a01fc03f0b2d4e7616f80c6a73703d407d8f20a733206c20e482b80ba20aa9cbc05500594e5633187290df14e4e17f83d92723026c15d47db85860b9c3ed8280a71f15343438494a71b041c0af538b8ab612c241cc557107147060e191c102954e261e1935185be10329a7c3c322794ca689f881c94730fe418f83c6946f0b6c20a4a1190c222a2220c2f908811cee1d2873a93ff08ac1a0439b825e0e6c1a1413b8b12184a09bc13b003a04da28fc51f13fe4d4451b8769142128a632d8a1d88e219f2508d351146e1ccc2e98a10925b0f7c900451f8a3e24b430f934e925b28744968a28943b147c23a89ed8b3a275e379867c925b1afc49649b98b06200a481c2df082523563b583a70e6d147e9a88a370ed2147a41cc4510959147e28f811313ae235451c80870116021441c85e713fe186c4818a1d268a215c3e281bc907320e49a88a370df61d2241cc9b913ae1d1c4f686ef0b3a20e44ff49eda6a2451451b49b9a71227fc28f859b13da24b64969351146e1bec9c5874926520f64405890313721f0c992538ba6a21da451b53898bce275a4f6c9d713da4e2423d938a93db27b436086bd125a28a4246c22f265d120e241802109194e2e35f8a288a3f275c28f93898bce27fa9c3c6fb0ed21d229c2c0e301454e0e2258484a70308449974853a28a1bb433f48398e824d4451b91450e3a1754508451f91aa28e4043808b010a4dfc50e93810c3e27b42af934510a620e428f86bd08ba4b1c51453818b3e16042ed8a10a6ff186c2c1859ea6fb160c2d1537b87ce0ed29bcc47b0b454dde0a9872b0ba14dd6395837ea6e71db49b8c3050da94dbe23a936d8b0216829b5c08103294da618683eb06ad1136379867f0cfa01542268484a6cf16042cf536587ae1d229b1c31706894d8623d8680a6bf202489f9206a6bb1cac0a9837ea6b70a3c89253598cb61aca9abc3df07914d5630e85010c214d4e39581530b954d462f489ff0bba17c450889d70b02200c9a7c9ed0d7a28a49a6c65b269711d433e53498cbe00b29a3c7410da54d163148600a687020427853418dc60eda99fc2df08214cde3b6874891ab1d9446a53338cbe1974016532d8b061842994c08701120f541ed9328a47f0bc491f532387aa1d224ccd20f0839254e08f81bc91ab254c996880b120602143e180870376076446a81d5264a26e499b8a290e8e4c8c1fe8999266624b418083a308814cb6481932d13724c943e1881f03be4c8c1ef841ca6474c8c3ad532da6464cb43ad533792a64c8c043808b0d7a27b430e861f143a240c4ff875b263e215c3e2880d264a4cb44dc4953a646021c045808912064cdc4cc895314521af435f89ed125a1d643ad862307be0ed440587c310aa4c9430089b9143a448c99ec50126771ba43594953a66e2664481808701121bf43a49333125a0f6c891895313720c3c99283b72673) (q (ReplayFast.packedGroup 6 0xcc034806f0f0a477c04a84dd1ee50ad605d801b056a02ec00d948105fa027a3d1d0b509aa432201cc06900c60d3477585db007102560da80cd012914c639583848073179c03180690226008c7ca803903523b0a01cc06300d20194759816702263e5401c8e9b01ea399406180bb003607240a387ab0f6e028404f87a311e214c44fc89f7141216940ce94331e1650ac3208f0e93f351cc4fc819d131a0f543a4843721fd14c603480630a5e14c476d48f191ea51cc47847a380c601a40328eb302ce044c76b818d035e22b201cc06300d2019475980f525f63b0c0e487a300713e56034806526fe27dc2e7862307223c462f88a00807300e40d981208777008c1dd81a69e1b19f4780c6f30b453b6e7808f0d099a3c4242fc78300dd21261a5911e874321243fc8334869b12d406180bb069a217c1d08edb0a5615c276dc06900c63a962af8eeb09a641fa2afc4c709723ba21d0c85f069a157c31187e3096a030c05d806500c615c430f83a11db63a940c683a721fd0e861a684b510be030c05d85710c3e157c31187e30046006ca3f813907423a9625a8fc1294227da42fc34d0abe188c3f1949910be51d4a5493bf096a01a40328fc109a613648588fd10b3616bc4fb434d9d4a131c752806900ce0d3426e9066869b3a940348065069a1a8626e8fd4869b1a847528069069a0d4626e9074869b3a940b682c51d4a034c2af81d11f2a188c3f187d506a20d3426e85af119a0ea41ce8a1323c22522826c0d3058a218c4158783000a01ba7cad4711d4b01a403194ad1d4a157c31187e3096a3b6c0c294b100d2018ca594ea9898a13447804ea580d2018c75246a180d2018c82686a11d4b3aa475246a1a09a1a8242fc06910be131c7ca485f80d2018c42f8ea4a09b157ca48887d00d252bca3784b5018602ec135949b0ae2131c03494a70a421374034806700ca432482690671faa4104860854f05a651e2a57c06900c652bca4d94b12967193476b54b180c613143268edca95f01a403194ad9dd61314779549980d25264a55c4c709b24212a48d49110f952a60348063098e44aaa48d4910e7a4b02a53c4d309ba42caa48c4b500d21d240129491098e52762698e86a77f188c0348063277e3b5a43ec06900c621f4a53949d1e19529e26284c71e3552960fc919ca9471a24a1c51d985964762a50c5e10baa2802a4fc27f21b55276034948891432284906549b830a008c00d833b026552660348063292f3bac25f8eeea903019ca4054959e2212e47845493a3ea091aa48c06900c6399425c8e62a91f1c2ca46d1e522b10096012801b0dfe1bf4244548b8fe24562a44c4d909ba430a7cac4d91f29521e29680a09d5313147544ea78dca223242fc4bf1d4d157e1c880c300d201942f885e70bb6280450985cf1d3e19149bf855f0722019403185f10be6217c46b81d503260e8ca3e485f8be2179c2f985db11ae2804509812f1d6a255c395897b0ca6217c8ac54858cb219faa41c6f30dda1732a40c06304ed51fe011801b026951f648281df137551ee98b8782a8f3022c451547785a248e2a06c76d281951d60c2906a8d43131c3504f978fe20cd2350c06909ba3e5a34ec6a10dda1a72a39c61f26cd51c6034946f89ba131c844546d897a420aa35c011093551a6960827a8abf01a403184bf0abe136477552a5836a4a927abd4691fc606cc7ab5469836a06bc7a554678eca1d229bcc5810c3e4de2a32c7050ea1518e28086b28abf136425f855f072201a403185f10bce17cc32885db13de284c50088d71dae187c0c29366a8c307d4a2154158e425052a2fc3e723113a7e3918eb49d331fc41974e979d2e3a8474a81b11d3d3a5e74b8e9903663ae274bc1b5035e3a5a863c0bb02c207c486352a5812a4a94090545ba5323baaa2cc7f3240d515e1ca93cfa1f24f3a985c017000e4c2aa2ac61d26c9431e0328063218d4a6626184cf20fd41763c1882709253f6691087830486218a7e9c3a9237d3f2618692989f83174c2f389c89df7472c197439187221abe357945b1dc7030c03480650c8e51643224edb9db6177c2f989c89db723142ed88cc9d6b01a403285810b991abe061871d28a90e461c894571db63b8c1d48eb500ca01a47e984c7017607c47db80d102ea01940348fd300ce3f0439780771fb21e2c34588590d5d3b8e1d294569db7515c1d283910b623ad40b68edb117e01a405d81f1207e077c4564edb8752515a75ac06900ca018c75a85b11e1d0e4603280690b9e515c060945d1dc63f241c889ad1db623341cb84131df625ca76dc0bb00c605840f081f11db50e4603280631d6a0e9c1c888cd12e605ac77d84291db53f26a2b83a500ca01a42e7945d142e515c06089ad20ba517c4668397082625cc1f58fc8a8bf02ec032816103c207c47db505d80ca01a42e79457075205b44664ee380ca01a42e78a170182019c0318ee31f8205b446683a7072e26b4209897307d64172a2ec71928b71d8c8a25457a8ae019403485cf00ce421c7e190550b621cd438d8a0f0d16424aa2bc0c300d20194a2b87630c8e191438e94598b121732a2bc0c30e6e4f54a2ac7190c8d514e0b58eaea18f3de48638ea300ca018c867c1631d5d431e0328f7900c63b427bcd0c702d205bc7bc50c79f0605947d8506d84961ebc0a6506b817607aa77dc06500c6) (ReplayFast.packedGroup 6 0xcbaa92c27d2a473bb415f55218aa21b62a8fc591034a184aa8ec6a50e61546e8b98598aa33174c72255178e4e1a6290fd21f11554ae60d492b8a007400c3ae55159a0a0fac7165513811a4c82a88c09d0575543e4a9933920c545368a6931eaa1b1c8c37c550ba40e0cc41868cceaa1306745ba5507855a1b62a7cc61f29f150cea198b64aa0b17c42fa8acaaa07049c01654fba9f61672a80c62b1c7553ee22594fb005953fe225859ca9fb040409954fb8202167aa04c763281153e623d859ca9ef00944ec54f5804a2682a79c19d264d53c601381aca9df15ac06354ed87be1d52a75c6f30d3153a62c5802ca9cf0bf415f54e58e220fac3a954df880e537aa71c7670eb1538608f9184a9bf1c943b054dda2b64a7aa6dc3e7241a451c94f5185a40e461490654d98e421a8a22cc459089619f2a4ec20d29395246a4888a6a3970c348e59158a9af1bcc37685c6a9ab11c4a0054d3835e1072a68c1070351533e3f99158a99b077c0df54cb8e3a171aa64c27b055609e2a63c71b0d31531613882bea987047c08d8a56a78717ac9e154c18bba17c46ea54bf8aee17f2a5ac11f296952f601683272977163437c43a187421662a5cc3df1141291608f811b148952de31488a0a96b077ca59d15929634ca421054af8c525142a56c0db0f2d52a6210920f0e61529e39f86daa29b45344a94f959f2a064aa50d32722b647faa4ec1ff0cfd1c4e3898876a9370f6499b54998ad211c4275549191224832a44c3011099521e02a82bea8ff0bf43c751c180ba4702a3dc3e723dd24fe012893ea8f308bc34154758bce17a45bc54718bce51be2f48df2a8d308bc33f543383b22aea476c02511d9271601289c4a85b077c0dc542b83c22902a0ec0810319502638c875ca807040409c53d18bce17a42e98de4a787179c2e98ac6a783177456f53bf85fa1b6a9d1c22d057d4c2e17d82bea42348443a952fd8e0a1c2c62a52fb8bce17a464352f18bd217ac54252e38b124d4a88dc1d122354b862a692f09f7f03ac7df52a581d64b82949c4c7294d4a460e6942aa4e71874a01525b8dfe5022915c54d2785477e16d93b4913f035c44f489d8a8a227244dc1d31135151e030854690670384419512b8eda11021ebc0d327810e6e1eb839aa1d30fac8b550c981c60282440c0cb11013f063b38fc0a1831d94a0543a7874e4f4285ac04b252142be16e90e8a0ff418c4cb5075890e1672835c2710dad419e347877aa0c7021c0449326a0071bc41e34fd1875243ea7e7c6ef22893f06200942e8f371e6c001801127453efe21a81ee9f2b057495781949eeb038c05242eb85360baa3bdd30b0ef53dce0fc941c9ee31c8c2c4863b0b8d3dbe31d813a9ec7014409c4f5f9bfe1b0460e4f438e261c243878e5c9e1f3c3c8954f119906376408f8b749e1f131ca44460d821e1832785c7af02953bb606e92fc9dd7011407f817902693b6e2c186129d7f1be48fb8eb38cca00b2757c44925353a9e1e182df06ca041c0af840d263a06b42c4942d0e46171a74dc41125c6103273bc5590c1e19124fcc66709fe1aca1b8c06506f20dc410386f908b200b247fc1fd04b923c614782b690fb1b042b04833855e1fa6027809e8f4717a42ee89f68f27195c3c2c6a51d4e1cc2357c06900ca174c2f488cd11ae1abc2e740958d1e49ca012c025012a131c0328063098a3ada350c61f0b45157e30781a88777070c06b882a86a30d2c9c4434d875a069a15ac06500d2173c061937f1d3e191204ac02529520d340b380250b62025408982b5096a030c05d857106a217c41d48a1286a301a403285cf28e6188c1c885e71e210ad60348065119a173c31183910be2235a0b2c0bb03d102561a6809502ce00940328063098e3aba04ad49900c600942af834d00c60194a388eaf01ea019c76f8e61004a025428585210a563bb42a28447056a1eac97681651dce072475f83bb28d10ad641984f482cb51c4031834d00ca3abc01280f50b62051a04ac4b5018602ec2b8403983a216d40a34025869a019401c802500c6044c0c8906a8073009401c8069012a0d44012834d00720ad407a816500d2019ca4484dd20ce1fa43c187a925da42842149180856b01a403286a0833f02ec00d9486812b10d487f405989aa3a1a012c03900d2009426e9040804b009443e40338c3a14d2012c025038600e41a6806500d205bc0688033096a030c05d85710a163f5426a8fcf00de14b43c28f4323be0252012c039069a05bc0688033096a030c05d8069004615c428582b511e21e8c01280590c3a14ac0d48f57033e135447f8793012a3dca47fc16f01a200cc92d419f818201a40328f6f1f9e400c04a80f5033e1e4c84c87ad25d90166285816f01a200cc0348059258223fc26a806f0f061e148ef80951ec63dd47b782c50a424c5c7b848ff82de00cc7b99075012a48643f44025896a01a403286fd004a39dc7438e7101ea06d4952845f11fd1e8e06180bb096a15c4034852d0a4a14bca4e816f01a200cc034805925821e8c16989f909aa42bca3d806e93f30b4c0b780d100d201648609075262e4a4a478c0c3017612d42b8803900d20d3403388f11ebe14b483184d520cd23c6032806900ce3efc07a80c3017615c4285816f01a200cc0da809524561e4a15ac2b5096a030c05d85710a1600e41a6816f01a2)))) (q (q (ReplayFast.packedGroup 6 0x5ab622595210a115a262f49688ad57188c45056a981ea051ab53c5e915455a9622b8508ad4705641c056a18be25a423f9c7f3065d590e1ef93749e873d0cb2155bdab7a185ab4fc55b09594da63889368ad3b35f41f08d28ad370f9c20e5699a65247fab4bc317280d5a5627e8532a36f46dc1bd56938c52337ab16d2d90dad5556b1695551c55479ea9b91e726d15a4667585e919e95a3e39496790df159ceb2e9672ad1b0f9c662568b889259fab44c5f11a795a1e1c0810b0df15a1605e8410ad071caca5d56818bd22ffab3fc31b063a00b2b3cc3212cf149260279248acfb30242f38c20acf730cc3128c2cacf30c8c01656778aaa15c2b3ac5e90bea2b12826c05f209959ce69b83f119c941e683c8651203d57ae99f837cab9b18ac71f55c1ab9a57acae0564f8b860632848d0910e9e41e2511ca230c4a285a502ca050ba6285ab26d64f2c99572e23c8ccd8e56163419186f88ea31d4c6668750a7874f0c2f495ca999b53941f38629199959c6395918cacdf358c8ff8ca2acdb054c1bd566b8dee0df2908c3e724220ed2b34c3e707d6332aae3d5c71a15599e2f48cc8ab87570c6c585e71b49570e2f495c2a78737ec2f38e389f230f9c1d84ee787c22aba0b7cee71f2205bc80f4adfa7862b7ab32caf72cc71894578479b80c21e6ab30c72d0df1597e69783f119b559761f583e719a5596e3148db6acb31ffc45356578206041437c565582121be2b18c7052c61594e05f81f0a9bb47fc1f394dca7c74f8c9065491a92251921fdc3fb018d5936b268da4ac9f593c2eb964f0bde2adab28c55b09dd593e6ce85e5156959366d785d9157d592e1968598ac931c9c34d56478fea1732b22c6ef0b39590e3868e48ac8302f4209563f849e0e02b1ec449095d58ee16d8412ac731ca434d5637ac220d02b1ac3eb083558ce2bb85751b5158c638787111a29487e1f5921f29c958be204875a925f1afc497562d8aee15ec712562b8d7e30c2b14c5dd0bea2baab13c5e92c4b177471056238d7a3042b10c6bd1831587e39386f91d67198c759526388de498aaedc6652bb5587623485a2ac371c9c75f53578aee223c446884f21c64d5c2ff561998d64acc6345617871a47f2b0ac56922c947f63b691fcac2717742f48c1aac230884118802cac1f1ca412b8663093e1a7ab06c4a309cd576639595d8ac17162c9ca56098eca430436a92b70da5581e8a4916cac0b18fc3ac51dd81b64772b01c3070ade1b5a77dc30d1df54e7e387857b0c624e7c3aa5601861a046c19855ff8cae221aafec39f0e6957ee1d48734abf343a48ae953695d318a43158ae8ab4718a4ad155f7872e1cdaafad1692be74ca419854ef8ab219022b1c56329dd57c61cf90f8abdf4b742594dd58b9617342ad864495bf2b7c6ea85df158957b605f8646abd717cc6ee55e98216056aa86c58b2a19579e2c586f8abcb065c9ed4adf8bb617cc56f55e388f219f2481c3cd12060f22af0c70d1bc5577e22e8682abbb128c27755db84a21a7aaecc3932319575e2519516abab1ca4251869eaba70784210453182a614c2ae8c01f005612129edc57727b5573e11a8682ab9b17acae055cb8be2377aae4c5f515cd571e2f38cf4ab8b0c343858354a5f74bec64385e719414bee97d85f118f9570e2f88d80ab832b3c2f38ae4ab7f155427c8532ab7b156432355b7804a2312a60c06300ca064a9e8d3d1298256daaddc43d078d56e6255869cab6f38942ed8ddcab6b1c1438587071a4d56ce2ee8c7eab6356c453b85df18fd56c62f985db14f956bead78cb50c4a32b2ad7c62b0c523292ad6c43d079156ae2fa85dd0be22b1a853c5812a1940ce05f8640a06340c48538651206540c6326864b206110f6192832700590ff61fe843cab53031432055a78ece0ff43ae5173a2e617faad2c72904ae196434d51798ae61b8c8bc55a38c5636a2ad0c30b065d513ea278752ab3f11d4a00559d84c61a728bcd1790b45566e40d8420ab331f342755597854654daacac7211d7d564e01683251d7d564608b8334ab1f1604a65558d83b206e2ac5c47b0cf954063149500ab130fac9005587822e075ca67558584ce1a72ac1cd1d1b6e0fac72a55818c5243a2abfc7290cca1be2aa7c31f2a9e04041e6557d8dfe187ca06557b810213aaabcc31f24b552a60ef94a8a163135c26884c5216155de37a83c6aaeb186c2c1859d26fe55ce225957180a6121aab7c11322b155b632f82230cfd55ae2c1861b0b3955a638287071c35559e32f82270cfd559639386f8aac70c7c20283c6aac3044c9bf555f83be4fd2aaec61b0b060154aadc0510b454d5e8c4819726ad1df63be8730aab3104c1e3555787d63f22a75d4eb0b8d55562ba8e3eaaa70154244555183be533aaa7c31f03520f32aa6c119150d552e37386e90d314ae60d492b90795552642c882e90d321a444651cb8e2a472a9a4c6830cfe11fc9a4518387be460aaa3cda10d7e2fbaaa2d5370546106aaa1c72907015506108867eaa7f1c748ba553d8236291a927c307249d54ee2b486d2aa3b1c1ca8e5539842e54de186832ea843115ca1055358ed21b4aa99d4850d3a097c36b553184ca1b52a97c04d0141549e1869526aa5b153c8e4552b85c60adaa67c3eb299d54a63e2882103be0f5489283c7032e0f7c990841f011a0b8c15d55278422) (q (ReplayFast.packedGroup 6 0xf7c1c2831f13220f9c2fa89ad071e233247ac025139201a403191890bea22a4466886109de0e3c2ae88f5135a077c329469f80d2019c032908720aa0decba083df11421a7c3458a0e928322d450483911282177450f8391128a177c46b49458186191c4a2857b0e1e0e44089895b12f60c348ac87ef22921b9486b86552e7d25160348065128a3f0a4adc391030a0e3ca3e8968928b16c484349418722256a45ac0c30c8e25044a288b492b717744ab49458b0655ac2ee839129ee200c494c475125227ba45ac3910862284c47a87050b06252430d8613032e044c03380650046069c4a289ad03be50b4a6788b50f7a25cc18590e329da0e124a2c6ff2819250631585832ad600944f38803141522d619888f50fee1f0ca16443192821c6406084310e3e104c38e839114121934032806321fe25140c6937f13d6281445a85df2e8a3e124a2c43121fe250403280630046006c09983a90325250621880c3128a17742f485f1128226b44d489a10e461f8c9598645134a55ac23a86bd136525064a285dd13c210c487f89450bea17c42f480c30046006c39587230fc619144a08133056a232a4a0c7e30c46019403180230036063409c956b12b63edc4b292b308ea25024adc9dd2566256a7dbc06700c60fac874945111560b8c41082772e8e0844afc4945886251f44ab84312e9601a40328063120a43fc4a28a130bb6177c4ec88d7031a044c4b4872512f645644bb87f710c2194c2d785ad1f6925a650980c300d201944b486471f6e16c481f49458e561c8c4bd8a3b299e251408f8a00ae9b5134b4d574b93760e4438c871d137e18ac4d6574980d201942e78972ae8f457c4705745935a0fac4b957438d6a09fc993573f89e61aca8c3c80714613e4e0ce921693e7047c8ac49e1804a2724377806900c61e8c40189e109da00944e4847513e53e362ee85f5119928c618783b2944711bc505c47513c227ce35e8a0a92b711d44f986bd146110c64ad84311f1a17d451188cc9f1b17744ad4a278bba25224bfc065069e3f0a4adc43112fe255c4a483910e3218ac4ad4a2387465cfa504ca230c5618a450449eb91b618ac466497f8e7625fa4f3c9c90c5627724bfc43114265cfc1c683a312f6235c0a088d701760194011801b120a04cc0f581d9022e3dda4bbc06900c615742774969947618ac509443792e618ac4bf4431886210dc4a2c71d0e46030ca7b92b30fc627bc322956b08ea24a635e8a2c886f10c439187270186009421b89d525661f8c4f586452ad611d435e8a26886f1bbc3918431086e2514494894f8c3e1672494c4310e4610dc0128929018602ec4a74945804a24a437380c3017625144a7c57113861b04a448916928b009423d861f13a21afca4d891692531c8c39580c325661f8c15a8645022655ac23a8941061a24a44f391872a3924a630d86e70d7a1b04a4d8928928325a435e8976886f030c3f186452ad624fc959847512821af44a744318e3a10c44ab85e9128910c6218843700ca018c011801b1f2604e47c681909f2717a44654f8d8bd20e8c46544378bea10c606187230fc6191438e8a011f2610c42f588d688631c7439587230e4e28d43f186e70de20194031818d032210a42188437120a047c7c683c90c0e1d227c9c023003604e27c6c97b1476030403480671336105490383f10fde3e347c990e30d1e4edaba0c06700ca1bd43768380ae7f019c031830504f55cf618786e4ae7702ec03280632e7307bc0c657378c361d22b9ac765285d5cce18883e106a95cc613f82b6ae5f1db418086d4a6570f54995572d80d2019c34e572ba66a0a3cabb572987b60c5cb93c38906855c860b1972087fb1d9c1fe57258eca58ba931c61f24c55c8e3b4878e91e30f5447856b387a65aca7ecc05f1fb11e7e045879ea37701748dd51638382458a980c1c52601469634791a501295c860e196a8ae3f1f4c3c4806f000e091aa58d4b1240d566e15282a72b355c7617e822b04f95c6e33184aaae33011404149ff87b627fab8bc57b033a17fab8ad60927d55c4e33e956d08f15c4608f9206ae1f0f6c3a4570da3165c2e8a092069333266439844f989f21842b84c403018d0ff61e883fcae0f57ccb4d53e78cb24f9ab82c08102a60642b81c62922d51a8e35a90af0d455c060aa85cd2d3e172ab7fc15507015bf61bf826107095a0eb3c9682adf7053c1c056f982a64d4c37b9374adef098c1c056f58952545ab79c6ef0de20442b78c47f2b9d5bbe17a86d68147037405156ed8cba11b433e44858d0619fc32e8484add71204ae756e984ca0e12b73c6f50dda0dfab72c24f041d5b8e12984109e871c147a156e18aee1662b6fc3e715115b7639581530b995b6e32d938326b15b662a88570adaf1ca434f56a180fa09eaae3d6a12b8d5b562c185870359573631495ccad3b5a746e256d387d63102af3c31f2ce14e5639595e6a19f0c5c9ca4f79ad7e1b62751cf791da2433c75156d1895a19142e856cf8dbe1d52a5dc72729755b3685796c0a9e353c414b56cb8e821b525e3c3eb07ce2f1ab64c3e707655b1eb3c9406ad8b155432356c38c4604eab60c69d2c92443aa03c589280d56e6b2495b8ad7f0b5c35a56bd8cb652149d986b4ad770b5c14b56b980aa19f2b5bc6c11c255ad63608e1cad670c641a156b1820e1fd2b57c44b0059) (ReplayFast.packedGroup 6 0x3742774ae995d25992bc9c4a90b9d1dbe06d876eaf230f8486d841b2f1f09fca95578dacae00b2bc5c6ff07025a1c92d815888031d9c1ec840108755e269759310af0f0a2c892528f803e4a3abc2c11326cd5a0eb41802caf0709d413b808107555e062ac9302aeff1c8434d577d8b125a92b9bc0d301ae036c76c42e785ce4882a32c5812db9209637f973689eb18a4a3244618e8e0aea222c44509ea209423040a38086028a966c58126ce167402992ccaef716049a9577980a61672bbbc3f106220ec2bb4c28f07960f1c37a810d0abe1ae2bb2c6610d6906d60da97652ed15dd63f582e8a5a304040828612a0ef0e1c96841b5836a5da2828d0770d164142bb9c2d104915dc6023817901fe098c13787f5236e0ce4099566b8dde59aabb7cdc31a6a0fc467150678a9a419abb6c553096145be86d83e122dd5dae30f85a49f0f51349fa4f7d9e663e1c0d88f7caed33d4c0d78f48aecf07e42a691a4aecb06cc7ef545382ea514a756c17502d63ab2bb1c0fb028d5d8632d96bf24ad5d7e2ac9430aebb17e40d4575b889e121a912c20b22790b9e91282e69f4b07147d2575989be3aba966c0ff25995d5e0188070aeab042c0af574f803a5d3aba9c31107653d1e04480871e8d5d4633d8ebe8edf0b243b747db83ee0a6c3ed574f8052121a923cf2f1e3e3c8479392471e515d1e0158029065247da0b1c1631e59294e52981e116cd5d165bd862916e55d060838158a25b0114896561b9c5e17a472b560f8aae114425955dd8d1250e43eb88750d5954b698c84952a4300448cec0172339545e161952c949b545c0f081df1499545e55b81d916c1295e52b8ac103b22daa52bc1e103be295aa81c54f0d9d53b602e805f06b1533e1ec82f9056d1dce35286928afb1eb43b9857d2d5151f61d191fca7cf1404988415b81fe056a9b7c61b1edd48d60a98192a28704bc1a4512f81a648d403943a5a3fe2f7a1c5c38b181e0e942ee8c1687170e9460b838b0dda1c9c60a86a50d52304c5fe867d08ea51f21c5c3a5182e0e2c2f88bfc87170e9460b9143182a1a94609838b26de51f21c5d12f071612741d28c17228630543528c132ada246c9f38c0d2dd6540a9f3c3a50bd2305a897d12f14c5479e29e8560a25f0e942fa8c1687170e9460b9143182a1a94609956d0716246c8978a6323ce30342c084752dd6173489685a0a3cf0e942f78c16a25f020427684790b1a44ba8a1c66109461a6275fc05504790e968df838b17720ea41ca83a514c62f345f6830d28ba30641f595f5022e2c2a1c5c38b182e1da41c58c17073e43ea1c5c91b0716305435286a918262ff411990f50cfe11d437a8c0d0bde298c1ce914287170e2c9f38c130d562ff48f38ebea7a7095406351e784621c0448d85f514c602042ee8c0f0946545c27694830de61bd40a8961aa30f59fc016812506853afe75f91e70dde1c9c60785e50bae298c8c38c0ca3cf3afca3e91e714c61794607858127a5522e1e98346a7a7461c251964702524db275fd3d30de61bd43768ebf28fb17a46064ebf8e02246c23b8ebf27f204a451d53d38bd230349e98727287b177460753d388ee246c232967f0d321a6c26f86d7268e09941a0528781025772897c1510b990e2e8978c170e3e0e2a897d12f250e3052897c387062e1c0448d872904ae0df41c093e718261aac5fe960f225e584408592a18cc21be2897d12f25410e2e1c58734a543445c13a82f52c121042943c6a5182648b6119932ea3cf45d460b85e90bba3034607812f26d9461e09785a0a28708ccab690f50cfe0d142278053024a00b2867d3d30ea9431e2ac8508a1131bdc37885ca94cb17d42f48a649f8730842f58a6c9f6f1c048674fb58c3e14e27c6c6610d353e1613f929e9db754843594a3b8e8e167a511c58d0b99287e1ec83010eda10fa50bc31126420f843de91ed0765284e02a96ae941f0194ad681070059282e38891e694131a3c3449088940b1c448a1916a93ef03b48e149ef8b7e16e410549e780b648b24f0c53f0b6250f2091c7ab0f4a048a4d0c0e900c649524c8c4510d6a1984259497f85ba031a4bbc545088e124a4b4c4df2541256e14b820d0d6525260e89286928b038c2a885250142008428449418cb61ad2494d187103523d630d8eda8f471e8c46688f50bea284a47ad45d0185235606980728f47177c06185dd28ba235a3b5c78900e11abe330933489d31c3c8a19200818710c40328063018613a40c886af0ed6177c46b89eb07211dae03280630322284c46687370ed6431a357c06500c606447c6469fa232051a274c4e9004a01a403185dd0f46272451184ec89d31a7c061806500c61abc31585df0ba60e4446b8a0129ee06349bf81d5143e13a41ef89770ca621744279217032e22d42d085a5120a1bdc3a3819d0792266a274c06900c6480445488612206157427488b588de24a2357c0c314260e44504937f13ee17ac1d486ae8d3f1a7c45a83a9147522d62ee8a168d3f285c2ef88da8187030c34f8a1700d201942ee85df1476236c1c881850b5e16b43268fb48d3f030c50b843100ca018c2ee85df1476236c46a90ff0325030e011801b0272030c323843100ce22d4504839112822524509869f12e6251447a897f20a9251608991892916229247ac69f2e8a17d41d188cc8d3f019c032869f11ea))) (q (ReplayFast.packedGroup 6 0x39ac0be98611e6e617c797836f06ee08ecc32d85b1e6508ee96e823ab0bb06541b3985d1e4d618e1ad98618a863cf2c2ece9502a605841a580af0a7639ac0ca836b06c20d94797985f1e6e14fc26c8f3300ee57bc3c1868530b9617e0a98161069602bc29d8e6b30323a540ca836706d60d84793985b1e6657bc96e86852536137c7988f3b243a1e0cc2ed1ab2ee5616e2a68f3cb0b3114411d58579e5a0d9c7935397a3ee4e5ac2ac0671cd648840378f25005e07f401b802d23ee3cc2c29cf2d06ce3c7ac28c68b1e75613e01a930cb09b057c78f4435886a3cb2c25c5ad1e71612606a80728313062479658479e7a47acc22cf2b308709c47965841a3d63ceac1fc29b05d160f61b38f2caa931a1c798867509764e3caa486ac8b2f0b3c14185970d9160eeaf78f32b0730d8c79658378e961b1c79e54a581125292c1acf2930674e24790485f8492447c8d5800310bd609e8da9826b0631a3c2a691d323ea1254c17c017012946d606d82d30986419a4d0c689058a4aac363854d0a86153c3a58f331e6e3ce40349831000e07e479482df261226847918e95305e01cc124878b06961fb48da8412b0631a241629289048e1f5c43a9824b05f46ac3c1982d82ea01da3bac689058a60ac0078775048d60ae162805f241660a642d86c89cfb1a2421c8e7cb04f3a54962c26f1e5920fe34480b7058a3cdc8f58f3300d2155c41f98291e5e609c9ce92c51e5160a60e981cb1e72183c790483fa1ee142c2b092ab10b620fac13cf3723d63ccc228806905c60b1411f8e6b304e3c840e081c9039a3c8c78f8f390b82182cb07982902b2057400e86612d1d60a6072817f04f5609e34480b70c1e3ce40e88f1f020e4ee479491d90fae205c31786cc8873000c0078438a483022c29e9240a4733c7c9d09238a5c31d2c32351eb85921a1c29f91eb0592036c97082e90d0e130443998258d7e1ab2970c2c925c21f9ac10cf2b0592036c26190671e4e6084c11c2611e5960867958f3b09860b2406d8f25006a01cc3c192e190464b82bb3c4c51e75511e796938d83024bfe2638e949d4f3a9c791815702fe041c79081cb1e5e10a40f64ea78382071c0e28f211e723cbcb58938d02c206042d385c11d2a3ccc2638ea723a647cca234ea7a71a17047538f292d621f7497f8f2705c2098413283a31e4a3cac20681f705360eb414052ffa71a17047538f291e665ac40c08e95098e169c0b08f3d2ece48ac00492feb03f0254799581d8956606e2e0864b1e7160660c08f2cb02f1a3c221854d0935086e0fb829b04360a049af8a30b02b4bac2cf479d8eca031c3ce9434b0270c1c36d80e904f9604639296758eca101c3ad55c1ab8217c4b3a57b3af6629ac3608ad6ac431afcb1057b38d7e1af45314f7b85fa5eca434c5e91b411dcea8e88690ee506d60da8f7ab01f292c2f48a5497f72f1c5fd86bf1dcd5dbebb78d7b07c2349a773cd231b7e0f846bb4bfb8d7e2fa65f48ce107e234ca5f4c3eb07ce333a5e4d76f07d60f9c6684bc7978e2f245ed83f117f52f1e5e38bd907c22fa22dcc5b90b7e081a560ca8b1dce2b0254dc8ff04f92a2e5458a9ab01b3b440b68fb0b017514c80f569dace65a72b33d67330160f9c1f59666b01717a4b2f47738cae1dcac04cda70bd23712c03c5e918453dde0b6817302ea3ddac02cda516d2047c63b58038d7a305a7e1ca651f856006a618ae69d2359e49ba483d81aa20f474857ff81ae4742bfec02b041219fc24557fb80aa122a8f3c05302713a4628691e69cfb0b4c9204e7b9cf61a243458e909cf739f43438e7aaff3013c91b5219a432130426d8e64adbf5a9428497c50df1553630381aa95175b7c54554c3a986553459757f781c614bcb3b57f585fa0844478571981d25c62bf9c6bf17d55fc652886bd14915a361f5968cafdf34346b183e11b4d345e6b68d1707c236c2bf4c769228a5174bf49534afdb1b0460557ebad7e1b52bf4c71d2d895f9e135932eabc31c3caf057e58d7e1af45fe55f78e3e57dabf1c6bf17955f869c184828a4f149c302975eafbf077c8c555658b025592508ca1122053bee3858efaafbb0c1413e57db84ae09eabecc47525ad4d963b693649f0f3e1c87457d78eca54eabeac2fd0da95f4e37886f50d315f46bb2825cae0f0c3cb834f138d163c4a7bec31f22493d5e7ab8f7caf9f09dca42825c8ceb3c9433a8f30af9b1cfc39957cb87b210ea414c54710524a42be4c7210cc21a62be3c741277d541e3a095070d695f16015802906515f0e12b82fd04ea09dc1c994372d960afabe0c12702a20642780c61f08f63c049b053118052163c0d39310af7f0b6c06357bd805a0694ad657bb8cb64cd2bdcc28f07aa23c4bdbc2bd01c20282bdac65f044e4d82bd9c3db04560adabd8c63b0f295eae1f389292d35486673497ab1d25220690c8880af5f188c9aa57ada3460522bd5c4c31d1d3a664338e990dc219e28f2c4a10b9925de38591e52a6d20ee41d8976af531af456d57a78d7a371a51cc28f14715e968af920f2a39599627684ef2cca14b6296930eaf471c2c4cc57a18c7e50d2a38d4711c6131f6a388dd8958b2b1463e811716dd48de37e86ff246d5e7e35e8dd095c717d4571579d9722046c596579b8d7a3402bccc6bd19295c161c99704af2f0fac502579585ea094c13d566581c6) (q (ReplayFast.packedGroup 6 0x152401181dd018e03242b18f2f248a3c9c0838f21309e03cc01484b30d0a16b4c5048499e7a4914793868f0046077406380c9248a3c9c0838f21309e151430c81c11e4603941ad84bf0ef63a5230cd7672a5916b602f8087039a447c05c834b236610541d6929089ef0d9479641dd89ee158c79792451e4e041c790810b01b23cdc79e85530aaa15447998f390c323cd434785fb03ba3a5406980d11e563c8c2d693d31c7a054495241dd9e42036479b85511e6a155479c85fb0aa63cf434e80e51e463c9c06c8f370aa63ccc34781dd174113de29d85631e5e613c27b8f2d06ca3a9a27bc53b248a3c9c02f81071e42021cc27920b23ae467c8e98f3d09ee155c2a88f331e6e1a3cc17853b097e125227bc1071e4249147938f351e7a14ec043984f00be1e8441b920b10b613dc2fd8f390ab63ccc34786c889ef14ec27b84471e66156c2a98f390d9f192c79b4563820e3c849228f2700463cf42b180c901b2031c79b85530aaa15447998f391e6a17ec2d693c530fe226a2b1cf3d020e3c840e592451e4e017c043984f0d9e626c05c91d70f92474c42485a70ac63ccc347919d0935158e2d381071e4200a401185c11e72226c32585f90bf63cdc79a92d90ac643da424c1071e42021cc2781cb248a3c9c02f989b2416216c4248f3930d21d3cc2795029093626c01492cf1e663cb49228f270d1e017c0838f21010e613c0e591d723e6474c424815d02c206049c6988f1d2921269228f270d1e041c7908087309e072c424589b8212041c2a7854d0a923ce47998f352266583a367cf3d248a3c9c02f810731361c9c39086cf0a76153cc50c6471e711b3e3428f3d1e42072c043984f2416216c367874f1e72627ebc08646b137042c0848e6b25414916c1e9244a3ab1534c208e9509864754c4cc6871e7549160858109004e39ac12e92451e66561634a86970df14916013825d1e7a1a140838f21309e123cc4c81891d2a4914c4d81cd1e7215642aa8f351e6e5614c1052458a9a036479b85510aaa3cd479c8f3b088e17ec26492450929626e0c48e951e7a153434280873135626679e8023018e626474a984101d23cdac4cc023018e0324013825d1e7a153434281071e42021cc2798993137131c8ea58998046031c0e08f2306b64ed4c10584fb1323cf2ac2cf3304ba097c34295851e4a3a54c278f3ab133626cc4c589d804603a492c589b859261e2c4ccf27312f0b4c79e58958eb2612e37686b2816b02d40e98ea706ca3cba317c68905a6091c3eb88170c5d610e2a1854d1e6e2224799539b81e6069c9cd581984be3c9216ac54305aa475a33acf2703ea3ccc04a87d710626064c2581610cea6252c0cc54d0d1e5d9c24c54a381a205d403853d3891e1a7234fc7d7235620c43c18495001201d233ac55504363ccc79d84c530863cec7998f3d0d0e3cac03180e9018e0b0433a897f04c6095479482b91e4a0a6c60346759e763ccc79e86870a9a03947918f2b01ae3c9c34e92c52a5a2b3413a81c303023c7a10dcf3b312a1a7c01080e90106086cc0c8f1e84371a7c2248f3109a220d4031855b01d2031c160802101061154072813d031e09bc1d486750d0237cc6ec85d71e7a039479181c304d209bc7938f250436528a34fc55b01ca3c8c031969f0d3e3c9c3288f3701d24f4a34fc69f312b3cdcbb9c0e505cd3c2e1a78f0b2ee51a7e2ad84ab0b821a7c79e5893a33e3dca34fc0e51e463c7c0e1869eb1230394c41c16b1e45036606a80d93105623e0388009092962362d88f1eb117468c03b588985a639f2c43d3a11d29621606b80d331073c8c0728e94b1030b24176587f8f9220b2c3ec5b5093161ee0c48e94b0f33cacc23c2651e59552603480c7273a0b0417082db1e523c9c79581f93052091c3eb8817255518be169853b0ab6154c2ab86cd1e723cdc79a84db01aa18bc92052c381d64b0a221cf3108865522c20c26730823caa072c0e5031309a479640e5b0f206240248f3b01ca020c87784e11e6e611c79958799e763c9c79e8f3109a24b14c3bcf250cea5772951d2a3029560fe25a84d5095a112479858298d123cf2c0ecf3d0a86036c34282c1018a169c251981d1e3e01740e798271e4e0b7479498292791609e0e7805d069e41b48eb91f123ea004c125506d801a003c836512781b60b0417082df1e4e3ca4c138f2523b2449cc1f581d894e6072a21c08903f2510ac3ac2c105b20b6c7938f2f03f20d3c12587af285161ce0e181c506e73c7c1b98f2eb0e30b9c79b586f858660fa2dcce6b0a7a14fc2a08f351e663ce42dc960eb0db05840b492718fea3c7a173c6511e450a06161829b05ce49c4140584d8b4e16d4c26586b89ba034c3c1807702ea3c8c325835a93df170479c420d8ab601a400f802b041a27bcb4784b2a5934b2479658679e5a0984792469f8b4e0b4c074869f1e66154c10d986730d31a2479d421b80c61f3c3e991db0ef244640a58147069e001407d8f2d1e5e09bc9ce8f25018e3ca416d821b1e55619ea1c985fa58a3c9200ac015002e051c3d782468d3f169c34f80e905a61a3c41793c5302e3cd4798985d8aa214842b8482f905a20bc88c919f028e469600982468d3f12d427184e51e663cc4221854d302e469441680130d3d0dde03180e7018d0dbe04482cd23ad05f60be985d047705fc796417d82a6) (ReplayFast.packedGroup 6 0xc3b547dd82164e821f9d84f21b23ca404489e68497042c78f984f01e614ec2ad85570aa63ce479a8f3703a2022c06c824b10560dde3ee8f1e8497042c78f855b0b5e3ce20a4c10b1e3e613c07981490a76156c2ab85531e723cd479b81d1011603642d791f08293042c78f984f005200741bb84ab095a169c342824b1e6e052474a80e5313a03a47918083038609540b092a31e4d05261f98f2b310a00a41bb84ab02164e840a491190f1241b69468f3a87e7092c79b802906ee12b401180ef24865d92125c02906ee12b434284ab02163c7cc2780d907e63ce48998e9520da05249d084d91e561ec488c9251233e1e247938071000e092a899c0e53106086a836c02906ee12ac085814922324e8426c878923390fce06c802906ee12b434284ab0b1a169c0858f1f309e03cc73581d10a8247c4043906d1e423c9c086958486ef042c25a83f322321e248998e9506ee3c9c9288f2b27424676c4280769093137c9d08f3b243a3cc21bbd1331d2a0fcc88c87890f62467c25a984f1d4e212479580af06ed44ce07284e330e1212625a984f109201ca753c8d51093001c12243f382163c7c42480b703a2070c79c8f2301ca3a541f98f2702923a9a7b9c1dd1e7905260858f1f01e6169c9d081489d4f613c01484b30d0a092479e87d7102e4b8436643f381560fca424c10b1e3e03cc0a287ddb122621a3e7c439223d0dde0858f1f00ba613c079802906ee0b6416d82d71e7a3c9c7978f29039e02243e791d701b23cdc3ee8f3b0d123dcc8cf84e30f623a549d092ec8fbb12ac25685a70d0a506c3edc7af1ee50dde0858f1f309e03cc01180c711120ddc06480eb1e6e3a547918169038605148dd911900061e2426c807087e7042c78f80f3005239ac0e881c303923ce47918f2101ca4bcc0868e952b0a12cc25685a7096a4e84bd6807681730fcc79580b90c33611c79340b982163c7c0e7808900ba613c1a787dd0a76156c05c8f391e7a204c91743f382163c7c0e7808900ba613c079802910923cd430c8f27069e1f6c3e7881123ae0fcc983853d082e3c8c8c08f368fb714ec2ad93c91e723a9c79e46198c323c84087810d02163c7c0e7805d004e39acac287db018a14ec2ad825d27923ce479e834b1d4f205491747db9cd61864790810d021e56144248f3501121f6c6bdc5491e7921264248f2713233cb413091d11e4921262ab87dd82163c7c0e7984f01e600a40fc834f0f9e1f7414247cf8f5a47d40a692771ee518660858f1f039e0f7c13f80f3032e18640d188490f9e491a424c55b0aae3ce42fd8f348f9f0224c27810b1e3e073c02e827f032e1f3c9e4885b1e7a1f6c41fc6850d911f6e0858f1f039e0174c2791d723e600a425684b51e5a09a41308e9525ca3c923e7c53b1e7a153c2a48f391e6a264435a86f5226518660858f1f039e09fc044805d309e00a43dc91b323e602e479e85431e6e5d9487990f11e623a549828f3a875f0974259834b0b4e50a20aec34f0489042e79e810b02ba3cac16b82d91e523c9c30c87cf075e1a148ec43af8c321f3c085815d1e560b6479382d71e5207e4c0f810b02ba3cac16c8f27020e3c8416d8f2f05ae3ca41d78109079e031401484b322664c6c79c8f3b0e9e1a246bd4619820e3c84085815d1e560b6c79782d71e520ebc16c8f2703f2613c8d0415d90923ccc0ae8f270fb63a5402d81071e42042cc428619018a02f4043984f00520954c4d84b3095a482c8eb8151096a1fb48f98077107e05d420b81e91e4521260ae8f270fb63a5402d81071e42042c1708f2f310a186405e8087309e153490587ed107e105c20c8f23249a3cb241fd88531011f6e0838f210216057479382e11e5e0b7479483af1e5e03947918419310a1f6c1318f2482bb621430c81071e42021c0ae8f390a9e20fc74a9869310a21224b4d8850d1e2126a30985e907f186431b84dd1e7518dec448f3a82bb6214c278029003a009c31b85430a9a1524c4d8f371e663cd434285c1253625a4c2c84b51e623a5479d930530ee1e0c3c591ab0fda216412482e90d5a0d2c14c866b02ba3cb41ce823c8c6f1864c4287751e75186608580c5017a041c790984f015602dc0e081cb1e463cbc07282e11e7a3a5479381dd1e6616b6263906683bb552479d410b820e3c840148023248a3c9c0ee80c701923cf40858f350b5a3ccc30c8f2301da4b0c7958637039a3ce42e084ab096a20fc79d46378046077406386191e460d6c79e92c31e56150c06492451e4e041c79080870c6e60aa30cc5ad1e663cf401181dd018e00a430c854f0a863ce479b85c10ade4a6a31bcf3d248a61a47934619820e3c840e092451e4e3cf4c3492451e4e017c0838f21010e613c01181dd018e0324905885b0d923cf22d6cf3d0046077406380c9248a3c9c0838f21309e1a3c2a685ac82173cf401181dd018e03249228f27020e3c84c27854902163ccc34785ad8b5a3c8c0e086188b5b0324072835b0ac712fc8338e948217158c0ee810b021200a473585ad09661c8495045ad8ac61d2c79e85490046077406380c9248a3c9c02f81071e42021c084984f0b4e44cc79c81cd0bf602e43e486368ac73cf42a4802303ba031c06485631e5e4914793805f020e3c840438109309e03cc4248f330b5a055489984151e720eb40e691a9252116b64248f331e7a))))) (q (q (q (ReplayFast.packedGroup 6 0x9560858f1f01723ccc2d880e51d2a0dbc16c8f2b310a042c78f82e11e5e073c16e8f290112613c12a436f9e7a0dbc1f98e9501723cccc239820892702e4799810b31190fce05c98411e650dbe0878f39043602e4799810b1e3e008c79b93090aaa3c8c06381c301d23a540b485b1021e3ce40a48f2101723ccc0858f1f309e03cc415879b011612f479a8f310c1e43b210dc0230192036406385551e6d043e3ba8f27021e6214c3c410f82923c84311836f021e0d2c01387751e4e0b8412e821b1e52022479e868502163c7c0e880b91e6616d402e984f01e6008c41587a123aa20c479b987d0a8e1f6c79a816313ee3c8a10dd389263a1d9ca05410f8eea3c9c1b782e102163c7c0e880b91e6616d40a48f21021e0434c2780f3004e39ac4a487b31062086c8f88089011600447948f3509361a1412e86b106ea1be210dc0b904363cca1b7c7751e4e02e479983f306de621479582d904373cf4c4c821a86df3cbc24980b91e6603cc0858f1f07e625243d988310f5a1dd479381d10b6a0524790810d00ba613c01391f106de0044794849b05ba1a1412e8f3d06fe4dd4392874f1431124e1f980b91e6603cc0858f1f12921ecc41887751e4e07442da984f04ca1f6c7958493310a00448f843f38eea3c9c0858f1f03a202e479985b5309e0d2cc238f2b1e5a621413482610fb63a54792803500e61e341f989e710621a14a3547db84d24bfa3bac7751e4620a479580b91e663cf4347810b1e3e613c79687db01a220fa3edc1d10b6a092a3bac8291e5602e47998f3d0d1e1f6c0858f1f10fa1dd410d834b069e4b2479747db81723ccc0858f1f01e60b5c16d8f291e5e0d3c3ed894890fb3cf44148f2b01723ccc0858f1f01e60eb443e82db1e5e0d3c9179267129121f64148f2b01d602e47998f3d0d1e042c78f81d10b6a613c011877501b2086c79b834f13ee3cbc7968f35084e151c0f48161105d20fe1388e94905362143bac10b1e3e074405c8f330b6a613c34cd8510495095607993a11055092e98c95210935052679e81491e4e042c78f81c901723cccc27868f0a9a092c34c8f2b310a09541a787751e5d1a6612580b91e660524793868f02163c7c16b8f290b6261d2125c0b91e660524793868f02163c7c079802304961a6406480d9310a086c0638f371e560d3c2aa85511e5e3cb479c8f35084e49e4414469981723ccc2a681491e4e1a3c0858f1f0392021c02e984f24161e848cf883104aa1a647958969012a3a5400b8007093605048cc469982163c7c0a48f271e5a02e4799854d0392613c043805d2416467c347826b28723c9212ac0b91e6615340858f1f0392613c04381491e4e1a3c88f424b81723ccc2a681491e4e1a3c0858f1f0392021cc27834b223e086e05c8f3302163c7c0798023019203640638f370aaa154479c911b1e69052605c8f3302163c7c0798023004e052410d80c901b2621479b8f2b05b248f492b825d0aa23cf479c834b1e6a3cec343911a8437086c0858f1f0392021c05c8f33309e3cf479682691e763a543439228843702e4c324149832e042c05c96f32fa61a6437981108173042c78f805d017239ac12581491e4e086c79081c9309e021c12a920b10b620fc79e42558496052479382550046032406c80c70aa63cda10dc10d021e56120a4c21b1d2a092c34281490696042c78f834f10fa3cbc79680ab0386072409f8f231e4210a49c48f2923b246ac3c1906c90fb042c78f8149069e3cbcc27824b0d0a02e43ba834b1e5a21f4795842711123cdc06c841300ba529479493891e42021c905885b306d21f6c2798850172092c34294a51e52042c78f8149069e3cbc1a58f3d305621f40438417306521f6c42982b05da003ca4987ea8eeb0b6c16f8f2b1e526214a52421b8292042c78f91a12266092c05c810b1e3e039479181c30436627479b80d91e5a09c47958f3b0eea3cf210dc68505b6095416f8f2b1e4e3ca4c429442817302e474a814902163c7c43e821b23433cbc1a7913383123c9a10dc0b91d2a14ec1258023043615069ce9764843701fc074821b1e6e150479c487d81723a540728f23021605ac78f40b982164e8405c80af20d902e605c98611e6d02e629d80f3016e042c78f87830f52051c2d3806b029216bc79c876b1e5602e4c3186410c8e06349bf945d0ba6177457240b98f161fb43c191ab015e14ec0a48023018e21f479382e112fe3cf47978f2931020f8405c487d84961a140a4810b1e3e008c1a791d91e5e4e74794476b82163c7c01191328497042c78f80f30052092c25984ad0b4e21f479b84e31d2a4e843b580b7015e051c8d188488ed700a412584ad10fa3cdc2718e9509be3cc401b810b274212d425985a71e3e03cc3b58f3903a2051c88c878900e91dae43e8f37049605240858f1f00461dac7959133a56e03bc797923d069e3c9a3b5c029049612b443e8f3709c63a5479d810b1e3e62143b581c3039e3c8c797835b2a923cf243ec029049612b40858f1f309e008cbb98e95274244cc05b81c3039e3c8c79791df10fa3caa2b0c03701b220f42b08f350a16507a43ece9501b212d403b878b0f1a1fb4420887d05d144ce014824b0966042cbb98e952742036425684b50b4e3c7c07987ddb116051a3b5c029049612b425a84b30b4e042c78f984f01e61f740a3882b2232) (q (ReplayFast.packedGroup 6 0x73479e90f31e6200dc03787831e7646ac34491d8839b058c79980690a76005406c8f27058a62140728e9502fe02b42a08f2e82ff058c79980b902fe05642e08f390a9e3cf20bfc1631e6602e40be815f0b823ce4796817f021d04fe1a580b902c204fc93841639e7a039474a801501b23c9c16298850b59053630381a881b3036416e8f29002a62144c840d980ce036479b91c31e6a058c0a68f3282c7036479b806724b1053606c8f3700ce053492a8f38829b3cec2a28015310a039474a8f3d0d0e0b2486880b5816a3cb206cc067002a0b8c79d80c701b20dcc0a68f3281b3039474a8f3b002a621405c81631e66156c2ab84a91e7a3ce479a825704a2057c06c82d682c700540a6d1eb1e7902d605a80d983a23c7a00ac0151e5502ae2619848802b005479d4075b0da3c8a00ac6193052039474a807500ca019c03480151e4e3ccc2648f2d04d63c9401a80730f06025479e40759e7a039474a81cd00ea3c9c34e80ab2486031c79482cd05b6476479787d32356204c3e4878302c6039426e8e9480eb073479e80e51d2a02e491e83f71e66132406c8f370aa23cd4223814d10621e3412b825f1e4a00d41608075002a05843fa40d981b20b04c0c43f78ab63ce416c88890d9d07360e686188583039474a84c9006a14ec05c930d00e63cd43c18559104e3ce424c987d30a661320e6cf3d01ca3a5416980ab2486031c79482cd05b6476479787d32356204c3e48783039a3ccc2a682c0839b039474a983f01ca3a540b1c07702c2058c9d040ab85a6039474a80c50a7602ac1608f331112156c2ab8f371e723cd426d92410c5e07340e981f91e423cbc79483c3276607d479242c189921dea055c0e51d2a02ac00a418993de3c7a072d845258a3cf403197731e6e03a40c48553018e3c948998f3b058262140728f230d1207d4123928923ea0a6c3f58f29113e0b7c797436f86de069a0c4cf3d1e665dcc79b8f3b258a3c9422190ef09ca062433a43739e5662141b981fd040a3c948e88f2886e7155c79a855b1e723cf4c4280b904ba0dccc3d82d789b60b5a1b9c1d103a60dca16bc05b01160b2429d94ad13ce4e94017844922250b56c2384d90ab6019c02d8f2b07ee12cc2e08f1f274246748f982d505ae031a16ac0d905c20b747978f291e7a073c04482d487ef1124798803708a23cd41f9c4d910790dbe1d6930685e70bccc39834b1e56621405c98391e5e0dbc796836706d20d7c78f985527364f2a1b7c2f330e60d2cc4280b9075a0c7c9838811102a47cc8e2985506f23c7a179c16930a50b5e16b80b91e563cb4125816124c24e82125c2611e4a1e2c3f687830fb202e41798f2f06de3c7c1b3887904960714791436f8f061f641798f2f04c23c943c587ed0f5202fc73581cf04960d2c1b4835f0296169c2d8983a8497032405e824b04ba43642dc8f2906b60bac79142f3817a098479280c906c6097486c81f305023ca216bd86704ab00d40648072812b46ac4138095002e4e3a057c2c5310a02e48f991f500ee3a9c0b092e7274102b678f81cf247102ae0688f2304766214795806b059a034479192c305ae594a00ad8851e56036479b806b059a22247998f1f0b624e8478f98851e56036479b806b059a222479984c9015e02ac05682551e72495c0338f270d160054417849484ab4e8478f98851e56036479b806b059a222479984c9015e0bcc12a987d00ce1a2c79342f3899220b441891190f1a00e4002807485af621479580d1086a3c8a166ce95310a3cac05780b905b20b5c79e8f271e521a248ec87d710620b3479984c924561a7c2d3816102b24e82166ce95310a3cac16c8f271e7a1a2416b8f2923b21f4c3e4881305b63cbc0688f23059a08ec0b1c0b902b21fd42d385c106963ce43a7922f11360fdc1d685f902c50b3678f93a1310a3cac16c8f2705b63cbc1a78f3d0d120b5c79491d923561e0c3e9911901b23cdc0558f0b028a169c0028075096a13547578f3084ab032406c8f37310a3cac79e8889018e3ccc2a8814d088e3cd2125c05b21b223fc7948f2501120b3401a919884374ee47904163835a3c820a6c4c9271d052679398971d2a137c79880371e7612d479e8689029202f40a68f2b05ae0bcc79491d923561e0ca51807525be3c8a0a6cf3b1e4e1a2474a9885260a1e2c3f68859304a0ba20a4c4df1e6200dc79d84b50aa601a42ae80c7111203241ad8f2b00e63c8c3c1878b10461fb44d0889f1e5d043e3268f22821751dc79340b981723cccc2d8f3d0292043c79c8023029a3cac92b8f3701723ccc0b18f270d1e086c249810b1e3e613c12581c31e4603942b1414d81723ccc0b18f270d1e043c79c81490436124c0858f1f309e008c12581c31e4603949848e95236a3cda0a4c49302c63c9c05c8f3302163c7cc278149029a3cf434798271e5e0b6c16f8f2b1e52449c8ec8f370fae20c49e298171e6a43b4798414d818a124c0b18f27021e3ce405c8f3302163c7c07980ab01b2621479b8f2b0ed60b5c0a68f3d1e521ec4347989282933cf40a48f21021e3ce43078f350bf2124c0b18f2701723ccc34793c682c7043c79c836f05ba3ca4044984f05b23cacc42810b1e3e01741708f2f039e1e8441b83f323ae1eb406280f304aa3c8c935882b110a058c1348e9487e7052479080b91e6617e4307889d1e69) (ReplayFast.packedGroup 6 0x32406c88630f0601d47988073005e00d4792817d83fa005405e80bb01ca3a5405c825d0d0a00b4b5784491e6a3ccc8688f3a80e701c400b8f1f1e5e073c0728e9500b6005406480d910c61e0c05c919930da3c8c039835a80eb039474a803700e903660388f2f002e3c7c00a80bb017202240458003001e3ca479a80d91e4a07fc5098f3100ea1e0c8d5815d30463c9a03ac0150192039474a80b9058201bc1ad807481b3005479780d91e4603b40abc2e30dad03660728e95010e3c840458f35001a005c78f81cf002a032405c8169083248843c181a70abe203c3d483ad1e72221431583f480e33cbc06c8f2702ae01c479880b901123ca4102808b1e6a005405d8a131e4a00341a580171e3e073c06480e51d2a4e840a2407381ca3a5400a80c909b201ca0a2c14523464882038c157001a000c1a580171e3e073c00a80c901ca3a540be8f2b01de03ac79b8f23099e05a49e5807082fb055c0438f21001a0d2c00b8f1f039e00540728e95017205f41ad8f2302d205143d8881506dd05f6171834b002e3c7c00a80c901ca1574078817d0f5205140b0817f0f161fb493482ec82ff03941608e9482fb039474a87830581055e1a580171e3e073c00a80c901ca3a5402d886323ae1e0c3d6816302ae0b047984163802e3c7c00a80c901ca3a5402d80b91e6e0d6c0778f231e5646bc980834d1e41055e00b8f1f039e039474a8015019202ec05c8e6b1e5a0d7c1b4810f1e4a00d426c89e6821f07f49cb40d9802e3c7c79781cf002a03240728e9528ee02b61bb8017802e186400a801701de3cdc056818901b2209c00a801701de3cdc05685a701ca3a54261853f30a2126206cc783002a005c0758f2301de3cdc06480e51d2a02d626c982c802f02b400b8f330b823ce436780ad002e3ccc2e08f39002a03b408740179e5602d479382c5015a169c06c8783104e46acbb39851048e005c24b40d981ca3a5400a80c9017203643fa8161288e01da06cc0e51d2a3cac05a8f27015a169c00a80c9017602e4735834b0e56036479c85bb098e095403980771e4a00dc0ee9111272e3cc206cc2c501ca3a5400a854b01b2071c791835b097e02ac753800925b61f5a06cc01501921a6205ac0b9016a60f43fa40b59e5602b400a80bd01ca3a547358153016a3ccc2de85c50b82081c79c825d0d0a3cf479d854f059261ac41186cd0c961d2c3a7835b1e5e4a0c0ca40b582c2005406480e51d2a02d43c184c700ed02d605681611e56169c00a80c901ca3a544138f2d271a0984792922104961a14c2d8498815b02e40af9857015a3cccc2880b51e560b140728e95015a3ccc05c815f02b205f400a80c9288e1dea05ac0b902be02d427b8f2e816b02b479980b902be05640be834b016a3c9cc2880150192039474a82d101d63c8c0e280ef1e6e130c3e740b5817260f40af40ad8172057c0ac817d02c20d2c00a80c9017e039474a8e6b015a3cdc1ad80ef1e460654795836706ca0dac1b08f271e5e57bc16281c50d0a217a056c0b902be05640be834b002a032405f80e51d2a39ac26c80ad1e5603ac791819504ca0d941b583611e4e3cbcaf782d1038a1a143e740af8bba17a46ce40ad81ca157405c8159002a0b8c11d80f0802b0054c4281631e6605fc05780ad0ab602d479c40ad82c63ccc05780ad1e3e073c797817f1ee502b60ab80ad1e6e058c799801501b23c9c16280e51d2a02e40af8159069605840e987832356091412480070d0a583c93e8f3507e63cc20e9c157015a3cdc0b18f3301ca3a5400a9885058201dc79884b5089212aa0abc1571e5e05fc0b18f731e650626c0d8f3282af02bc0b18f33039e074c0c440af815a3cdc0bf81631e6601a400a80d91e4e0b140728e95310a02e41428f29015e3cc401b84cf0582279c3c1808b001e46ac79a82450aae0d2c9ce8f2f069e3cb478f815705cd02be1428f29015a3cdc0bf81631e6601a400a80d91e4e0b140728e95310a016c22480af23ae022c79a8557273a031c7978f3d05ae1a14c0e8439096a443a16bc0d91e4e61a428f40af850a3ca40568f3702c63ccc0348015015e0b5c256939d018e12acc0e8f2e85af058c799855b1e7202b43674285815a3cdc0bf81631e66005406c8f27058a039474a988500b602240fc94a52792475c34287e110b647cc1608f31089202bc2568f3d018a1dbc14286cb082e0f9c93d8f2e815f039474a801501b23c9c25a80ae858300dc2679848839b070c79140ad9e7607340568f3501163cf40b18f330aa605fc00a80d91e4e0b140728e95310a016c34495491e5e0b043cf9317223e0fac3f3988085833cbc2a981cf03a63c7c79c92a90b824fac32341cd9e7a058c799855302fe005406c8f27058a039474a9885096a02bc31b8f3b0fd621ec344954931021b341f78f2e815b3cf40bf81631e66005406c8f27058a039474a9885039a3cbc160960f107212d479d80ad1cfa17040e98f38858303640b18f33002a3cf40e68f2f1e4e0b140728e95310a02e434282c1094602b40af82cd8e523e32160c0d902c63ccc00a8f3d039a3cbc0bf8f27058a039474a9885221e169cc138f1f0b823ce40e98f3b09ba39f20eec0b902c21fd41b08f2c839b058c799855303ba05fe0b18f3300d2005406c8f27058a039474a98850a7605fc05693a11e5e4e7479498611e6e))) (q (ReplayFast.packedGroup 6 0x1aea194c10906511dbe11583db06920afc85a810e8ed702243cc46eb87260e1c09b46cfaf8a4b72366c5cd01fe591a365c71d2bf51b1e0a083588d3f0a541074333861e0cca34cd0151f7605a476f42e185c2097233ac40f203d192e0ce97528c6f45841aa462f87be5d4a30cc311110d181e31d92e28b8316249aa45bb9086592c44345b98c9a10722d6cbd122f630aa2b1c0710de64f9a2b0c8ab0ea9157e1cb93d48a970f9c90045479bf617746f34545a4da1ae22a0c6f506460c84af1453b822e046c5af44f78ed25f52258c5830a025e242d1449b88e21a0a24bc6a50e0e47a2249d40527f605549d34447a312110e4528439900e213c8c7443580d25a2a214c01f004e04d2213c027005657449a4848887ef037c05243f587c20fc46c640ab815614fc82e43f3849e59c21bbc10529d10dce1c9825307fe59b21b7c1530e56439c6ea436d8ed246421b5c3d910490d86975919a86bf012c864435b81be0d4602580a0869b1cfc9f442298b22163c11442f38e0259fc37c40478e4e095c8c6966d02a6579c37b86eb0dea172c2e696850ab6129c063968f05b601e4023827285db1c8c8c942ebacd23372173c6c10d7a30ba16bce110d8230c216ac5010d6d0b4614783d505790b0630f938685534cbc02a92c6850b08b4a734281a6065d9487b944484ab1d9417a86d484975c4cab6933308f2573a124d53722ba5392122c47d0d4108ee18b838902560d1210dc31707124d72102c58126ce51942ce812d024e129cb3c959483e738ec35f8c24808f0144023819083bb0c5c1c4967083a7128ca2441cd87b608ac83b41c58052008409941898bea06220d0c5e915c506262ef85eb1c4905fe0bf8ae50ba62bba0bfc5e9278105f69ac975b0d65058ea29980c82bb1604a7c41498c3a043a09fc2a90fca0cba087c7012e1d042e237976a81e311d44eb85a081cb0e74b8e40d98dda4d2a05cc5070d6502de14a8479258d02d61ab85af22d502b63dd81a080ef0a3c35c4075805a19a414a807080e704c4aae805a80e3140435c406d8e7e14cc8dc8536806f53c400b96b2805f08bca424017820206a200aca8b15820fac1f88a9c800b00147939847002a3caa002d8970009005600282c91e79001600a802f30c600bc0728071002a03c46bd8f351e46616c79980171e3e3a5401b8f27000a1e0c3d491ab0292443c41c85a70d0a469444240059e4600dc79380171e3e039474a816900e20054078806d005e616c79980c900de01d442480051e6243cc75786850b4e5c7c88c8884806f619c00b8f1f01ca3a540b480711e5601b400a80c9017a48843c1878b0fb21fb40398f2905d600dc79740738f161fb43c1882300e23cac0368015019243643428f3d3102227c20b8f2f2c821d2c3634071805e005405e98431e7901b6017834b00da3c9c05b80171e3e005406480e51d2a4e843ea406d802a039474a98611e6e0d6c07782f31e45016e18c948a805f02b400b8f1f005e073401780d90f161fb43c18827002e3c7c0e48f2100da01cc793807700e23cac05c805b06da0dd405a8f3302163c9408793b91e51043e00a80c930dd042e00a835b002e3c7c05d80b91cd6043c4f08f30816b00541ad80171e3e074479c81c91e42039474a8e6b05aa4bccac2405b802a00bc06c87830fb2005c78f81c91e4201b40398f2700ee01c479580c9017a039474a80b927723ca4c33803783ee0a02017c06d00e63c9c03b80711e56005c78f80150192039474a805b233200bc0028037006a46ec7988f25069605f203bc0b90112021c10d8f2880e701b400b8f1f002a032405e80e51d2a02e403b8f2503ea05743c187d9235609141a58f2d021601cc79582811e5202d42148f231146021c10d40b581ca3a5403b8f2503ea005406480bd00da05743c191ab048a0d2c08587d900e63cac1408f29048e005c78f80b527123f640e48f208217005c78f80771e4a07d40ae878323560914796806d002a03240728e9500b605a409f8f2310c610a4085415d80ee3c940728e95006a005c00a80c9274201ba03bc01701ca3a549d0807682170224043800f1e523c841a8824480ef005406480731e56042c20b8787002a03240728e9500de03640018076821701cc795806d002e3c7c00a80e51d2a02d403b81c31e460d6c06c87830f1a46ac420810b1e6646d479e410b802a005c78f81c31e460d6c0e88f3903923c8405f80bb01ca3a5405c8e6b25e6042c0ae85611e61057602a8449005a07cc88882470b7e1a1493e410b802a005c78f81c31e460d6c07284d91d29036600a80171e3e070c791835b0192039494a8e9480ef01cc79580171e3e005406480bf01ca3a5402d886323ae4664826878323ea001c2d38077048e12d4248868509623cca05ac0171e3e005406480e51d2a022404380b11e523c841a887d480e701b400b8f1f002a03240728e9501d63c8c0e187d51e5a0d2c21380710112021cc1a4071802e3c7c00a80eb1e46070c0778f370192039474a805b10c61e0c05a406d802e3c7c00a80c901ca3a5479781cf00da3cac0758f2302d2042cc3c806d802a03240728e9500b6005c78f8f2f039e03648eb91f50f5a218c3c18071017e01d479880731e4e0d3ca3b911f1d4e05740b1868500da004c055941b1e66169c93e407380e2005c78f8f2f039e039474a805b002a) (q (ReplayFast.packedGroup 6 0x1cbc97d904d07b616ec0fb803d0bea29ea826c3db0b7600f439792f0807b413401e4c9b8bd2326a799cca307ce46bc223403d83ee0f6c2dd803d1e5317a46244d05acf200b4334925a931b2ca435e8b208b77044c3a3936707b216ec01e81130e5e14ec2f48cdb156a5c14ae147c789e609fc95345bb931a18e4089803d0b761d1c9b3811f03be0f6c3e38d05235606743d3911e8f8f263408987c70e8e4d9c08f8117091a1d04b8294170d7a51fc5694c4187ce468a5a3c5e917252636089874726ce1f1c01e85e90bea2ce4b828a4a92531d14ab394010cb2572a3e3c72f0e8e044c9b386390b7617a42f88b6f1bae077c0ce97ab27861e9e79487719252107231fc72b0eb916ee3a383d507b600f4089936718825a242f48c5d2e0a3cca01ec5e90e8e0f5401e81130b764d9c5a645bb8e8e0f641ea83db007a16ec089863926ce26346ad81df007a0d2c1ed83d507b21d0431f86230c521f1c9e691268c7f1d1c1ec83d507b600f42dd834b0e8244b439187590c7e1dc4329886510423cac21047718aba1d048c645bb82262d1c62b811f26ce34ba01ec63907b200f41a581130e5e0f6c1ea874726ce570c2dd85e91b3e31b42fa819d156a1dc4c0487a722163ca61ef82ec8f4f0f6443e8da30d4a368417e808104aa08bcab397ce8ee3597c14145bb8bd22d7a141c629088d07de3a39784807f541c87686b2807b0f84188870b0226169c1ed874705324d9c165880721b65d4c14183110e160f8416588072ea603dc86d87f10e5e05c40d7980f007e0d5c3ff881d0836035c16182e90fd61e9c2f48b23024200f4a9b403f835e05c40ea80f701121fc4089805d027a5c8490d818d0f561e943bc8081007e4beca9b803d03ee08743b881210ce215fc2dd42cb87c20c4438587fd10360d541ab841d1e52106a141c41d27ae20740b388290ffe1eac1aa91db03f30b2c0fc8282a35f18a464d51ad900e1ffc3d78354a2c70c4445288a7100e1ffc1aa87af06ad03ee38583e106224f6419887ef0fe21fec8f6881b2b8a5d4c20e841b058a458c07d816b01ae473c0a3513398ca44cc5ab51ab823e34148d4c19d2f553f6642b8855101a22a47ec4e9d82d63a728d2c19d1c56047c65951a3883a483c9064feb84fe3faa8d0d4c330022e4c08b8ca2a33f075c7bb8ea0a33b0a2435b519ba66645ca8ccc155022145ce666925b026645ccb3c4d859b0a361c0ce951d264e36248c8c27f2ec9463eb4f9482a31b48fc36d51738892519279bc19d023e3cda8b8c7331b6d458603484ef29e9111e0ce8446a2bb43dcb5285cca1a359e48685133823e3582896d1271f0e31066208b31023e3322893cc6716b2047c6b1511f98aa2d1408f8d0ca2373e5492950c9843e08b40164f959f2a43245b550d18e5646b474850c987e22cca842d0851e6629ca4a2c9450d65421608b811918b906e60dc87c10f7a44fc8a49172a0db41b4bce8119022e3282836cae514aa047c542505d98ae47ec621504d82265c127ddd13f1f753fce10385309fd70b8c15c4fdd87ce3f66b6796c89f7760149038c768ee71c1c3b94fa187c25d4a7cac3e707c22d127b9c1df2d3504ee2c4813a9edf17a46a54ebd9fe63f747f58fa111063af27a3c39527a93d0e2f48e049e7b2ca40ef8c729e771d04a3f4f398e8e3a9a79bd70b0f0d3cd66b185e91af93cce7998b4d0236290a799c11f022e2a8a09dc13b0c213cc62f48ca29d4f162431d8ea71edd3cbe40d915e9e5b047c7734f2b85c61b52794d72101ae0b148e74eb58cd20a3435a45c988623ad228ec51d037d04ee2c4813b25ea1722793d0d912810d761ae840e9e4b06bcb4d4f21a1e6520a773c1df2e0d3abe2f48e3297d32fa477346399d5e18e41ed863b1e423c8e2188ee29e4348fcb654f1f8e821cca785c27f0d6d3b7ea1693391cf93abe3a3813b07aa4bd488387410d6a0ab436a4ea78e464bd42e54e958bea2a0273ec3e7146139ae6ae85e91ae91ebeba983b110521ebc8ec4c2f80d230bc21e4d7b834e185a617c6f50dee1f3c612d10f0d652b8e1f89200958358c438b8d289537573472a4a8b824e04b401649f78dfe559227ec4fd262127be1ea976890fb21f49f5436b8eda0daa39cc3a90e71279e30f961c93c305e489649a1871a10024c8c6612efd080e101975092ff032cbab496980ce25fa4a4c74b1e8523fe30d932c91471c8cbd0489f810a3d1a296c0e30a5922762ac864491370c8cb4348898a864772442c71b0d351e4e383879290fb5054b0448798c3a5a52431c7012d2d217e30e95be90b30c84abf48498ed254ea420d10f1d5e14d241fca9b04f520f606f930e906f183ca77482f80a245c2416c133026e014cab5482983925d8a411c1872e3110be027844b0a52121a0a6c10102991096212842f0e912056a2d908490274bbc7ca4811889246c2407c12f26cd1fb6207907c8fcf200c37791748fcb18ac3e943fd87460ff23edc3c52a2210f23ecc63d28691f5e2b787d589e249f427747d383be3e1a3e7c12d08ee16823e4c30b110d1eee18891508f6351343aa479f88ca16723cdc727094653aa3ccc19d07ce111a3c5c47b280110ee1ec876d08750b8617090d9078d1e1e08f81b88ef70e248c3812b22fd1dd66d3811f16d51aee063863d0d761cfcc4a46bb8c2a184497486ef0de6569ca6f87612712) (ReplayFast.packedGroup 6 0x3c7c01e86271ae2111c0ef899b06de07dc39c8aad125235f448287f70f8621840df91030be6146c6a392b31aa924a678f803d07aa189c1b7899b0e722ab40fb87c7120b0cc418588e18cc227da3e3c7f110364fb48b4462783ee00f431c8f1f088e077c313970711c1189e22381f70b335c2cbef4513a2b2456c7d0436f83ee00f431c8f1f088e0f541b787c6808315dc8b6931f0b32179c31385130cee010422247c7920a35842f58aac86df07dc01e86391e3e111c1ea89051ae235840ef8929103610743e38f3506de5972494c5770fe2210c19a859908ba19dca008d748f8f077c3e34905a40e1fdc3f887c3103650b40ce81df1ee6238672a92070fe2206c3e3d3ed083907de01e86391e3e111c1ed83d5023e077c0fb9133234a5eac3b893ed1c7116ee1f088051f41111e01e86390e82111c3998ba2888f1d0401e84470b761ccc4828929174e1af4a9d8b848b77469c01e84470b7623b452a873928ea2e4239cc7470e8a160442c88648b7717cc8d38b78888f1d041ec83d507b600f422385bb0e722c6c4708b1914820f840f0841d1032438cb819715165d1ce63a083d907aa00f42dd8747088e3c7c5ab8b4314aa0c3c1f085eb2bea5e145c845bb82c21d041ec83d5007a111c34285a70e722d5c5a183e110fa2ebc38891632e05111e3998b68841b160410642b98e461124b0284ac841b1674a3282b92ef500f62f88447041a00f431c85a707b61d1c3a2874105321f1c07d8b5f139a16ecbec92d725663fcc79985f52fe13fce59b86bd167d3ccea3284df0da516ee2c092070fe2206c4768b350b7645a47998a468b7723b41ef85810bea4d9c2ce85bb148d27362c092070fe2206c3fb88610f861d1c3a281df22be3dccbef81bf07be3fcc4e68cef0bea4d9c2ce85bb15913fce3a387412fb24acc88f8d190e563fca88fc6bd05da384a7f9ce511c1e1d7428d93f096bf111c01e820d0f8e481c3fb87c30c722d7cbef8ff296bf00f422387c70c7217a4106874116de2d7c2468b8c9fe71d042f492070fe2206c3fb88611716077c8af8f7329620f7c71682e31b0b1c8c3ae86230ca615749454b5fa40e1fc440d87f70f861af45af915f1ee65f7c1ef82ed1c592d7ea9d8b7c8f8f111c106803d0c720f643e392070bd21fbc3fc91ed113236147f98d9f16be36840ce951d264e46446d14d85a40e1fe444c87ef23da36145ad4ff3888e00f4106863907b61d1c96b936708ca4acc2e492070ff222643fb87c30fde45241ec911f0bea1af47f98a8b1565447e5b28db31b2a06748c581bd0c9a145c3004ff38d7a54746cb828d2ec92c8e2e48b229e675194bbd88650b3a112442c969e9e43020491a47c78c720f64223820d007a1d1c3e385812fb253d42fa8ab126ce049c0969333007e16723e3c5e91b3e481c3fb87c30fde47b48a485e916be06748c593270f8e357e326860099373c84be34c5d82a60e4c9ba420d87aa111c01e8741041a31742f48b4d03be17d45518c9b19923caca594c9b98ba0f5410685e9169a5a2439787411936357c7998e6b891a39aa799c7070d4a52a417186bd0f1e352a64dc15307aa0834b448c8fa1ce497262ec20d07aa0f642f48d2e85731124b4f420d87aa0f643a3820d057121962c0936728ca2a2c224859c857317c469592b32fb234b435e8d32841b0f543a3820d0be22d2495997d916961af45a9420d85fa1d1c9b383d507b617d42f88c5d024e17242c0859d00a6077c223803d0e8a21948af881b103a1efc3f88891037e45641988335011a1b7c1088731057219cc1068cc52336350a106c5812fb21194a858a8b2ef60834a324c5d953e4accbec88b395421af4554486587be16043a3859d26ce0f54223803d07b61d142dd8865037e02344c6872311663126b468d48931b049c1ed83d50e8a5d1c4178a8b04160ae2459c74726ce16042ce812700a618e4959846515161d04b56828d0a8921963e0913f112245641988335198a1b7cbec87310ce6542a223c3db07aa1d1c22385e918ba17c462c92b32fb2316c35e8c60888f18e41ed8747088e219445985f1190122ce95997d9191e1af465748658c720f6c64d84479166263431c83db07b200f43a0886503be111c49cc5e918d9111e3a083d907b600f44c688b30c72219432681df12721d1c3a2858126ce167422383df0b76310c1f88c790e460f7c3a0875a8b7704b42c0872b28ca45cc22486f51fe62a2a223c5810e8e22cc2ce9367025a0f641ed8939131a06743a2844718f21c8c62485cd08922a2c10385bb188659e4aec45bb87b20f6c4c6819d007a1c2cba98809101622443e188550e6206f430085bb0a2e3cca624c13d02a64f746214865833a462c3de87c50f8645248f68865103e17a46248c6d223e188c314977b18f2310c391862f0eb9447e30086530be2143cb0c4f33a56631aa624cf73083a10841ef83e11892188c8264c4998925dec9e68c549893312431f8f32a09b0b8c91d86529167263431c83db07b200f41ea87410bea29cc45988b714fe29d40ce81df285a1ef43e287c32292219440f8f73083a108454383df07ca0f8c391875d0c46180432985f10a1e14f4a564b238b024d9c96b87cf08ca45cc5459679041259c24c6c3db0e8e17c42f48b1f16464accbec898c8b770f6c1ec8c690d561aa4639802f18e900f60fb83db0b76)))) (q (q (ReplayFast.packedGroup 6 0x27b23e8c14114151e1e1918c5c8d2f1c8cb9287650da61b5492b87588d2b5c2417641b38e7a1b520d8c695036606c47c44695800a06bc7ac45bd8e7a1b4a254c76d0da9081e2f4967c82bf18a4727410984d21a5410382570092138434a8207246e12a40af81092eaa5612254c4e10d2a081c224804904c6018c254878723c63cca103c4e1009248dc224963d095a17142de80c5017e020c0a9820704b91a56270844904ce58b434a84e11e3e099c02492370892098c03186971e761e1c06280bf0ab612a412890df2b0a437c5458c2f031e167c79a87d103dd1e1e2248f3b0d2e48dc25585811e66049c103802c8d2b138402492370892098c04180bf223a12b4255869504a21e1c799cf3b28e63cca79fc03d057d3ceea4284889e6b1034a7184149e6752142434f1f89c2112412b82672c593b7e042808b1e9939ae37c860b8c161564b524d859c8a174c7184cd3833a4e7a24cc54d0931326e1ea83c696bf1cac2e694830dee0622591d0df0b4506269ca968282ff06240bf40cd819a3ebc0678f3e819b035c0668f40963b2a2c2d0477b8af6367a22bc4570ef521fe37c858f8b22163c016445788ae3eda3eec16d0fb9073e344887e8397072c0e481c3039e3f820e5cb1d0382072c7d94b1d9f4a3e72520c3d5051e0aea504c3db27e527de0d285910221278688396488197032c83349cda2363e545ac498d8cce19a45454929a2ba431c0a9866728461ad41e096de90f31bfc95d47e9a31e441a3c3c063008a5e323a2d0971412415a31fc543295918e6207843d1205189e23188788c1b169cad585df159d144e3b286d4888f56ac57785f31bc9107e30692eb2a9a167a1f2c5350fd214ca199c3331c2a0f8e3608c3686671afcc0142fb8d7e1af41c542438e825f520fbd7810c8105de14686692dc9052ea7c86f326c10106191925e807b0f543a387410532169c01e81f7083e189c78f804116ae2eac187814b17224d9c08992070fde1fc43fd91ed103605dc0f081e314aa27345a1871507c23e841ab9733083620a412191ce82ef044c90387f110361fdc430874129625c1c20e82e3175e0f7c6c2414b9e3e00f4020814b174e08bc78f803d0082052c9978ba682973c7c01e80410e821af42f38b8528fe2de2020c6391e3e00f4020814b091a393a0a5c03d0c723c7c020814b1bda1d0435e947f1c21052e2f3814a808301040a58595007a3c7c1ea819d02ee179c6a341779e3e00f41ea8f3b1aaa1af47354041883e052c08f85950c4e077c01e86391e3e0f543a087870f821ef43e1913f108a452440f9159083a0f7c0bb916d27b6188c0208cd30c7e3cd2020c041066505deb888d708297189c0ef803d0c723c7c20f83d502ee38ac6b0819d120a052a15cc70d035b18a43aa414b87aa18e401e8f1f15ca0f643138d61035a0e4c0d581530696107c2d382990ee23f7c7d183e507c607bc0a580c905f61ea48e38ff8835b16ec68541778c4e00f431c8f1f083e07dc1ed83d50e8e1d044c68745035a05dcbec93672566044c15c819d0a265e6c69042b99c9e1af470841ad861e045c48295f507c234720bbc1df02ee067468e936707c2044ca2c41778b02077c9b381131dbe144c6948a9919ea1c8c093859d035a0ae42e6817713c2111a3a2c98d0c4e00f431c8f1f083e07dc1ed87470e8a24a44fb8a4115ea5e142cc4a41920a17cc6f649f78e8a1d1c1ed81f712521cac9b392d708ee04ccb2b8155193524a61c98928931b0f5478f803d0e8e263455689f70be6351a4fbd7d92566266e6ba86bd1aa926361ea8f1f007a160420f81f70e8e1d042ce898d061a334c799820c931b1d1c9b381130b0216741ea8f1f007a266c31381df083e07dc3a089cd0662334c3fb955129661f0c6be82e3037e1c8c046898c939b16041068f330b3924a6591820c8c6f18dc20e4905822e1662313c6270c720f643a0803d22e1189e2468f1f007a0f643138da50b021d1c2ce803d1e3e0f646de86bd1b321d044dd863905fa1b642b2856d21da1adc14480c68c4f1d04399862690bb067479b97110c9a581c3f746278b2a107c01e863907b60f643a0829921fa2da40ce836f14620f7c42e872b0c4d21761ec803d053243f420f8b69033a16541ed836f14620f7c31c83d50e8259ccc0487230c4f189c8b68fbb10a11f1e0ef8781833a16ea3aec19d1f41107e78f841e8e7331c458e819d18ad111e7f184c71d71107e01e83db0e8218e41ec8c7707aa319459681df196606742238cb30e7210e440d885d209a107a39cc3df07ce0bb4660444787b60f643118741007a18e4659862919821c8c3ae83df165a31dc0ef939907b60f546328b2d033a201c42783b3076a1b8c13f860309e61ada0fbc03d0c720f6c78f81f71966111c311862921823302223c3db007a3c7c1ea81f718ca111c31c8cb3033a0f6463b81df0f02319463b83df07ce4fac66046278c46596c3ae8dc486df202c3e188550f0e19348b641f787b200f478f829903ee43f422386391b6e06741b78dc52eca4c0c13f84f3264e452c9a2436f87b200f478f829903ee43f422386391b6e0674393874127d60f7c518880b0eb24c0c31184f3266107de01e8f1f088e1c9c1ea874703ee0dbc2c086271336077c39c8cd32aa24564a598d7d0fee0b8c3e387c3155a06fc9b3808d131a167239cc63907aa) (q (ReplayFast.packedGroup 6 0x1aea49fc50105aa518c4ad86ed05be464a497c91b2f4e376248dd46f0d7a17a46e841e98036031405f81e8922f1d943ef87590dde1bb4392861327121ad2488c6c1180923b60eb811728b1236e974861491af0f6c5f543b1a8ba0ec2469d17b19e121362b683091099233eb448d46919b1afc5db48cb8de21bd418d9193227a1ad2464c6bf161123166f988bf8d7e302245acf331a85204e00d830110c62134891856d0aca148cb8488130d650ec645a8dd907621afc5ff48b5876222d245cc4f3260522d610386bf28dd0ec61d8876527a200f4456c8630e92006c451876505da0bf436c856d0a464e7435b486380361d9437386e905fa464c35a8edb0db20b7c91847e38eca043c3d1c76510a6148c36946a38cc21a8a3c9c30f0f251dbe12b89908da30b7c4ad86d124490ec6a2e83b0828b1adc0a286b487631f8c6e38dcb1a761cdc6e88dcd0aee373c3b78ce90e4a1c1c32b87650d7e2ff4a17875907be188c1d8830f039a31ea3c2c5130f461b4a1d8c87725aa20242798f0b07611dbe383865706221e121ccd48907321dba3f1c6bd0fc5214e00d87650da6144cc4a86b3256e204e37691928fc71b0460287d185fa144a3d1c01b0e4a50bc95b87588e6f5f2487b93028da31bbc30587588d3342fc85c85fb200d0efe00d865b0a021ae414a83bf2de2163a1dfc01b0a02196c35c829527ce179430683bf08fe11acbde407588fa01d230cc8f50c36160c30b85050dfe503414983c10d62191ca0384128c1b006c280913b1e1a0a4c35b45e5a7ce14041e186b68b930a3cabb8076888f1204a0c85a2886f0e7488b43b9a7d60ee4bb240758036121c9f381a500e910c637c8391803649b215ac12503d7006cb1b41e98a0a1aea0cfd3f10fbd059641b86b2828b199c86340cb8c1a111a034c12f26fd019e234894e80c7034c0a2402584b258e200dc0250e76006a011c2d30195006e0128305003600940338063074609ea00dc02300d2018c00d84ed11ae17ac45a8a00804707a43d185c90bd217d4465401b83d2019c0318023003609eca7b8165033e04cc15a41e9804a019c031839904f5067e0cf85f70bc223320cfc8c50bca27220b2c025138a0e8c2f795b68273186c9be40c39d9e05b47d740c18116021c7d44065861a1c441f594e5114a229c90f87f10ffe48241ab4025818204e4012972d0186234c2fa8a34804b009409c80c0804b0094032892f00c6030c03382fd04ee08ac0b285c90f450096012806900c613b423a8065018204e40b2c0c311ae17ac5004139a2ea0e7c218402580ca030c06080250e6e53dcadb945d073e515c4ee893f12ca1da4a9f8853139208443e840bba15a418434590a280cb0194061806900c602ec27685e90bea233c23a88ca8177030c2fa95b680cb04e4032819f01820e1ca8e888f0cae1c1c21b80bb004a0e4435e89c2817717bc4e240658d7a547444788670cae1a940f4845d0cf21afc108806500d2018c0b284ee80cb030c39b80bb00ca018c011801b127e07ac30c41e98e6e030c05d806500c6008c00d8437127e07a430cc8ed0266045c8cf443780d2018c2764391818200944b287012ad6253cbb5861f0ae61bdc19d8619002e1d244c287651205067e35286572a3a223c433845d0cf21af435f8211004a01a4031819f09de03041c388991042223c40380250e6e259448b83db05fa5e444788984833f059448b819f07b6539a0b2c8130ad2246a09cc0c300d2018cadb84ef0ad20592061c0c10726030401280c302720ea44ec41398182030c09c80c3004a259418687370e16019c031839104ee0844a9b87ef21c61fec28989dd07d643a405a86230fc627221c8c0c1018600944b297e7004a27441c886bf122e0bf438587370e62223c403897704220094478898507c2436c3be97ff2f450e46012806900ce1a9434e89d482730e7449f40c381820e7409c826b0a26030a09cc13901820e7434c83910e6e01a4031948109de5cec17186d1022610dc21880c30eb60f7c20d881b0fe24564513895690270bf4a4040c3886201a403280c31dc6173a09cc0bb00ca018c011801b102604e4b9c4813873a030234cc3a901810e461c880c1075217744bd4391a1fe019403189732e92188c0c6839112f610dc2f4896e886f04bc2e441658d7a2322060c16510261a64465873700d2019406085810b923a7c3f1948310c6236c31188b90fa622b2060c0c102ca1a6421b88d6902703042f4816511ae1a6687f94c0886f1774466416580ca018c0b1816102c907c637b834281834f3c39b80c10176019c032806321f2104c9f08391086e204c4f581f103c21a64c05834f1f61204e9f080bb00c6204a39bc7372e5a26da39bc8bf00ce018c13d82fd0e6e01a403387448e6f2444a7a873700d2018c35289b329321b044d2473793761da445f974b0e6d22fe4d489ad137e3d341ce89bb0bea22fa4d4d4f500d2018c2189175137645842768569134a1af44d984750bd226a27a6c7630e660ea41cf87a29e47518c3799354935b1d2c7a689ad2a7e26ec3f18f230bd217d44d488bf025e0ad27a6c62b072217744dd4f41852a0f32516c58321c124be4978a2c873704bc1cd86f70b3e3cee39f93709e6b28241994be59aa21b045f24f338d7e2f7278fcbdd0d8234ea786c565246130be23d861f1e1927b623a91450e7e) (ReplayFast.packedGroup 6 0x2786188870b23463e1c9eb86370d4a188c09e85af047e2ddc4f08b70884b16ec40784248a8f00fc6a48df516f636342a381df0b021af42dd8dd3032e06749f38dee958f33c486985f50d7a1afc5468ce9179651cc4fc89739d6a2a2a3d7c03f07ea5a4414e96892b824f44ae18c7d02c2169c3d781df12df17a45b747af86221c2c20e91a327ae18dc40d86a50ed7201c3d7429d807e4f0a0edc29d03b61daa46bc27f299d1c4e1f890e323da1c4c8b544e9828213a2389c6230e265d4a407cf870b76188c389c19711e916661f8819d0ce647ba212d5091bd10fd62128cd7084a0fd4695442598920f84b468cf68613464c20187650dfe187c18484250f390ee68608f6527d500fea2e803e828b0b7c0a2416585da464c3ef86f10dda05941e4403f807e37cc1dc88be86130c248a7439990f25e7a103c2ed0fbe4414a44403f807e081c1e88598840f00fc3b282070e261afc35e83990f4e5f9449f8c028f4f0dac1ec88791b950e6638986bf040e1bfc1cc97e50c3e17747f98c00873317e401f87130d7e1af410387650f4e0f644d0887911ae34ec67483990d4a067463d910b07be17742fa8fbb05da2b1a3d3cb0910262db23c9c6bf180d0e66180876507311c4e10386ff077230143608dcd0c3e3fcc1d843b9ae5e00fa0cfc3df28f900fe01f8df3033e166435f83d51811067e01f8df30eca081c6a3819f190e0c3c35f86bd1812374443c81e916f200f46f68de503ee15ec7c98df710a2195c389419f807e37cc35f86bd18121f8c6e8403f8eca081c01f819f1b0e418435f83d517d5067e01f859907aa1e4c35f8b09033e0ee4603419f83be1d9435287072a3a52a444b889905c6218441086d922be15741ef819e8f2700fc2cc87470762081c37f8ff28b331d941038879104a166408797e48b331d94103882510f237343608c05021f20dc391896e807f1d94103803f1b0e1afc8308beb007a222a01fc10f0eca081c4078599007e1e9cbf2403f8d7a25cc6e78ecd1f4a07a43b28879007a187c75a89f9151600fc7ce81f783ee430201fd51d0f2622642b988210b4600fc376919307be457a7d2c6bd1f4a186c75385dd1b913e960ef87652106372ca17819d1f493b363b286bd16da21e401e85dd16e1373e3b28d3b10f200f42ee8d3e92e71d9463d8879007a56ca46bc6bd0e6e373a2ccc10f040e1d946418599180a1b046e687a787ba21e22cccd430eca081c5ba81df076200f43d38825022616646f447a7840e4dfc6f4819d0f4d203e7668765040e2b2c4078a610d7a2b0c43c803d0195203e35f8aca821f1d94103810f1b0e1afc46b9060821f41344b99081040e043c35f97e50c3e203c2ee8c00821f04bc3b2810f2e52186c30f90838d7a372c69d87c719d1420682689731a86077c8408c05040e1b046e6861f101e0ec2840c207025e1d941ed88251bd20674b9485bb19e141361038ecd1596413482bc6bf14c141363b283db10f22592766c2071d9a17d46f9904d0e4622fc3b283d520ad418635e88791afd25be3b2896ea0af209443c896e9ed30b8c2894ecd9ed21d942fa8d8b1a8e415c64388ed07be50bc76650578bea37cc45f85f51be61d94103810f0c3e5e7a826c1610195401ea0786029ed305847b44ff38e461d9417687490a261d644d2934692e72dd435f86bd12e62db27f0c6bf18011b468c987590da205127ddc3a32f953ede14795289f5f16047a64fad930a167a7b4cb790bea291a7b3d5051be520b6968882c9ecb56a42064ecd9a8e362c1f08cf49d3702f40f7475f9d361d7a756c7210ec11466756851902da3eb228ccead1d9914367b485190a2214347b24519a10214647b34f699ed2423428a90828f770f840f094410f753ea63f88673065d3e961ef87709f4709e413a80e701053e762ee8de296470464a9e48ad88520d1a34ac8a30d290ec62ee8de0840f51741d882071bb24f44bd387650d7e22b45ff491b81c20292103d45d0eca0ec49e8946f12361afc45682068037006c5914b5f80362d7a43fc01b10fd163e00d858e8d2f006c34b41898036062222bc01b08ad2c7600d8b1c931b006c4c6486580362192682c01b1a0920be00d882e9f2b006c8644a8b80362a2a7c4c01b21a118e600d86388fb7006c3ed4f598036493a2a2c01b0a89081600d8204816f006c05b454180361502114c01b0451109e00d842686ef006c1bb4eb380363aca7a6c01b2c3d124e00d8492808f006c02342f380360bca34ac01b0d293cce00d91c29427006c5094e9180363a423cec01b0f393c3600d97be9e17006cb474ee380365ef2767c01b26653a7e00d94bc946b006cbb04a27803656ea500c01b230d092e00d824a93d7006cb5749dd80365b1a1fdc01b07f5276600d967e93ab006cb3c49d18036584221ec01b0879272600d95ac938b006cac949c3803653ea23cc01b08f126fe00d92429377006c9da49b780364e724d9c01b247d26b600d93149353006c98449a580364ada17bc01b05ed089600d8224818f006c063402d803600b24c2c01b21bd22b61ea88ac92f75e7c6f9496f851e25ba41bc765266a0a3c37a86ed0d6e449441b875892e71f8c584496f828a1d624b2c6bd1585046608f811914ed255e333950c925f0c641ce89fe8d770e4499a43b1a8ba0ec449781e980361d9428082d503d224fc144923f229e))) (q (ReplayFast.packedGroup 6 0x15a430f926308de51fc579d60f2b3214e2202c4050f0b1d943c24ad98bd2388a4ddcf5904ed1e6623b934289274dfc5b8956a880b2b6420284930bea2bf2249cad9080a4dcc6ed86a91bea35144dd85dd1c8d10163cc8ad92c521e646f891331a8a376c56c85810bea54144018ad7080a2a040e686c114d51016528858110062b5c395831f0e0e0cac20284930d8229ac1478c9b2a520f7c45591888927160431186290b962bcc30d92cc880b29440ef85812af20c7c8ae840520c242042498390a2bb1604abc872b063e4dd41be815504a641848408390a2b70bf447851338f322b64b148d450b0237c43cc8ad92266077c2fa950510062aa456b83e705062bcc360937f14d6044c0e69707150137c63cc8ad926e627862fa8aba92e71b045fa4799859a4dcc3cc8d45063e37c41c98ddb0d522b642ee8de10102448c70386c112e6309a3ccd15b0f3235146ed86a915b21774a1d8d671bc2077c1f389e10506329c71d95612e0d1e666a28ddb0d522b649b982cd13765dec6a1820d16ea188c30d87991bd1456e6a28ddb0d522b649b98d871376453a4b9c2fd14820a3c4b996652c1e1ae28a7c5dd1b5544ce2fa8a509a8b2b646a29626a25b57b41f24d4595b2351488dc5f5226535166a28ddb0d522b649b9911b2259452e1c881889a8b376c3548ad926e61cbc2fa8c7d1a8a44ce2f48ae0a25b17a46ec4d4587260204bca8d449be31bfc4dd977b28ca4ea4b4f4ddb95b2376c16693730bea2be42ee8e43137617c46f84ddb95b20b34397961a96ef583c2754ad99bb62ddc35282cd034217d42ee8aed25661af456c4ddb859a4dcc5bb8ddb22361a942ee85e91c46448c892c6bd1c11448e2b4911f88de4d0a88dc31f07260204bca872b02a626ecb8295e726ba093c830915726861274029848b06ee17946ea4ddb87262ddc040979526e635146ed82cd0d4a17747254ddba6e62ddc1c980812f2a351435282cd1bb61a9416685dd0bd235a471183e713c232a41878b99220b077c33987f29bb717746d649e1825e278423288349a8b02041c989bb2e0a48d4208821b0f0e5be44d491e726852dde16686a50d5637e45bb85f515992dde16686a50d562ddc18f85dd0bd2378c6ed872b0dfe5deca3292dd2d3d2dde16686ab0d4a351435586a5059a4dcc6c485dd1bc617a46ed820d2ef6186c3118b770f3237aa87fc28f07be326a1fcc3d107f2585a87ec47700f613aa86fc5e9183d17462c085d0a1a31aa472c50c992b61ada85cc5830c3642b66bd81010c2d3ea67d48380a14702fc322509788164182846c6ff0b061be2840c477210213c2841cdcb00593c2e37f89851e15420602285a0a0c3159c2b780c6a09b012c15f4ff3880a031a7d4c31706ca056407f83429387372c4e14c078262301a7d2c61f1eca167c2ce846915153d9630f8585130a2a2c23e85a48cc7199437986631516167a766c11703ae3e0a6ebcb4f0c622d426e7c69d0d36156cb8d4dcbaef2167a6e3c73f0da936362ee85f515e134ee1878211240528162c18a049a5715a436b42cd84ae0b324ddc58107260204a3297c10f9e48d4250849d005a3a6c4dd824f04f51ec6232802c808f0e4c02344938e56009c0aa849306fe188c1ef87b1083931260aa8b5e93c30e4c040896f04762784016812527ed301e094802c96e311945454b6f86465bea563d1ff2652484a12cc2592dad281637f955d24e92786040823b12de053c016489b91365a8a4bdc2572ba925ce379898d0f9e06440a7839092df093c1108278847708c411d48c993aa062245fc4a328c90e264c890af2ec908961ed83172e520e2411283408f5f0f54b9547a783be2dd23b5c58b1e99109627f806c87f70fec51343f5807e04ec6fd8df319ea351c14e8b7907ea1094221c3f12e0618a40ce844287eb04ec01f8dfb1be633d46a3829d16f237743b58c8707e20c441fa8ded007e37ec1f88ddd0ba637942c489f312f61fbc87197af22d51dae1f8831107ea37b43b6832b0f5e1db40a4979e884b37b41b588be87eb1c44b8186290aee2294867884f0cae52fc45c8df6853b04ec6a38cf51be600fc6fd8d8b16f2077c3e985bb0d7a18ac31481971ba237946f6858927cd067e1f897030c5222947c394512bf2201c0f191d121b504ee09d876d07ea0a74212876b033e25bc46487a68f5f1afc3d797e48f4f25cc3b686bf18061af43d3497387e20a0a4b7c3f11ece0a0c1cd8de919061c4c9bf87ef2add067e6a185f5153e0e6c62c86bf17ba0dac1ec8d41033e233e314830d2e0622847d488a491930dac389937f0fde044c35f97e522b21ebea2a8bb68ed704ec5ba972f1191109614e83f512de233c63e93d106220fc438585e90506375c21287fd111e22941ab83552a3a45ac09e823f1bb6188c8839793275656e2212c80723f65ddc35e819704fe158c6e3429d827600fc6fa84250539151e35f8c0a884b1bfc3b686bd0d7e374c605861f22410fd609d8cf12e5e5f8a09dc03f07ea1ebc5638547027610946c390d50bea160455886bd0d7e35fc5f59473129e11a44b94425884a27840ef83110e1610748d18f8727ae18dc40d86a50b5e17d43b549e186221c2c4f085f50bba19344508755140a1a9445291ad114d10965ba81df084904ee6a18d2b16921f4c2ee86290d7a188c69f8d411a76186c09d84692ad5) (q (ReplayFast.packedGroup 6 0x4b4637b8585180e0d1a94ccef7096e3be28eed1dd0896276240ac81507e9032e96880ca93b3276494c52d1ab564b420f8c1f10b414b8e321908b95d2424a82cc61f0a6d414e27f81ea9e271b046e84ee59dca1a24345908a9dcb414c34390589dc33c4c77086871dc94b862838620a5bf1b0460452dd87221ad296dc0530911148e29196d89e271a2478952c5a58a409a96ac029004204d295ad2b506912b0e3608ac2a4971ca49254fa9862e1ca47d44eefa5265252774d3af010604c41a44815902a3ba4a368eeea5a317cc2ed8aeea59f52aca4b5299980e0d0a774d299096e3ba2964c0c508294b162679020a2030d041a1805122014a4676789d524b513f618f84fd13a9430601f8c889b9f1c9412b8dcf21813c962fa92909cfb39f47929206a577049c0968ecea56f17a468352a984223c02953cf0108f65ed411c801aa54b16044a7523f907a065221bc233086d0fa632c923e85170f541458a8a82870fa40a18356a5470f847d081af2f454a867ac86d88ef758cc3bd529b87aa0a2a072c08101c91f5e05f87d6a52b0d7c15f428b864a0a2c1e6c01707994a462f48ab4a51b17a453d4a458e161cc444687fb06220f841ab816b2f4514ee522853b15694a1e95991b2a5071d9499147798ef20872591c7650db1046608c8b23163d49ee01f8dde893708cc24d527985b2097293bc1df2855497e92f81df286549c625784530b3949ae0c79412856b0c6415a515d8cb245724b7c38712dd04ee397813a95831c2456041fd83fa49aa012c665004917261ea85c8a4db1d94bd851618e4658126fac03f1be93b7e32e916093cf021c76f47db8b0a279a05ac70f016915f607e857c840b1bfc10243bd877a1f6a31fc2c90c7d02ae26180aa884f007c21344b18c3a12c2935c01f2ff949a6b6a9814a0cf0b4c8335267a4ae59f2930c25104f1497e5b281e114a149661ea9558a4af17c4b404b898bd217745c45255813a0a12927c5f7249d494e04d930a8917014c24552518dee161c2c289d10689493e2f08ab6a49b1cbc88d92478d7e3f0a922c3170e520e1c12b83810e020554b0589d0a3bb08c40298348a2af301c4e883488f331024063477b8ef636720f5c39d13b207aa21ac0810322490438091dd01d603b4bed827b0f324d0c94391572eaa10d4ac2524389461c9c2c086cd26d948f6128923ca4830e749b5523f8e4221fa0f5ca01004e07aa8f7c58123de1c9c251874723ce1b341a142b5873a0f4c15a96b2a47b0a2c107523b86220eda91cc19501fe064a91ac6ef2bb62612918cafd152a0fac55d522f934a1d62915c2c5225d48a634e869b2eb25912910c9850f3e04cc016846500351e7e2cf879f15152f263528bc8a43b17a464e521b89c65672907c099050946ce17e83db1ef6436411591b2a4170f54014801d144e0a1c0634bc997925dba901c3ab107d475638391d483430684352911aa0bb1ce482e51dd873a4772579c5692566187c2378af324c547ce2f48e36993f17a464f49f7864e27da665c5dd199547c623b846513b147be39384a30b021b349b351eb9b360f846ab51e78dee0c74b234d0d8bd234328efc5e92fdd4776040812f03de0652456c31b11590fee1e883faa3b7188c7c351d987464fba8ebd0610dad074e39381d284eb0f6c7bd822b05fa436415f827704ea0e74a1b51d58e121c2c68951d382a245728e8c0df0575471e85c937ea38b131477b42b3856645b27d7c6ff1f5d470e2c0861f00ce46ee5459366a36b17d454a5171a2e20ada759ceb30d35063e3c2818ea367548c13b51b19eb25a828d7c27d06c609da8d6c58d230d46ae2059734880b11b4202519f8c764bda8c7c65b265e4b1c464956d14261aca899c223005943d6ab68235005910ae18b812f2e4d108e211842a880b19642408f0a84972edc3608c7a831f463c0c7840504960074ab6898508ea467c0a790f5226616828cfd18f031e10142a0824b0052567c23a801d2ada26149a586ed233e4b5c30d8dd4a33702041c9827ca31f463c397919b02fd46963608e04a33f1a0c3da826f0cfa1a0c3da86ed2ded466e0c7840504962326014801d2ada1bf432d88c8a31f063c20280810726463c17e822f04f946466c786c117dd463e202818f0a82092c00e86fd2ada196c0c48a291bb7584c36085e90bba37f21c1c5e91bb5001e174800707061faa8c6cc8b0d822eea8c5c32f191a1b045de4d598bba35626edc5dd1c4d063e6ed818f080a55b439795c12b565bb4b758985005a461e3959700889b077c529418f880a55b41c99373089a5bb4b758a8b005a053c0c75173afda374a0c7c18f032201f40f74b5f96121b045b6444d880a1cbc6ed8b5f089a4f440a993532dba4574b4f84490cf944ce07f813300a244ca8b8d52f057545b629686d6a2671a0c33f84811d9d2d7e8998b5f2b55275e23d89d729f12d7e6ed84052ada5bc45af815522c700b4767916188d619f2899c72f080a44cc8b093d090bf217c3235161adda11ec617867d0cbe2a2a899c4051bb6054c5afc6fd22ba19f4235847f2ada44cc5af515d8cba1fa2899c83921e658b4369830705fa1cfc1f24df18ada15940634ddbab4a10126e6c0bf03dd24464888dcc9a8b30e43608e1696272e043608b12814b580c0524c1f983e1b047004c9b97ea1b046ca409394a22b5c0498a6a96e3) (ReplayFast.packedGroup 6 0x8cc33f86f50689138e1a2831b03e10b6603d83db07a63cec5fd82d90fd9082603d833f265e01ec27183db1e760f4c2078bfb041243bc0f69078841301ec859833f04f207c486c82090d69020eab69813010607c2273d2d525b5138e03d84e708520cfc34190b31e760f4c1ed912d03e23bac0f88683237e05fc3e687412286138ca419157afd641828a1c40f17f61d1c29c907d05b32fec16c512da5aa103c8df8bfb053a4b1425c97191819139e03d8131067e04a4859912d22861d0436996cb09c60bd483084e6a287440413c512d9f46440686c92dca16701ec880807b21660f6c1e98429217944061ed83d32eca42f4b6593b306360d1285ed7652d765b2a859c07b0e821d1c1e983db216247bc33097650da642bc91450b180f60f4c1ed8ea8a13749442cf44359e7604bc21a4ef5a84200b225cc4b91de9426684d84829deb42642638ef48973134c25c8ef6a13b42741f883eb1a59427666383e719b1426e4fc8488a0b75b1489650538f9a5c6429c4d318d8229b268bc6bd15f53326768930b204131f60628412983f11543594c118d121a1c82d4c0d981a426c84c84cd213d3036850909d21512a6e2b891bd00fa0652175cd1705d60fc4b348d30925f499c35f827b98fa17c4a3840e59bf237ec3528df480f709ec072807b13f20ad221bc25f0da90d268588349217a12fc859427b80f63f4c03d80e5056a0c64380843704f612742298a9a84f710dc03d808101ca0ad4015831909de13b42b3844b26060b847ac827a886f01ec072843722aa24bc488c735107e17b4199483f983e1af4401c6bf18191cd6bf289108693132c25c90c283d75edc15b40e583d601ec39a80e50692414c98182748e6b07ac115932c89d7199c359436dafde597c1f383eb19910d2611893bc83e309f493c827883d707ac03d81f1069208c4829984b0e690d261a4834102561bd41b641f180f607c44018221046228020f8c1eb0e0207c4275480386920d04092812b063600b2275c6670ed21acc970874883d707ac03d88030462088441f41eb900607c403d81eb010208c411087011402199c01486b313d6141c22884eb0c424b0413d90af0d6928fe119833283d7200c118822100f607ac41fd053147e1aca0f5cf3b100608cc118822103e2103c03d8bfb147e08cc2418ea91e760a7411887010d6620e40f585070a06188441f929904da1b5a51fc667140120fe2b892c1017a01f441f48ad8d7e588435e8b0b17be2f342218c10900701ec1a0831b1006020413e827905ea5aecbe8480386821bd403d83490cfe200c095836d0665200e79d867f0be20a721b6d0530d6507c603d812f228608841a186f523ba07c20b7cd7b22ad01ee8df816f100601ec1188f3b262d05be79d880300f608ac119816f248e22b20d0c6bf147d05be90d807b04563cec207836d0466200c0f68bfb02de09b483e81a10dae15a419942d985f60b620b7d80b22020ce40b7521b86da01ec11582212eca0a5c85793b32dde486c13d48ad802a0b6203dc80306da0d04456807b2569412e339904a85b3103c0f6933080f701ec37a86f104fa09e416c825d2bae57f40bf51f18d7e29b2401c36d263a088411891bf23e209b4986834304c64ce44c28802a6734c741b68221046246fc8f8826d261a0d0c09491570b0209b423293339b8e1672998d25f203d2f265f48bc92d394c3637b833903e2167c27294a6a3e347c41a18701180e261423292ff153613b2401c803180e1194ab5859d0e7e43ec094933107224c328f8c33923e207c2998c701180e199c34e9660a65b0bf4a92532983be2afa98ec36d06821bdc37a831b263a47768ee86b2a63b167439f931bafd64c6683086d2a13b12dc84e509b898212ec84d531786325acc98ac1350202240a988c6bd151d4c3687b86b2a61712f481152e983be2ac21b6c36d04565c74974943701ce0afa1b6d1bf06d94b162568839018a43221b6c36d2b813aa6bb286612d9a4c0a351d2d91d510db6351836d25d209b407486d69dd3541457d436d8d4608c411089d906da199c05c8ee886db46fc1b680ca884b11a421288789dd33cec0148319157917469628ed088b718a455c436d8d46088411889d90cce00a44c28f3b03da35ec77486b323ba140c228836d06861bc42e8436d8442199c359845109fe3cec119836d053a08c44c2870106724b9c22d80bd060e20fa22dc40f02c60054333845b2532140c2b84ee980521fd26bdc0290c36141c6bd4abd8352240a226c44d15791a8e1a086f10d461cd4ae046a386820d2488b831b180e42e409886f50de21acc28184ff21ee1a8c7ac930b017a3ba435a90af04e54c2e12e8fa28ba31fd432285d0a6131afc57d5307af522bea85cc50721714c163128e50a60313fc35c52ff88ca127427652f7ab7a184a978c6bd1c394bbe3608e18a117422c7e2cef3205605a47e252ed9e661aca54dc49f08aa5982534d5cd153618947264a3f94b628fc52e8a69088629ba974d3af010601141a452938cce1bcc8c383909e773cec9b2511da3c6172a78bd6770b9d3c26224911c9e0b17ec78b4eef9e12137426884d71e093aa69498ea91ddd4a669749299097a133c84f52e9a1363bd42619098a5cf19843b5d4bb0ed600b2091c83926b103d607a81232d513c2678484d309963c6a784cf0909b242f2972c0290911)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc5c1be8f3b26c6445c90a927888171c94205825306f94a6600e815526ea3e24208528790fe093caf5820ea4f30e048f7ceeb04e546d6234942120b246e498946918cae1a428a1d1b90a6544b67d081a121b535662f48d589ef718ec3918ea70e7e1d62522c387148a1cbc0b2833b9ef60e1c03987651e761c0489688790c3e0cec2d2859f08fa1bbc2c3898525ba464c148840ca25b34a437686b50d6642c63b285130da65aec01590ea9ef70e1c0398765104a0cec9bf4f678c363a9a522c38700e60e74397870102ca29140bf86d18eca1c8c93686d09a531d943684a45870e01cc397839d13375f5cae04425914620120b2c31907a601cc380876502ca10242129117044208c43699061133645544ec89570195266e03983d302ca10243b286d320c21c043a48df10c4249b49e8442580e60f4c3dd805b084a4fe4098839125ba1acc14a8c070a0620167ac85128f7709ac289442580e60f4c38087650e921e8c310926d24350a761e98131084a301a039d22d00e5024e35f8bd680e701ec1cf8f3b00e60e74049969d0bea0052049c07b073e01cc3dd80931ef609fc79d839d148a20144cd8d29153217cc2ef85eb053a34546858209250d34a63888f6721b5266e556899b0be6177c2f5829d1ad64acc6b048059afa2c0469481e1100a436a522cdbd19ca371469b87112eee203445597030eaa36dc3118f23115b1af46cc47bb81263dec13f807b073e3cec039839d0f7617d42f885e90bba0a7452290b11b1a22b457350b18bea1c147b388b321b64c448da4f67901a201c455881b0b721d52522c07b073a3cec7928ab7115b44b48d948238d7a34b23ddc2fd0be234ac14e456397ce29b43dd8c2a893f2bec6908d750f763912104c6612bad068613f81970ac5024e03d839f1e7601cc1ce81a1066608245fd840f014a024c35e86bf05f64b145318bdf148a2f32049c1ed24be3d542fa809284130ccc1048307ab820936aba91c6841322b424f41a180e63cec03d839f073a3d9c0d0861d0a02208c46d86230d7e08220d0c07b073e09340d08af31ece3cec1ce83069ecf093403d839d03422bcc92641a180e601ec1ce839f1ece068284dc1e123dd208e85892790b125eba0d0cf3b00e6103c03d839d073e0684b4e824d21360a7477493ad0d4e570406594732142131c25f8efd104642a20d0c07300f60e741cf81a11ecf14048e395c083433cec039807b073e0a741ce849f0bee0682126c07326063aa427d85692c065bbc0634073849a01ca774cd211cb636f45d38e4f157b18a43e9449f9ece17dc77442e7980e51ca0bec2e71c1d01ce916817d00f60e741cf8073067a0884118826b1b8e1b5c2b48fad253101ce0be805b2286127c79d807315794b1635e86bf17d9450e0be8f3b00f60e7c1ce83d30632016c8a19299a49a0cca8a1c56922864934183d24724f2393c3148e5a82fb48b403d817d04de41ac411805a82fb3cec03d839d07a60c648de839f060e0cf4110823104d6371c36b92992b82006c87686b702fa4ad61498df0a53308c44fb89d1072202e2183c49f07a6016c94c93f902624b741c890d9052a1acc13b8c0708a2140c18389f90ae23c3c39a529980f60e7c1ce95c0a4f3497c6908e5b1f0e36f2930c39121194966a538532a3df2afc0ec8b689f6b15a42378fb4a163497c6908e5b1b7a39143158f86893f01ecbb2829323de42c424f4209841229b290dc39d02fd42c613591d6893f47bc03d9765052a016c90d90b1180e127c34e826909d9486e8f7807b073a1984aeb839f02fd47be03d839f073a4c0c33096c104ca371cbb2829504c2570402d83d327f204c496889eb0b39479eb4d881b100e527c4a051dd8d86472234fc6231e450bbe35e8adc849b0c6479d822b051e23c4177925880e73cec03d839d07a60c648de807300b604e44fb846513a101ce2c180730c360c641e9807b073e3cec380833d02520e4437c872d25ae42c434f8295049a556255ec31907a604a455e51bdad62240a8a1d13b00a64c520a6c14d12053ece7d9817502d63ac27d9ced302da3eca896c7270946479c4705101aa2a367a85ec36d05d6175cb4e50b188ca301a84ccefd02d23f2a83cc8390d65256e887930284132c545eb8bf9187e075c7c3407da652295203dc07b0e8201f4104895b0daa0c1c79d84e3067e41e225cc3070da6159c25c507983de4daa271c08109c609e4092812b2201256e03d807d041202041ed83d3217a088493047edaeda1b4a25cc2f5137e3ccc35b407da37e3cec03d83d307b641e44ad87ed17f60a7403e8209081e1d04754909b181a08c484c82d9097130361a286f506360c744fc86b3005a13ec03c8f5904e6436435a495b80f60cfc997907900f60f6c49744858d7e499a03ec48500f61d041048c0d05b20d1418e90b100fa01e41e983db0fda3cec83c829d17f6120c207895a981b01ec1e983db090a1fb479d9079053a2fec241840f1d5244b2242c07b20f23cec10483d3081e0f6c19f812502561214241829d228601f47548bfb12b7426c6068571018a15444ad8544a28742c403d83db20f23cec1e9840f09060a745fd912d8972426e41c84eb258941e6104812f20f201ea16cc26d0da9082603d82090fda0b6484d8569268d426e03d874121f6426a859cf5904e5426eae0807b041241e63a3909a8fdb) (ReplayFast.packedGroup 6 0x1bd435a82891e7604ac3918336825704d40b7812b07023cec14b81cd04560f6c4ff86f103d60a2419bc40d23250c7669981df16a50a5eaf8837882df57c401b922d07023cd209ac371052e0c740b7813500960c6c19b82848637232c1b8429786e20e0450488ca82df0dc418e831b0dee0e0414b816f07b6232a14bd5f106e20e0414b8339066e4cb414b803706e20ce49978332852f00dc1b8831b0de20e04504829712820cca1b8c38121f200dc1c089ff06e10e0624f838089730a340f5449f870e46ca245d0eb0da50e7e2b18bd687030e7c1bcc03706e348b419943439b7a497c1a143478bd638c21a1ce4f174e35d43c08d20867f127c6de42e780b62afa15ac765128a1b6214bc297227a0314320876084371ad435b86670a11016e55683e1153100de02d8037039a1f8c0394165805a0ddc07f85ca80b700dc0e6807307b608ac02d876505fa4a5436c40b9af72012c168405b9e7600dc0e6807307b608ac02d83470de21bd48c993510d6900de9168a45006e21f4166807a808b3cec0bf93d1047615a4040934312de1f542318dcd2472444a01bca45008a088405c80372d660a7405c8a45008a08c41108165062e1c0415a8189060e4a4c12f8d2a806f02e401b8045046208841a18165062e2914380833f0312199c173814f8462088410d814f0269086e183825f04a6086a19fc0b9008a08c41108165148a0ad44c2850502524b4205cc165148a011405c8307006e58a435f86bd0bea298a183c23104420c5c380872b03120e04333815513a10ad601b8306817300dc022823104420d0c0b2818f062e291479d870104c60ad44c2833f07a65acc4ec812903da199c92d86f906f23f1405c92e2867f0114110834304620ad44c28165148a00dc0c783170e020cfc0c48667180e4b4219fd0af04c608c4110898525a23cec0f689850e0204a42a2834506e2190c84542b5808a097c0b28253006e08c411083170e5e1c040bf81890dae4184949414f8e020c5c0c486671e764a6201bc03702ca0114522823104420cfc15a8505029e2dbcb79837b0dda4d3c35a433f84620884129825f04360ad60928504843745fc6f8928a806f059402282310442291401b812f041f261496841dd9e76086c0ee84e304a600a415a8410806f01141188a45041e049401b833f056a0e4496e86b30526140c8d880c6867f059401b820f024a01141188221148a4b749d8913d06f63bacbca4037841e0494022833f02ca122c1188391056a094c1108317148a1c0405c92dd0d6650841ba80370791122e022820f024a08c485792dc841f0594522917f0e82083c3978910841f12e436a40458686059418b8a450e024d8c83b848b041e01143958429026204a48da8d0488531cac88b907726c610a493c84e704a61adc9a3856d1e650116107848b02ca41dc3a08a4526c60114098812916e21414275c24f1f450c1e397817e841f05945229363062e083c183813102520e4492d430782ca083c395848b20ee291488b9363068610a496a84e724f218143978253268e4184183420f8916059483b8747148a4d8c1a18317008a04c409483910f0a083c3508507005613aa283d78b0dde141a350c24f0d41083e9b1812902620e4418b91171e76160c6bd8c07049e083c14888048f0b05945229363008a04a40988f3b0686122c1c8831720ee1d0488b8f790f0a093c402c411236d1e160b28a4526c601140948131072241dc3a386a1930a141e01694ff0d6509e6b108d44808b122c0b28a45222e4d8c1a18f3b0852139c283801d008a09e412986b508224b6a302d34721d61ada283c165148a4d8c18b848b026a03fc88b842909ce0d0c79d86b50dda5b9cb7183808917059483b8a4526c61cbc097812509c6122c9a3856927a114164fc802c89c708ec18b870103ba093c8a5448b8686291488b87011e76059418b936320ee1d1c11d812f024a138c282802b0cd2122c275d0eb0d65122e359848b21ee13aa282ca45222e05949b1823b025e049427392dc89d755ec39793d089cf42bc89e96bb23de0dea271c391250e1bbc85685070a0a00b4127820f052210441bd8eeb21650d1601685070a8902e61c880b900590d0e3c2816486831d948c987590da6269428941f18d7e2c2a0b2c72f02ca01cc3b281f10da608c41108a450e020d041a28985068621e454d833f0e460bb4350922521da1ada1a2ca4509c607c4039872f13360d0411080730e020d0e69484eb122d0d0603987650e020d0419f874906861ad435b86ed0c0a1d621a1c25527610d060398f3b11960d0c3a3880483e3138c0398f3b148a1c0488b88cb068a0d043a381f1026204a496e8391215e1acc27390b12fae3e8a273c13102520e4435992dd222e1d9485c8505180e0a447ac80c70db203a413941f1a5aa10a440289172fae139c82981f0922f1d949708d290db21bb4b5d86b4900b245c31e880489c701cc5228a0109c645540979251119628ec1a14a01884a01ca271ca450e5e280427193d094032914397816500e61d9436982210e02280454d8d2925c213ae37684eb21621ad254dc7650aca2a6c35a86ed0c821d6254dd13d0c821f7a500c93f1402141c2754a019e761d9436982310442274450081250e8e245c31e918124822a6a970cd2921d6612a3afc765218e1d7a96dc1592dcd4b4651d917ea4f3)) (q (ReplayFast.packedGroup 6 0x468c2108219019e025c1f687908c0f00dc35e8255265e25147a18607063e101c99589d08c0f251435e82550f0a25bc4f68f430e4a464c1ef85e91b1e352c47681df15a61dc42ee819d1bfa181c6ff49ed8bd2322a4b7c5e916f9251635e8255031e1e149978705241a223c35f87f1108625bc90688991042223c40387f1086a25144ec8e7d1edd27667b98c5a93a3604413c497b807e374a4b7c31f12f625ba4d2d32b230623c24bdc97b22b620fc4cdc11f066a19dca8d497ba2b61d824b7c78516ba2c2c99588f107be0b8c3be49459b1e31aca708d2c900b1afc9628805177110d690688991042223c3f88b5d16962c84909969b29b647fc06b91cc82b31d940ac438b8cc225ea0acc6ff104a34a2022c765006e311c0ac8cc7008a0c3c24b8cfe840f081c35a42558d7a4cbc21a86a50d560e2c488876504aa4c6401f49119c36374c10485dd1c190e2e35586a50f0a00dc997872f0e26244448d830d0d7e0e2c17e915b07ea158c11f913912531ff43f886732a6d246e6498c7b0bba082464649118d561a946cb8d7f04121f462ee8d908e2733fc67482090bba33ea21ac6bd006e1afc38987d1086a244438587311132208435f851305c60bf421081df161510d621a8f428fa31e145f687d11b35245e93681448e271e1401b86bd119624443858731111e1fc4a9b8899104222343fd90e3291a0c3435f8671110e1c4c1f590e929ca4da4b1a97a3059216cc06b91cf2e411c4e3c28b5d258a17a48ad8d8f1a5a427438982831b2524463c286bf19b22cdc5e681df05fa456c6638c410a26340a465cc6b188e2c840ef97a307be0fac64b82ed113717746464881988a314410485dd189510d63c2882d046210d2416cc971a06366c5c38d570e160c341f097a3221606bc8f048059cfa2f7a3f1c72128164c0c2ac875a8fab1efc0ec8117054f0a9c0df4785ae5e4cbc2fa85f10f0a5ecc3d1c30523b11e1699787348f031b045ea47618d7e1af45dc40e58e5e039435590d08ebf0e4c79046a18b0635ea282c6650a09190601491ac8c331bfc85346058b4e2b022c9c6672601019e2c2806681b303644f645598ab224a22c8c3eb23bd15f6b2492288ac700dcbc1452f80ba15f2283c03724e90f0e1e186188a0b0c9491e45038cb2474a275c0e11e19139e2fa8a6e89c7186c416937e893f0a3c4f79002893717745de4231af7208c405c801d02724cd437a81a926b512162fa8aa888af5c0c229c3df0f5d10d635f8c1888532efc3608c9088171cbc242440580421ed2201c91b1eea1b6a1dcc17d0d7e588a1cfc5e9107d0e7637e85832ad621642024387ab5e517a1c0c5dd1c110df67b3863b29bd0de62c08b1c86e317c469f434398be31bc7b98b24867f358c6518e2d29e62e4a0e9c25703a50cee1c6843a867316042369187090211b494843378bba17c46f3431b8b021cac0a98dd4863316049b38dcb038a461c0994317852a3b8a183ce052eee352a15ac5f1176d0a761ef929e852f17c4ad9427594c6045c5dc423b91024afa119c747057d08c6bdc804f05a108ae3938e9e84432f543608cfc841f2ddc98942078cce1d7c35b41dd9ac2174c6b541cd8bea5a9a0a2c7650e460bb419b81450eb105be05e82f105be45c415d852f0db1056637a86f127fa0cda0a7c1df0b7504d62bd95fe8263081c2019061291101ee5d381df1b7901ce5c885d3173500de01b807b07a60c6403983870e52095caa1917f20ee03fc11092452d46115c981407382de01ca03dc07b029e04d401b83170e4e0e1c12b954302aa4914098887d24f104c60988fae829f00dc09a807b062e0e1c3809363044208c4973407b80e601ec01b4135806e04d40a7816f00e61ca412b81cd062e550c394837d02b25d047d485910e8e4bda0b7c87d006d053e09a8037029e05bc039872904ae073611d8b6f1d6505be0a78135006e1c0439081cd062e095caa1924b16de05bc0a781cd026a00dc21a8dce829f04d401b870103ba01cc18b8729029d077601b8721026a1c040e68317029f095c0a741cd806e3cec1dc416f8cc24ab4a6c84530b25053e330889a826b00dc1c3807300f73cec9f58255081901163908661281639ac9814037806e45ec01b95f100e500de01b813507a641dc11882210e020c640228189070e01ec1c88667060e05547c4825f029337c436b4045826a0e1c03d8037039a0f4c83b822122fe0a740224135806e0f4c38080730eca01ec3d1874882530a3c1e64037806e01cc09a8129070e073403d81dd029e10a209ac129006e01cc1c3804500f504a601b8073039a01ec5798387026a04a4098812f0a0a08842754135806e01cc1c39363044208c4107403780f604d43b2803704560f6c4ff82fd02921bd415a82be81071d946f892a0806f04d401b807b062e102c3b28df10da500de500807b2fae4f4403d893f006e04d4097807b0eca30341108a9b0da500de79d8037026a1d94041833f0d7e05ba041c07b0466126cb78808280db3bd4036416f873e2fe209ac07b070e04d43b2947f04e904d63dd807b0e0204d43b2816f0c3a3ce43a4416f9e7600dc1c3839d265e0cec9238342826b0cec90d412baca21f5203dc381025604d48bd807a826b57c4095c037070204ac18c89ff147e445a095c381025601ec8bd8381025601ec0e6837882570c6c0e6838113fe) (q (ReplayFast.packedGroup 6 0x47635e811d0d4a1aac48d411d8d7a4dcc46540fb80a24a1409940cfa51e3afa04bc4f30bf9010601b932f01f6025c0cc80fb265e025c64880cf1c2e04743c28d950bd238041be8e0f0b021c9437f8c911702077c0be82311aa25c34482811315ae4db49b396dd2ef61cfcaa6844922c21f8c02084ad08ee3412067c11d031e1e14997809701f636545c081df0e0a483462094a9111e354418f80cf18261f5415182a515ae0e4c7ae83f72025047607d932f012e1e146ca8b8119fa047470b85e91c0205640ccc5dd1c0d056637f82ca823b17a470095510fa6044c314937f1c1d03ee01b811d0d8203ec0ac8199012e4cbc4e882312c4d06669978785012e063c18f914f241a226441089a5012e4cbc1b04159a65e025c07d811d0f0a063c8a7819904aa50ec0ac831b0e121cc444788072c4e0c741cf87250f0a46ac3ec9193040e0f7c7c2439f8e121cc444787f1240e044c4278f9326fe394218dc097265e359c72387250bd2077c8c98e2107be1f643b8819d1c7505669978785012e03ec08e818f229e06641cf83dd02b209e212ac097265e0c6a0ccd20d111a438c0cc831b04ea0c720cccb970a962d4a08ec037023a1b0407d8097265e09540cc823106c317746134199a65e025ca1d831d06360ab42ee962902c2066218ec5dd1acd0c6e2ee8ca6855b17746884275911e22643f88807104239f212ad32f012e03ecb13411d8f0a4cbc07d8097229d03ee01b825504ea4cbc15686ff0d8203ec395811d06fa12740bec74b13a234a208ec255055a09d499780970d8203ec08e817d04620c6c6bb81df063a5c3472885f506c22bf218ec113022e2bf4bbd841f0a610c6e118803d031e025c99787850e0a483444788990f7e1fc440388211cfa0c74a5482e3057e023499081bf090a065c089853082fb063c13c81df241a31048d1888f112e2f941ef87bf0fe2213c430831f063650b419881bf032e1b8c28b851b079217f432987472d8605f218dc31f022e3174bd9411d831e025c9978b13007a08c424e843481f71bfc3c280fb023a0b2e25c831a823b169c04b8785265e0b2c1188be9023a348c6bb88ed0331047611885a7012e4cbc2ac95870fa655443148113023a4dfc6b745598462025c9978ccf0bea0a0c54a83611a310b2e13c8bd52aa21f4c089862926fe05f207dc097265e16042d38785167e2c4c186803d046217d45a9891714a217c407d82cb17522dd44038f910f9e09fc0f544b98462245a18dc6970da109d604b8785265e3cf412a82ad0d822efc1188c610636063c13a849d8e5600f437f91ab11461d94a338759018e26cc15f86d92c065fda18dd32f012e08c463087851e7a2ca462785bb033a3a541b08cae828b49b434b8144855b4cbc04b8255055a0e7c01e831b243a12742f48e3323561d9445189b3018e0afc07186d8893b063c906888f11321fc440388211cfa12742f48d5c86374cbc04b831a893b0c7c4d2443596a62ea41f3870529b65e3c3be42ad855a058412a85a7012e4cbc360839f0636487495b85e922b635740ccc0fb023b04740ef830d0e160f840a793d70c6e1fcc0cc96a903ea1de43d5431b8bd22e32156d32f012e446a13acc411975095601b82ad04aa1e14997809716ca09d41188435031e0c6c1b0c231007a160430d937f2ad60d846e58127097227aa18dcce1063634ca21ac785265e025c12a827504620ab45b2843528ca5dec20f8531024e04b468285f1093a361a298d77b28ca16049b6937f00821124baf8d05260611dcb4f44359a6631cc670870b291a044c9bf831b9b6605142218dbe855b4cbc3c2809713c109d63c2932f012e25ca12ac785265e025c43441f18dfe160c42c8492812f00dc04b40cf83be0f54382920d234652a444783df05c61efca1f82bf032e544a04bc607019e09d435f8255063e1e1435e818f265e08c44e881f1258a025c0ef91a307be50f447094650a623054247823f0ee509d61188760819f033c3c286bd0c0e095413a84350ab20ab430d831b0e4a201439b87252356464c10383df04fe4a7c4038f2e8e6f1cdc8c98d5307be5e92402cd2d1b261cdc8c9819d1b2e0f7c518879da28e547218dcd9b1aae384c48285dd15ba0c6c70642ad8c0e1bfc12a8785100a22cc4a287250eca46aca3382070eb20ab4819879c928b1bfc01e94669167095430387d98e4a4cbc3b291930fb226cc36c9097049920163c286bd0c0e1bfc4028d5703be22cc70985dd2e1a5e1470648b38d7a355c3038255031e22cc38495691c1a0824be148b3861e55848f048059b36519c01e87d08ab31bfc5c387250eca464c3ac85f5149217745bf926d0ab2214a21ac3dd2c420566392815884eb1e1435e825518d62c8464b876503be50bc1ef841d103a224443e951d1925033e35f86070d7a09540c78785241a10d4447888d112e22643f8880721c621844108805019e09d43a3861b116639f46c9819d05fa5cc499348b38e0a34b44c4898b1a9e077ca54915f09ea440c1f787918be218fa13ac18f241a2264410888f109e201c3f8879104ea39f48c28d9302263e4c9b38d908f23063c13a9561230909d60c7920d111e1efc382932f1a5a077ca5482e304ea0fb62ee8d4c84eb00f415b82bf051a023443281bf022e22ca067c9d918d5025e90688991042223c3f887bf14c609d40eb8335037e) (ReplayFast.packedGroup 6 0x81a176c145008a218c165876528fe4352103c6572e7904d60a2811d008a06640be8863059607dc8ea8765040e1cc44478899026a20840ef842105c61e3c14b42cb8eca00f4176946702de1032103cc430e72315c38585dd0e6231bc44782ed100e18ba08ec17d028a01141a18307023a1abcada8731111a226487188210f5e0f7c103915f0efa0b8c478821112ee2cf45a282b91681081e0be8343059601140a28307023a1ebc1ef86af2b6a1cc444787f10636081c673431b9142568c314969316c64f9475a91c308b5081ebfa8976823b01140a2817d06860c1c165861f023a0c6c10381df06c21c2ca478977061a5e8c39881130ce20f8444788871ae6201c9b3857b06390d860ef8d1f19aa17740ce8771073e5c32103c0450c3e081c5a2431b9b72339c5b58d39291e067408985dd22164d9c175411d828a01142858705241a223c446889711321efc3f8880721c62184410831b0ea23ad41b08e7d023a077c99294a907d60fbc3a7865312be1e421b0c9cd114217742fa8629172a470c527431ba41a2234871888f0e0a011430f814506c20ef4a478977061a044c338831b110d0ef6906888f109e5a4c66f8cc311423e4c8c2839faf0a0baa1b0c9cd16c65c0c5994307a5fa1cc4446889921c62084183828f0b260d8463c8b2f03be54a4210843d05c602745204361851e164c1ea882106c20fdc08e81df2a520f7c21083cb05c60ef21b0cc7108ae310a183d2fd0e622264410888d21c6223c403830706c232d46338b2f0eba31521b0c3611ee65b4c08e42cb868605140be8045073e0a3c35785932b6a1cc4447888d1132438c41083fb05963434a4789770eea0844205c2d1134a027421e42cb828a56d4398889710c22234871888f0fe21efc022850b0596102c08e85e903be4c94a5483eb07de4404881896d0f2213d2205c88d21c617a45c5958116710b2e165862908a622821fdc1450d5e56d4147804507f632d463c8ca3165e32fc2bb95290cae1f221fdc28f0b260f5449c83f72a52495421e43f796325604593439f828a0d0c1cf83f71a1a1c2ca478731224e1dd444c83e122162d1c41094d287ef0514906889910420fdc1fd85b911410fee2f4836c87ef483444787f1028a0b2c2f4836d119e336a1cfc14506864bf4398888f100e0c1c1cf8cb518ce2cbc3e38c54873f05141a192fd0e62223c40383071132208444690e31e5216442dc90e886c3273458c9703164d0d0e0be804504aa14048e381450e5e011428093032b6a1cc444c8821111e201c0be8255070242f41a1836128c6228437997ae86871cbc85e834318ce31e48968c5486870d0c31588a08703140430e92f9070214d404d919d018d0e068ce8df086c30d84686948f225a449a1b0cda70ba636c219fc69f21d10c761758d6d0c962e72183d05d18f10bee14795588597367c66f89f316c505f6022817d2fae19ac2f8803e83d30bb44518409010506660f494630de61bb42f2919282fb01140cc861f02fa1afc5e28bd9040f523c089810b060d05f602281990c3e0514165873111322084447884f0fe2223433586bf040e0bec0be846f24c645e4279831d12ee0c3433886e4863b17f45e9417d828a1cc444c882105f62234022817d291e25dc18681130ce20c7217dcbb106c22c0a103c583040e4d54a3186230cce22845e3807580ea18320ccc2cb05f6102c0a282cb0e622264410888f0fe2011433586bf067e06641c0836113e6557c5f74381960e2c44581837d87d6233a1b0d55f17690cfe2b4861d0a02189c89d853507ca11ccb2080e1067e4a2c7718295144d0cfe5fd96ab11b50b2e382870b05950c76372831b8ae64a7217dc731111e1fc435f8c23162e2f144f98bd8828b5cbc0a242b5afae00fa0a2c1450d56011433582b50eda55f4a9d813a856b0ad42054145806e051215ad615008905160a286ff056a011430f949a828b0ad417d8045102601141808145051e29042c99393013a0fec2b29488828b01141ec876d06120514686870b028a1cc444787f1063634344f98b468637201c3f8966f067e084446b4309a67a454a17dc2b5008a05144098f30826b2c6c58c8b2716562c941888134856b0bec15a804506360c2437786ed0d664594290894e8637011430f814505961afc2738977291e084408987a3060f4d9c19b42b5808a0bec15a83090e461afc24d42b5828a0ad217dc145008a1afcc03884d0d2a584a165c6bf17b10ad635f8bc4855702742399272854b5cfc2fe42558a0201dc2e486f30bc9081e28092b308de217c47f4145806e05120ccc5e9179d05160a28199008a1db41ec887906024834447880728fe081c4bb8211299e23c413f97772d11081e39795c6833301143b683d910f21cbca3f92fa828b1afc022920d111e1fc43829615028a05f44bb830d22b219c444381130ae64a7492b417d8be22f2a0acc501238d0516b0a82b4808b19ac022411d83be468a022c0370082084435e9373023a011435286ab0e2654dc3f791ed028a17a42fa85dd2eca07fc13f887d0d56084417d866d0d5e0aac77d813b060e371c2b982090f3e2b520a2c041042254dc3f8881b1b2e2e0c1c0915f028a0fac4884045808208444bb804104221afc59b8cd9179a17a467c86ff02b233fcbb286af04fe011466394db1059056624b951d06160c3c44c8fb7198d)))) (q (q (ReplayFast.packedGroup 6 0x24811406ba58e4d64225932f128207fc02a865b1cf201ac4ea826280d74d642ab92c708964cbc4a081ff205a015432d866b205639e404a806b095656e41159469215d01ae96384df09c23b4403586d6812b436483c90f3202a12d481382d30d12150c36486ad10e621ea035d2c726b2112c997894103fe40b403580550cb640ac73c93b3087a0254811855704be405424a927d20f243cc74f84b5204e16fc2e280d50a8640a47d881d1311112569ac92c708964cbc02a894103fe00b432d8e792d821dac4428475247205fa131c557089600b4666910f2c1e5354394887f286102569ac902d265e4b1c33580098a9a40ac0048ed104c64054136901b255621ecc1884b50982409c074985c80131a1c26486ad0d0e15344388875104e1e3424a8009012a4054131825f1da2235480d46498e561c94324475da8e64c3a3acce1719fa0fac6ca4751aa024c120b8cf770ea2059c0b88eaa8ea33ddc74e8ea08e7300a422b47379dee12fc77c4713a072132476a46d9803a4b92368c5a10b4a1bbc39f91448d2f02f495e4655930a16820d8ce970362130c7ab464b9b162de45678ecd190d18f6778902920aa425484380d120cd18be013801d0479189e0c790e48c0f4cfc90a82ba836306c47f381b11e9e3dfa2dcc3d9085a16e22ddc1c5106916e68e8917084174444105449d8e5612721b8c32306e103c69a592bb01e11666ab696f122c50e769d886b4867355ac1ce83388b23196ca3144478b06186c32d908d0d42111c4ea45598cfa19fc02a81888a6f08f475f955a8a6337d43148de888ff2ea42988cba88d711ac23f89d48a63047c719451b93d614d228bc28f265654a41ef88ab240105161f38629028a06747ec44f9861e1c3c0ce857b1f26214442b8877101a1954ba141bfa28206fa275ce35023e2eaa273cc21023e2c5225cc58110b2219224fc19d1965127619196fe893713ec8644497838a1f6a242ca6d03b22c52239c9490ea905de190817688b71c948c9909705d9115e94e84870b410f2e19180ff0795114e18f932a886b443c4208536881b199c3f4436f833a0dbc51840239da63d5480b902f004640da105c20b03d5102618f840726550fee7f9920a82ef087c0bb43f78c3e450c82c43f38e4a59d469443cb84ae550a1dec05104790e7e318971686fb0c841f943718b1a46621b0c58b00590d0e2f88f9c863b4acc30f820c86371d946f886d8862f26143cf430785fa2902176c7650da50b4611e81ff24fd0ad6888802c84773bcc11d8f6a850717a4ae4420f8b0618f427c41f993f21ad414a802c833f17d4946417d8d7e2f820abc7cd041d05160ce93da82871db41ec8308803300dc00c413b833a4d1209ac4210c7e440a08ed0a10d1e417a022c61f1eca1e7a00cc0190d56011433582b5026a0064022811d0cc24c0c3579463027615a410486d705c6050c0a2815705061afc2ee8c2c82af56bca2885dd1959051635f85dd17a1050e0a2811d260604d4357813b04121afc2ee8bf082770514022866128c6006435596c1047e5fccbf1870b119a04ec2a3830d07d6077c31b413b96f60df45b9411d826a00643528145008a19ac08e813b0ad2050c0be819f02ae17a42ee8e372566392a0abc1570505067e65f8b2b157a32c20bec5690bd217d4684911f24d5050e2b4861d0a020954313913b0a6a0f9423980bd2c82038421e928b062e556209dc145003204d408e86a50d5601146428df919e60fac09d88cf1bd504ee12a8792823b1a9435580451b1215a4b7786bf17ee0f54147808305f6164c08e4135826a050c00c86ab0cd604ec0a280452fae15a40be819f0cc25d9410486d728c609fc17181f922de0a0c2ee8d6c850719ccaab41f98d7e07e414185dd1b610a0e2cc82078bba36a20fcc2fd17b5067e0a2804500321aac335813b2fae05f409a81430e5e2f240cf830d2209067ebeb86a51a6a370c2cc8db50a02498c2f48da28287006435586a5028622020bec1350032050c355866b0276051402289cd0d4a15a40be819f2eca082436b827f05c607e48b78b591bae51420fccb6b119e2d8a0cfcbad17422d540cf8b6682fb1a94280930324c617a45c741438d5619ac09d80452fae01140a286a50d5619ac09d81430ad205f428081f9040e082436b82e31996077c21086732d31081e3978bc91a4e33441418d1a83f3338c10485dd19b905f6352930324c617a46844143968208242ee8b3a826b0064355866b02760114beb8045028a006435586a50cd604ec44081350d5619ac09d81430d4a15a40be81f92eca082436b827f2b5e0b8c8b7945118cd07e63978bc9197e32c41418c6282fb31e462b844318e1050e35285012606498c64f4135965608242ee8b24823b0c9c7ca40f787aa0a3c168809d0136164c5138799015b13ec35b408387aa0a3c47882d10b2602745138c7d09d50066022817d023a1d9400c83d5051e127c35b840909f6020a00cc045028a04740cc817d10c60a6416581f723aa04d4398888f0fe2201c1768207061a45644bb81130432084c00c92a31ab21774085837080331cc444687fb29da223c40380ad0ce2221c07c857b0afe2d3c47b801921b65ccc3f081f8815b2d445ca90db1f425ccc0a181f901ee02b2103c045033207dc8ea87650e62223410394a905c61e3c869420796622cec59e8b410af6) (q (ReplayFast.packedGroup 6 0xa6e108873704fe0a6c61d832b0da21d1ca958737a6e637041f3841b10361fc44039207253e09fc39b8e190d7a250472b473786561b4430f84ea8e5b4dcc6e08f7317551b469b98dc107ce32f45d5822911563b9c08984eb26ce3924239863126fe394a31ec28705750d160d2834489b330ec26c86d10c7a275c70c41bf822e4f940ec81be8da34eb472b8e3518764bbc32d8a1d0bce37da348c84d0d29193e35e8e568c7b1b0461d4545806e32f226cc6bf1cad12a6b4e801917d11016b4e83a189b21cda1b3cb43023e342a0fec577023e0e82088c6f30dea0442050c6bd14f1015e01b8367075212a431e82652e460e5486c87692a7e09a413091750fae1b5c37680a100ae07f43274057826e015a050c52d080a028202bc7b509da015c01484510a8912a61b3839521b218f413287692a7e0ea4134803722ea1bb436b8567095213b423b869126fe43b435c46918266009c327d7eb04b912a687984b3038a1b421b3c63d04ca34ac01b84a906ce5e6465c463d8952098401b863d0ed254c2254c2e104ca144a170c03705c20d9c65d84a907260062254c03705c217d4543436784c24cba170c03704ca0984170932f031e193c01b932f0d4a1aa464186d70ad20102170c037095209941348261047e0b841c9836306ce1cb434885f514e91a4601b87050e622254436932f0696223487185f515021a4436286c30eea114c3bcc6bf14b11dd645b8a7318820f9c2a581e323823f2a396c03718ea2a0c3968775265e32da3bac03708a61afc5e0472d806e318c62083e72131193e00c8cb685c34cbc86c87050e6222343fd823f003231cc62797332272318418596cb0d6a19a417044a984ca12a231eccbd190e4cbc3538cb88c27063c00c44d989b2131c84f460f8bf2190a305c02d13aa58fa2fec4e7178501b601691f700d9170e15184208a830bcc9cc44998e220d54b2c916a87af0c341f595f487875d342a542f390861fc44cd42dd85ba0bca194c11703b25c3216ec2dd26e6360a16ec2dd1bc225041948de70eca0f0c16e8de10a9a4cba1e1c2dd1bc25174bdd83c318010ca616e8de1065234fcbdd8c0106f60f0e16e8de1258e1b046e4847b27a10dee9ac87692a6a1b542a88f5886530b746f0865b128209fcaa094dc85bb0b746f189cb138e19ac01f8de72bc20ca469f837b073a37943b483c3042e3cac56343c39802271c4e582dd1bc619ac01f8de72bc20ca469f837b073a13dc6f2439d87ce1a9462094db0d7e4394450877d01ae071ca8b437b9b061afcb978c0086530b74335803f1bce57846f183291bca1a9435f8c01051e456c17e8211148247a435e897706163724676932b013602b47f943298cd600fc6f383291b0645ec3b48ced07d613dc60082171e563f221b6c3df08a50ca61948de50df60c146e3940c8653006435f8a3918010bce01b8c7e85bb19849819765221e0b74a99940110fa43b42909383001200bc1e18ea885bb0a443308de1059a0fd499a8fe0852319844ad94c6845320843fc880d1cf9080664491ff1a91062e3f8884f065e47fc3718d410bfa3522052c731241a1c1c6fc402387aa0a3c95c40098ee6008c22c80a521ee431c28492c7265e01544a086d30dae4d1ca4e93b304da1db412f89c9141e3734135801703164b3c004863d14ae193c84840a58046029436b41cb81964d2c0bf410da1ea19fa052d32f014a4ecc4a040a5a65e029430487731cee1164a8f90f4819b1bb437a96e92dcd029632d867f019a1d040524073971201ca066c4590cb64b1c35a805513924eca052c6d300474b1c997844b0aa250c401180cd014a0434ab68a13258e4cbc02a86fd0cb627742b790610d6a5afc4b4871f0dde072c6e386128397196c9a5810706f60e4c0bf410da58e4cbc02a86fd0cb6150443f81ff0d6902962a8865b265e4b1ca18844b00aa043410080a5258e4cbc02a865b0395080611482f28397080421e81ca84031bf4111887e8397080419440a5a58e0434997865b00aa112c37e80a52cae44ca052d2c700461544a18810d0cb64cbc02a86fd0446284c2c780a50c261cfc4a086d513ee4eca086c0cd0ade196c963932f0aa2008c3b9810d0446137c34e86ef0aa250c450981cb0c261cfc8ab41cb820e41842e797eb0ed21cb2086cf2712d25d92066d32f0446196c963855128625f842c1802311ea186c4e140a58df244440868a128047154496394310046112c51a860f0d2e4b1c99780550cb65b2ca3489c90739008e51a8551258e50c4307932f00aa112c32d860b0ee61bf425a84df09ca4d2c2b790612d8a1ad416e97eb05224ffc149953f13ba1db450980a503de008c2e19654804703cc2d381cb00462f1c1b696670bd25ad2011cfb3004641cc77f8fcd07ae1f72011c023019a051c3d9911910621e249118ef71dfa3b8424c40cd9d623f1c7de80cd20cd1dce3b287df0da628d436a476b8e8e53123a8c16103b2294a389c303018d1a8e3a895011c8d1a1e2b386d289171d94245885282db05ac0b68edc8b7f4b6436945578d463bba2a6d3b30da9150e38984bb09aa3b5a255c1ff006e08f224ac76510a6098e28982ed01de15444df86b50dda056691791928127024c2c88d208127024c12a83811a2a174c0ac8d0a81ab22ac2a5409587461102035c88f109e0a92004d32f258e19ac816935900d6) (ReplayFast.packedGroup 6 0x1c1420b803701421afc9f1897714c22a7c546845307be193c4cc454386da107219dc543067514c609681270d4227549304505803a1e12206c66108191116019893e81db03b4b3b42598cca0962107c61d041d0df61c9837c87d3087c282414d8e8e05321e9c6fd07d10ec603f87d6874f045cac6418baf9a4d9a086d3812aad0296083804d014a196c8bd831f021a496c16e85dd0cb6275c6e8946925bd04360c5865b063e1bf49e893950219062e46493d0814b45ec9979373059a08441179359231e13cc16e82f1031e029444787f1031647fc2808f1e85e337ec6a38b791b16077c1e141fd9bf617a46ef41358bd234f2083c04d19ee2cd40838cc5265e4b1c108822f26b247fc5e586c10fe233a440d85211ee6459466b4107966a4cbc32d92c7042208bc22e8bcb0d8233a4019958b19de07f4675404d826a01346c38107074e376209ac10704f501360838dd9009a30141d88d431bea04d4678831f05e2142c01985311bd218f46f9818f0abe524444793570fe2210c42783d325a6320c7888549066a546c10a84448c7b04d4469455f831e4832298c3b11a8600cc2984135809a0ec46a181350a6200cc39a41359bea01346029451054600dcafc8c82820f2dd41d88d4305e200cc09a8cf1020e361c3e48df4826b04d48bd8df2826b0ec46a181071b0e37d44e789d30e0a063c906888d112e2264871886110420bc428580331bd213d4298875507de1e9c09a42f1809a1cd2083c04d0762350cabe8734809b0134b978d86809b157c1d88d43007e105c27b8df30d5e0a3c2ee82dd0faa0bec9ad80c505e218f435a8eb511e2013437986ed0cce1aec1a281072da11f561d88d430dea4cd23e4c5310fa5157e8bd83b11a860c7c6f990ff0f910ec63ea83b10ed21bec19583ad1bea2dd43ec8d8707ce08a447688ab1596157c67890e90fba0f7439a91530a61157e3b48df50abe152c16e47dd89ee0ec23ecc73b07630cac1d68df51be60fd40c793e3230a084408980411e22187c9b383b0874f174c2f582dd074e2b2a3eac03719051f260c78a391b0e37d43828b7503be26623e3c06d265d1e467f9845285f70f5417d416f914600f43b2919302de26cc18d478f86161be23b9d19323060c6a14ec94104fe0a743b9428787aa0bc414391708c7b0f54178863c8ef35f144ab465d84220102306c61f254d1796a93932e8b6339a474784bd1d150cee820903b097a3b72184c6bd15410c1601b80a0833f04143799418814302840cf830881430cec2d88305150a02849a68a80860b29e406c83048677179419d8a848bcb1f9c2d8c19f2b610cee05089d71501067e0cf8a770be254fc542419faa7e2a140508a81269a067a184ca7b0ba629f2182c6bd150102863bc8309150e0c140504309861229d43c885b111420cec3148a7e8b631a942d8433b861229d43c888a10c463c8c050430986760c2453f433b8032063c7e08a8706760f7ca5b430987b21db418480a08b631e3c541454d87f20062234d0a51f963bf47b685b121410f9601b8c8686cf5ae433f42d586ce314a149c65d0d0101d603a84dd098e428203ad1c51df901b62a689408067183401984690b0611ec237807480670954019861d0eca1db43b487410e7a00dc280930305aa3c8c14a87c705261f34924804f284a20cc1f2858f2bda17949f38ee3034a500c1e2844f00da501cb2792028f8f187428082d5256a14d23a2cee50e8915b60ef8bee806700cc16a456580ce420a019c5010ada1594019456d8f8e15962b2856d137e1b523e3c2550c3a48cc1f24497a386125a3d9cdc503be2eba049c0931a391e8e31d94088f3f15dc0354799809653f23c9d1ab06350c16289879322f60c1454247938f265174542479380322a042c882ed10a643b4963430590fa2a0c383818f0e622264410830514ea0b8c93b84208f230f7c1f583e714e2114c539478f8cc2177453e95d70be229da170d6e705c20e12396d77d0e5908f6015802104791e361f386268f130faca27477585365a743ba4785804e31223bad05120f914feb4e901e839307243ee44b790fa191201cc4b70a7e00e42da87b310624ac23a8c01d064e4d6c04f47378bf243b2396d0f70b8d1b462fc80168c9f4ba452345b1898e16c441d897e820b04dc09981050b39069e88b81a689d700dc64e44d9831e228208cc119158911363a8844c88e715cc30b9554853711cc26c829b2f7635e2239ce5708e6397435e864f1c3111ce5d584731c6a13649b98dc1053635e401b8cbd09d6102469289f3296a1fdc17187c314820234a66464f89b211cc71a8bab053635e49b98dc1051e095472986290fa6349418f952926b6215caf24473853635e426c83d50c9e4dcc3688e5d1b822eac0ef828f04aa1ebc72983df0c5210743e988191a4a438caa7947308e5193e70c864f09b208bc26c829b046235e2368c6d10dfe136414d8d792506187c08746d18dfe136414d8d790c364a0a2e1c7c10f8644fc40f85c3066918c644e86b68a8b0c7c62e44739c9218c4239429ba6e6370414d8d2507c200dc65e8bab03be053c2a2841c85370a6c1ef8037197a4dcc6e08bab03be10743b88545903606743f88e53240e044c9bf84ea85370a6cb9a8e5c85370a6c2a245978c5a165a14dc29b23fe1fc4368429ba6e637041f3829b253e201c368c81b0e59))) (q (ReplayFast.packedGroup 6 0x32496b873f0e660eac17e9131248651e406190b508c24364a6483ab03da43c436685cf0e46053420787750032497c5f4901e81874b5c39f93be81730bf401e92d725664db439f80c9012a490cab582b7057e4364776835106b602f413980c3087e02e4098841481871ccc1d5409585fa030c23281651d6a166c2c087cf005a0544a0e84650b021f3c95981650c363ad401681510b3602546e6943104360a3c35991072a9a04420b2c4650b021f3c959803d23760a3410f81ea812b00f437f933702ca4acc064873f012a20f421685b903ce290414486950829059650f84650b021f3c959803d0dfe20f40b293670866049c15d82bf03fe00b20b2c73f1f750526016843d2f0d04968ca92c9146e4c3c4db82ba8213015c09940c9806e0074190832301920424092802d08a251940994125803a1bd435941098192012c08440c981920494027936c824b0324084c03d0509032600e832101921952066c2fd22e1032600e832106461bd44f586b2803b032492d86670cd200f49b6801d02aa00b40278284803b03242c0936d24b61cac37f840d003a11dc21840c98e5600dc92d86690cce033417e803d0b021bfc54580c8819b055492d8581280a015c3958a230ab6030c06682db0e2503260e2882f209a04ca061c581266500760aa872b1446137c00e802702aa1cac1b08f590dad015e09281550e56288c270801d004e0d842c685cb096a0424080832300ae00dc09b86ff08de166c23a8ebf2dfa00f406180c90e924d6c3ab82b30c0d0326395815506465bf407985a7071a10041ff8ccd24ca031c35880c90b723b447ef81c91f61030e02b812502121cac0aa8a23006e04dc23a80271d7e137ca4481090e560c8c0aa858d00ae00dc09b859b0dfe009c2e586231d7e45ecb7e803d00fa0f7c0c788a114ae1d5c3a44057806e015c09281550e56288c270801d004e0d84084813708de0104061917b00f9030e1c6815506464dd417b91ae80af04940aa872b1446138426f81090202044c01b813708de11d402b838d2fb9015e0aa801d0e56009c1b080571eb246ba02bc6ff199a1cac0aa858d24ba00740138361144612d41918029070a4dd4066917b04a60bb402081ed00ae32e46de8e5b15f65c1c28c80c31aea0a8cbdc8c3680af0104bd48fb30a3205b406182c700ae5cdc10b821905d244bc3f58eb91d561eb41d7407da13601f2092c17502aa00743958a230c8248dc0a4826b024905260ba814902aa0c8c39596fc829300dc8b6872b00520074013816502aa288c2ad864102ea042409b8149067212da0a4c0271d7e5d3c01e82bb05be05220bac109006e04dc2cd8319079605d4877906a82eb00dc09b831902aa1cac5118029003a009c0b2855b04ae26ea0b6c16d02e904962c683232b0a1272084c02700522a2c08491370db20494a428640824b0074013846a82130c8caec88c902aa009c00e81090e56288c27080291516049475f97fb04c25f5c1c0837682130e4c0aa849d005200747c480270e56288c0b2855b021248e406380eb04f911ae37e846b0cf606221b0c4a114460d842e64605ac62181472646a1a5e6372ca7e859e8d23156c44941759d6e05d47dc45a58b4a071409b969f0b0244722d2c5a5026d1996787963d1ddd119e233974e8ca300dc654464f8be2013231ec583027210bc30b45a58b021b322b6c0550a0d15262b68b0c835f28c40d7920686ef06441bb8dd488cf009c7d286d886134dfc516873903510a4605f869480db00dc0508291155e01b40e08769228a1c7438f8aa5151218ac1868309153a005420795f928a23e1c24c90ab04220b8c328823f0bb6174c88682772152046455184e52ad50c2639d81c0852351740e0406d852201b4554429183821da4399830905220462184c1c108ce1f9c18444679546119c2e98aa48523070425a86a705222aaa233d53f038101b699781c10ed201b21d5c037075507060e082c3155a152455485a508ce063c327446788ce04642f88aac88cf18f42a48aa90b4a1bf41618aaf0cb64d3496383671546119c3cf8aa713ba193e3e393590eda103c004463d85862abc9068aac8b4b15245548aad0cb6169450e81190d522aac0178ea88b4b1524554865b0b4a2a8c1618aaf155a48343cf9463154d16962a4815d1551152601b82c3155e2ab42a4920d111e028452182f315460c2495985f102310b0e0e082c315521afc52e803d0e461af4550816f10c6519a2a4c6a50d562aac104811885872ab401b80a105864cbc1088891227e072c1978a8909171b7c182c18f0e610b0e55682c313ae5a9a161c2c3038200dc37e8723258e5d1c936848a858720740e0872323560b0c348877315390b0e550932f0d8208bc52e41cba27e17920e0caa50bba2ab2082c1050b49046608c804d0cb651a453081c1039657040ae8ac2838304641bd804c8233415c08c972f1561046601b90570a920c14567866b007e2b4414c81c1153e259456883d5051e105c1608033023204dc564864f03da18a43188f8a8383028446388c3061e0f9c56391ff29ba51ec3f987ef04fe0b0c0e080d721c65d9456691dd276d15261828acf006e028410b84f714c10c1631e8549060a19ac01f8ad1241a226441082110d7e29848ad8a9f1882484cbff94da8c7b1cbc335818f0d4a0fd456686af20ad1526335803f15a2) (q (ReplayFast.packedGroup 6 0x215c3e2808512a6241a0b2d06302490536088873b029a23645108087011602141cd895902ca28f448381670376401c3de857b229247b450a860120c61c8c31195a71339059e088873b1442021c04581d51abe1cec0b28a3d029a23641cd895910ae203483183fd13390596088873b029a23641cd89591442021c0458085268a215c42a87c5101a22a4831899d120e06f408983f912fa5c0c1ef87af12621afc3608a2f185e27c20a6c03702221cec5108959010a053451e8907037e3f044be414d810e022c9a288570f8a0e9c4834131a6be418a088c73b0222241a097c6bd13e104460888125806e2562088c11112621b0435f89f1145e585496389db08f6179c501411182220dac5014111810e02144a987bd23da418c4ce803313e21af4bdd8a2e82070a3c35b40e9806e31b203ac6bd1b2101569b380ca80770ffc0634031a64a238a011c0a1240e01b2010c0a5190d005e0648021002e008c05c803b2302060c0f68185259e01d2011c0b90042005c0898099019207b4097956b006203a200bc021022602640648017075604bc011956b00aa03a677492f101d218a4b2d8ba31a3a554465940e9af3622b40818f8680ab02e406480318032193a00bc017004702e40109571089e55cc35940178062008400b80b901921604088956b00aa03a4011807b02071af4077cb8503be3662011c5810b3a1cfcab5812f024e044c04c80b901921bfc00c80411d6a3cf410883350fde438c077850d0d2e0b640118a8b03263a942e286ce81df1d647078e172e0633f2074d0f71d4a05e42e791152cee0d2202ac04d00322de40ef8d8a8063008405c80c90062015403ac04d0d7a01d202ac0b92ae6408402a85510ae203a476884d52055015602a90268063005c7a98021017203248128031204e144403a805580aa12fc8114055a04e00ec265902080771124ab84031a04a005c7a98021013202e4064803d0062408c94b80ef2c8203a415f901f1da2014440890210a2a1d6400c84d31ba100c681280171ea6008404c80b9019200f414c848f0d2e0154209803b0062404c76897710205015624786970826407c02a971902f2040e0748f1680ab123c37f8ed100aa166c8108cc90a2a01d602680191ba10156960901b20560b1c264912e8043026405c80c90b024db49bf81030042173c02a8130804302e49b6974f26fe16040648017020606a42cf8099007a1fd40108dcd00aa535c2e386f1120604941fa8dcd017e06040b285230d65015663e8dcd089243dc2a9848700aa010481885c92d39008605c936d2e9e1604064801726fe040c3fa81a9251e02640a6818100ea112424389b3004101d601e85c70de2240c20783f5095201d20b2c40f036227341d0414da6da4dfc05c974f0b02032400b81030fea06a49478099007a04948c08e9b22124b0c01084570892171c96786f112060fd2092c0b926da5d3c9bf81a90132032401e8581036a065402484570892171c3788903024a273480f864d20f504c62e78f090b95040e9bf80990c8a156c0648c7d214602e49b6974f035259dc2c0859f0a4e00f4081848700aa012402086b30dea240c20283f48207113c35940e396f233d46c587d31bf5005e77680990172032401e80e30226012c1ad835106be5904081801723c6053408885d107ea0134940801907920f1c09881010562069a0a6d57102c611240a6401781c6040c1af8eed0172032400b9571085e113c22492cf00ee0fd200bc0c901c604bc081835b1dda064c093809906a2590405f835f009602e401e85810dfe55ac00b90a302ca171c105872d005a129c25686cf08aa01da0b2c6f10b8a0f2440a4103813203241a8964106be3bb405c803d075605ec081956b002e428c84483c91dde0fd2081c0c9075605ec1a880b92ae210bc22784490b9e160405c911500ee0932071ceed013202e4064803d0b02038c1d5937f26da040c233928f0a5a013cb2090a3005a06a422485c70de20f2478783f481c73bb405c80c901c648fc9b640e39dda07b40b2811101c60fd402696b30032192a071c5d11992038c94b416583da3bb4ba7928f0a5a013c01684490fea3a8c0a6d2cf023104c608c8d8b1bf633d41eb8c8682530eac0f6902b022301f400c925e8133032409486ff059600f434a82ff022202649d141118dfe03240948111006e1de2088c03d0d2a1d9c43c88251d6a0a4405c8509005a4d6408882ff02620afc0718b2282630bfc3dd87670882489c5914129807a1bfc094861f28cd04a637f87230b0208c488881290c364dbc4e1919e82530a3c05c803d0b0204a439f859f0b3a0f344a095710dea112c03b4129851e458410d4021807a0084a438378822300a4233837882071d749b640c3893e319205cd3732a7e025406483ab017211dc232847525661bfc06181ed24be040c936810f0595040e081843d05f602f4143410397d219d2061d2b32a7e030c08880b9012a03241d5847708ca1bfc0f6807d0206166c7c18129059604c2094c07d03da00f421e810f075646f47d881672f51040e04a80c9075600dc06180b9007a11dc37f93670e9204cc3b28103025204c6207853e8223030c05c8037007a025406483ab08ee119430d937f104a1d9427181ed026601f435081030c72240c29f40c38192006205cc03726da160404a80b900a204cc07f81c526e6) (ReplayFast.packedGroup 6 0xcc0bd41c58f7e03540dfd32511e506c60e281bf038a1afc0d880870f7e02140f541c5909e201c06a8087011602244fe89e9263e286c222803314664dec4cb41958d7a07140ca820a84331b04495420b810e1efc04286c1006e242c0f5c95311bd065628581c9042206520e4c041009d06563f887bf039200dc0f59537032907ae40380d50112254449a90db2f7624da0e4c1c9006e213c40380d5010e02244a881110dfa196c11c82272f76163c49b937b12ba0edc392878e8393071404388070f7e0214831895312025eec47341c5900e27f43608921006e251c83197bb131d06fe35f8920837b00dc49a40d5a6e60352092c8070f7e021c0429063024906ee027801912f254dc4a841b7a0fe25420bac84f100e021c0458111036e418c0ba41b7909e201c4c7906302210656043808511ca254c4b84193a65e05ee487884f0fe2021c0458211065e1b04371898b0c064d64280899482eb4c7c4ca4111810e022c0884131900e021c0448131126a48ec49b4131900e418c3f885e512c104be4c5860d131d04964a988e68223251c98f894c81ab23a40278087011204bc01b893b02620354a508983006626c409289ab0c3e0444489981113821afc2af89b5111e11ec32d87f122f201aa088c12f006e24ec044808701aa52844c180331362049408889aa81ab084409880371276013c0ba89b5042e244c166915b0a3e1e7406a4175825e013c2f4814b135504c6097804f003226d432d8a1d0be2268a097c04f02f6244c08885e91355044602785f10bba268c05c89ae809f013c0888195118200dc49d8131025e05d43e0913f27ca45ec4b14175809e04440ca88c1006e24ec0428131022e021c0de404f809e064c0ba81b1806e242a0bac1930262013c0978111010a0cac0ef8175116207b408b81bf121a0e5404380851ea63f7c3cc8f8282eb04c40278193264a1f0c40f81df025e0ea40ba890d27ea43e449941959fa604ba0c9c12f1fa600dc098812f03260284992917b0f8222ec89f86bf2a6e4e044684193806e04c409781d7032600c48bd87c3126a207c9fa945d12b9064e09881d7010e021408b81b70f821f0c89f881f066a0a8cae941798d7e0132098c13111ca05d68bd812e826300dc471813111e6013c46f8087011602240ba82a3294254dc47387ef22921afc98f86c1120223ec1df88ee82eb013c46f803711c60c340428089027e084410b932f120104c60dd812f0ed204c447d81110656013c46f882507ba00cc36088ee82630444474812f02ea24240c9917b11c9013e0ba804e824b021c04580852299035649d90631305013e098812f0222021c0458089009e23a448488fb268a18a40c9885711ca20844068195063e0a3c995863107be05e48b488ae809f0444098812f010e022c042803701aa28944e0895d264a077c3e087bd0f86401c89f9149024a207c2b985770af618041ea8a071432188c38e80c92b1e172c4c094d1037e4564a9b842111ba044c10882e326da054415f8449009e052206ac131006e021c045811103624c943de9149268a25343e1881f024a077c06a81c513f6047caa8854312e90716098812f0582279435e97bb143506c60988111010e022c042893b13624d1442b87c5101a254c1d39063135623044c1828f02ca269c35e89411369059675a8fa4826304bc3b4816502ea04c44cf83d5025e209450385d30e6628620bad45d025d04c60b283ad02ea242409888f30ba63dec47b413182ea00dc4719561026105d60ba8087010a02249928a170f7a47b483183b507be059409781b1036b00dc4ae41b1806e1d8c3d18935129657dc0d3c5df014105d60888087010a23a401b81b082cb04440b288e901aa04bc37d8087010a1da441291531356269c0ba89830d7a26d499782372a1e24ea0bac165022204bc37d80d50ed2454c4d397bb0d7a26d20b2c12f010e02240d393250f7a47b49bd8165038a1af40ba81b5132d05d606a812f010e02240d393250f7a47b49bd8769104a1f04422913f265e5eec11b8175131e4b1c365893708ba4214a8d41b58df606d20e2c6fb131606d6147876926464cd437a935b0c121ada0b2c0d502c9069e0da82552f76069a0ddc03711c506d64738195101a22ac2a588f7025e201c40d83e722d222bc3b493df025d03563a083db07aa00f40da817511ce065447b880d01a905d60978111010e022499287bd21c647b49bd8993240256242ef81752bee22f20dac12f0222021c474893b130626bc831880b101a1f0c45583a724022b8c46095f702e906c649d906310161f0c4a989ab2ac206f20d3c9010d7a23ba0cac111010e0224473937b11d10596097861d270d04be08889bd120e021c04593250f7a45240978a21242e4d143008a15147a188c3b28794825f241c08889bd264a1ef48f68165133a00cc0978a2f13e21ef48f68165133a5eec3608930825f241c08889bd264a1ef48f68165133a00cc097419387d6021c045934522ce5c0a0c1c90d0d8225aa0c0c6bf146505ee36089a682f30e5c837417592c60f9c4b04167a0223fc43479008829b14949c240e18d1e3d2a06ec0c70696021c044889f1fea26b406e80e106ca0d8c75e4125810e02248f68125136228949bd8994824b47b48a48087011602249a286032682267a088c73b024a022c04381110e7628840a68a03263e))))) (q (q (q (ReplayFast.packedGroup 6 0x604007804f0006223c00283050e12004435f8a0c8023003c0278003111e001418287070a3e1afc2f485f50be227f446888bf007d003e0278003111e001418287070a3e1c2400789230bd217d42f88921116222fc48c400f809e000c4478005060a1c1c28f876f009e000c4478005060a1c1c28f87090abe28640648a070bda0e2c4ef4005800a089c002804f0be217a44b3934d12e1001600188a51036035400290e9001b19349fa4005809e000c447870b0e62003428f951d0d52001424a8a32800b0014bdd8011001e12544994011892a06d2007d32f0422196c0428089061a04fc36082e30a26277c50e89f4801b035400286af10fa24cc0da86bf1466072c48487c12649001602780d5000a0034001888f133e206c7b4841b07be1d949f587c70a3e54744cb400d81aa0224006916f05c6003c28981b4801f022406a800d21b6202489f804f22de000c447870b0ffa5ccc053800f01660044a8e95392251004604480d5001a436c40481cb22de0b8c2898a32801b00dc49a8089010e5284108932f044d001600280d5009e000c452945f10361934b4d4005800603544b0881b2abe239a001c037000a000c027800d042200c400880390812157c182831f140e1c2400e8a188073003410880050022013c02080d5082e03dc0414011802200341088807009e4cbc00c81b6802300341088031000a000c403804f0abe0c14384801120c6267c4c78099132500464a380c9129500360068011000a1fc401c4011800a000c3f8804f0812157c18290dd12b90036001804f001a201c3f880d5010e0042006c00d060900e6bdd81ba8063022c043884f263e1654002800301aa105c02781c9024a00c40ba8a250abe020a018c595000a03dc0928174800b001401b803900621b040bd403984224cbc00281b10d7a0862018c0030fe2013c4859537065e122c486401180223e8483181bc802324dca9b8960801b201c3f8808701121b7c1db832f126d001600188070f7e013c0438089006e003435f8031000a04c418286dd0e061b7c0088447076e2652002c7bf000600dc027800d0d7e00c499782110fe2001401c851f0e0e54dc18289d7030500e63df8037000a003435f8031290a1e2c01c9400806303549928900801b035499288de800b00c406a400380061efc06a80370061000e403832b20c6000c002890f0d7e064c0db4005800a000c1958111100e012c108800d029606da006c111000600144039063009e00640648993001a11bc2f08986801b201c831861f109e1fc4043808b096245e4006404b8a16201c831804f0656165442787f110ce021c0458335065e54dc08986e10dc62584097818f036e19e422e84b1001b180c4ca40058006201c831832b13161b0448786bd091a06da001c111109e1fc4043808b037e000c006804b04220cd419781130dc604e400286c10c062792002c08701160012025c0030391003600181bf022200e4997800d0d7e1af448e403988ba013c19587f10422080ca9b8039001a11d40c19579009624642f0892280971efc06a86c1264a23ba01cc04f0fe20cbc370953710ce1afc33c818f1219003649586c113d1000e0df804f065604443f880850112000c1089537001a11f423d846f05a212ac113842f031e3d82006c1110fe2000c108833502261f6c19786e30c3e06fc2d181390b0e43d40064011909e021c04586028007044430f81bf0fe2000c23e868322f20044280800d909e021c045800c8023187c3f8847d22f2213c043808b20b2012c09c800d832a1afc002c6031249000e08880670fe204440e281bf112a21b40f580030c3e001414a8fac800707140028295005a2614186800d0162021c0458113020203fc19a93e701ba47e48dc809f0f9a465c05f80031fca03047628ffd02d2018a001c0ff02021bfc02780110006021c3588529265e595c113872b0e5219240c7960f0a3e082c0b3803901c2403c7d5900b1d9616d405540398dbe1b8401c869284170354043836906ea3f7c7ff84191ff100e6006808702ce3e7c7f68ebb1fde3f6c0b4803881c31a3c7618fe31f4e220c7fd40dd852a00b40808a8b0dfe035420b804f0e5e021c04289e71e921ac41d58f511e16595cabc851f06d2583c0708f44800b0c34002823701ba227c080820b005908de043808b01123fdc35c81010721037627d85290d06089c105802d0202027c1e780bd01b9089e11b804e800b187c00282270a52082c00d4237803225e2113c08b011241241968f8e800b02140448f5b065a0012105c0270cd207e20f5c11103d61bcc2c381f883d704443f8833102264a720e2c6f706160cc408987db048a10f20dfc0d50222226441087f1051e06fc2c9840b0c3e03541478211066a0cbc089830b26b64cac1ef841b05c6290451685a30a521ada0dfc7f10222013c0df804104225574197830b26b6069435d41bf809e19743f8811101aa013cbdd84170e5e005c427832f0dc6065435e85dd13c50656043808b0c06286a088c7bf01aa06fc0ca817b109e1efc043808b010a4c7c0f58125006e071408841eb810e1efc042803703d5049612a8037024a201c06a8087011224dc9bd8fa1076a257449a83df2e6907164a988fa82f706c499781c5010e021401b87bf02f607ae4a1895311dd05ee0458087109e4c7c3df80d5264a201c47188fb20c6) (q (ReplayFast.packedGroup 6 0x4f443b286ed22ae0bb20acca110571052e5e58b092abe302a05dc0e9017504fe2098a268273222c06495c2826f009444787f10bd259ba098c5e71c55041e0838c44823b04c4721848d023904c6098813f15da04e414d8025111e1fc401b8ca9026e35a49038117173104de08e8131027e2bb409c829b004a226441081371b5a114c1ef9168827f04c409c829b004a223c01b8ca917320bcc711912502720a6c8918342827345ec098d1250262392c00c829b0ec61bec09b8dad006e32a4689811d173204e430f93231ad20f844768fd315d904c66899125026204dc6d688ab1042557c5cc4131826e36b41f5833f2e0638f208ecc29027e30a4098814b15da30a401b8ca9026e36b48bd811d1a25052e6148fd3026304c414d413f8d7e390a09bc73b053604fc7218137269a0d0a09fc29b027e04de09b8e22827f194435f8c2907b200644d082f91c9604fc1fc8d68827f0064012888f100e063c35f8c290cd646149f181130d7a084470482b70c3e09fc15f8b99264e065c0ce810b0c7a38f209cce230272392c09b87190d7a1afc7048c290332464c41b8e3d07be0dbc6b4413983be047caa88d130d7e0bccb838c291036150c6b441378bd20a6a08ec30d026e0cbc19895392c0208440898e431c463c0408e413783c21fc440d85f527ea0a6ca2e8e4a826304744eb8ad8823b1b0470440e998220472057d0ab0c9a40d2017c1311b4202bc017803718da085c5f782fd01d2369400c91ab0d7a0c6c6c74131811200be0178da31b4e03a46d2813117de551c32d8137006e4cbcab682350cfa31b409c86a91b0211c43608d8e827308446cf865b241a25dc035919119b611ac3bd41378262551c9ac8501232104c617e80e91b4a04c4ae1848d1b4202bc00c8211233504c60748f251b4903a67e99175156a1c742ef8d9c815f02bc00c8da50d7e13dc5f740af815e45ec6d240af8cd6551c01286bd111e22346c787f121c602bc69791ff01d102be0178da33022114c0198da707be0ae46cf402faeca4c0c33091a71b4a00bc357829517de1afc6d086fd08b20d9c11580ae805f4c0c6d281311b425004b5e86d70a4200bc8c84131859a0062097c76502b1044616c867e81134d643b28262804b0c14383870901120094088887d15b10446044802530220c14383870308b656ac1a181f70a624dfa012c18f01120c1438387090e06483419b83831b1a392c0f88281004a3e92044c5f1084a022408883050e0e063c90681310bea04ba098c18f084a0444044815d019248340e99172825f2bfc0788df881130444064818f060a1c1c90685f1025e022461e86bf1cb104be2a3804c81131bfc2518259011214142c0906121021ec4b064111831e0c14383920d0e5e4f0c14191f302a6323a07bc17d1ab9011e37f91110ada0ef42d0401d803a08bc08880f6803b4dcc6d28037172204bc71c822f18420844650865b0d82380c2cc894104fe53746b080331c5618a43e9801d27a2571c0238640825f08bc61086c11452380a092c5212605044676f8a290eca21f42df87bb10fa0a6c289825f0e8903de61086c11c05000e001877681c3000c1ce40dd800618fa06cc0030a5d035600188888197000c1dd40c18006509a059c003105502c600187968157000c3d040a78006472204fcbb704024f8c5ee408b97d6302c5848f7317b9022612d869c810f07640ef8ab8810b1d2ca2e804e80c71254027405b983a1afc714404f80c6395402d8def010a036472887e7009d02160318e551c5a021457b86cb0ba63902042c0631caa38b42ec953f1c81018e0318c33010a1afc728408580c630cc02d8def258e11c4b5b406380c617a4716406380b637bc05c85dd1c81016e02d85f11caa1b2c2ed8e4080b717cc57b404f8d7a384a025c2651f1900c6147834526b500260048adb1a2e196c0188009809600244eb8afa8013002455f876d00961bfc30f912123e1012e0048abf2c2a570201cd40121da54ca004c00915b6345c32d800900632b6c360946914d900463b287c6801300240188b01009600dc050806d061e004457a8a55033a00e4171920480970f7cb9a805a8073004457a806d14aa067401b80a1082e1e4c173807d0ee100c6004806d00222bd401b80a1082e29540ce807d2f5500260188ae50c3e1bfc0088af5082e002453689d72611002635792830f5e0a6c58083df0012513415c403194aa004457a80370142105c2bb811f00622bec35f82f314da206c357829b0cae472c54c845307be0022018c5950cb6007650e95c0802300445808031058600cc0088b0115b600c4161801d15f65eec6984031803a2bec0088b01006e0284018937f0226481c3f791ed053900c60088b0115ca174c9368aee803b5ea400881991601004600881c100662b6c698801103825eec00881c100664c1a008c01114da007498480370142295411488ab082e5bac03e956d2dda152cb8397ab101e00b45778113032e0dc454c401d806e028420b801c802300dc050841700220076836807d2e0d004601b80a114aa08a4455841700fa152c4078aef01922a62007d32b051e0f7ca94856080132afc03e841c800b0cf409b859b0cf6014409986ff2cae001423a80ca800b11d423d86ff0e4e19041d5842300124d62001c04f0006223c00283050e0e147cad2800f009e000c44780050abe) (ReplayFast.packedGroup 6 0x557c3148b9f067e05d401b8b2880970fac354800d0096010410881df1f0e4fd440d881d10321efc3f887ff21c654dc3a986890d8a1b0c31b83532e660c542d781d10bea17a431480b3028e1eac3db81a3264250b404780f48097012caaf87d30bd2206431490e3067e38a2025d2b308de019cb1480810f69012606b81c7014d010e2a780ca807f17c4006400f8366010c007826704ca3982007c049009600fc39e87ed0092003c025800d0dfa1bec0268e7b05fa0a6c3558c34809b039c02186e90d6639a4021803f0096443c732800d0dfa1bfc26080a30116399a024d54b0dd200fc0258c248087012c01f8043221e1cf498187ec8087012c0068043098e3a3a021c04b09ba0032007c04b001a00fc37e86e90dce1bfc3808299001e08f4136955304be1a6c2578058801f0a6401f800f0092010c0269759013e398c025800d09a239a204fc04b007e0134bac800d09ba027a026c04300960034026924900b316c405180591cc9028e25d84c91cc5013673a8e710992397a021c271267639b4021814c8093013402482711d050126026800f0092012c00680a31cce3a342648e92809b003c02482990096003402692190147012cbfc804b1dde0032026c04b007e1d0c051804d221e5fe4299404d84e23a04138804b001a130474240498096003401f87430dfa1bfc739804d1cde120c21a85351ce2112c26184890092397a026c04b001a133473a400f811a012c006803f0e861bf437f80dd020e013407184350906046409a800f1cc504d626a84cd1ccd046637e86ff00961d0c01f808d01ba041c02680e3086a120c006827109a239fa071c00d0e861bf437f8e8d099a136c74380e31cc90136025800d023201342688e86820f03740838e8f0233012c01f910f26065db2083c0dd011a012c006803f0e861bf437f8e931d1e10d424184cb1d150376025800d098e037473480e784e23a12071c4830db2109c024851a81bb012c262800c809b012c37e86e90dfe0132052d6271b09012e7ac873d0d0d00fe01f86e7009600fc37e86e70e7a1bfc742820926063e34369800d04ce398426a8e7f01171484241403f807e039c374873d05ea4bb4369403f8b7a00fc17a9060807f16f417a800d007e39a4045809f89a63a2a045c6fd0dfe37c4241403f801a1bf437486ff09a200fc026c4830a421aca01fc00d0dd2398c26490791d0d003e26d8e88801b003427b800d06f601340ca8547001e00340bc87350ed245ecbf48bcb0daa3c8c17194af180500862d980ca801f003439d8beb02f20dec006c00d001e064c0068179013e029402686bd001e1c1401288991042225c430888d21c6063c01f8021122a2fac584808b0e6a457ca5481df00660fbc60184f501ba440a010c00f01c6003c01288991042041c08c8f73004204d208cc00f004a223c01b8c6905e600bc010c0c90041041e007802511320c7c14795290271038e0c7803711d62c7c5b68b5b01c22d2401984532e8a52e2070c705004a2234871888f0fe2063c8ff945f29b61e3407082130b2d0296006803f001e05e46058b7b009a0094447803721820bcc93d80c9066d027e006804d007e1db404f83d9014a1af40fe887912f502960078021001e1c1404f8025111a438c06495c106021db41c7843b22560f7c1ff81e70eaa00ec3118edb22ca1bcc6f8929726ed027e007800d007e01340bc854d004a223c0c78037176e302c58488b505e61af48c28bff17fa045c1668119063a0082006c00f0cd600dc006834b013e02240528025111e213c58f86c118f6038c63d8089191224f401288991042225c430888d21c6063c9b9803318d232040ef84f52346108488183ef01b9038e0448c8926b2316427985010276320204fc089001e0034012888f0fe2063c01b865b091a17a45ff932f0422027cabc80218bba0b72006c0370cb619ac0448107001a008407181cb103a51a40a540e3891a2eda010c00d091a4dcc5f5400d806e19ac04481070cb6008433f80e304224bec0e581fd103a0034afc40e3806e00849b995c28043022432d80212b161b049b98d7e8043562c33581070532092c14c81cb103a1b045af955f1ba5003e0cc80e307f2038c6c58199063e050c6f68b790042068401f8dfb0c521abc007870d05350686bdd81988043065460480e3006e0d2c35f802081c70f940d08cf501c600fc6fd8711028637b418681b11bba15dc37287ef13e62de20d0c1a101c601340cc86570d5e0a6a0d8c1b10eda06640d083d501c60e6402641b199ea038c01f8dfb1b1606840cc81431bda18a4bfa95f883432314071c48d1812038c32d81990dfa50341a6867d0a563c4a071c089028637b46fd862901c506660cc8c09034212341fa41a18332302424681991812050c01f8dfb16f200dc6438d471bda21746ee80c909f20b720ccc17903320d2c01b866b036106666a381431bda33d41fa80891bf6110c5bc414387ca050c604819900663c4a0ccc14318123c4c0da8cf503322de40d087ef22b227cca9b8113255237720d0cd47036a33d48f681b71bf65ddc0d091fa836f050c22241b5833219ac195834b036302240104199918a050e246804d2f3e050c0cac089007d050e0a1803307020bc416e4193803201320c1c167068106061928f4082f700dc21441758082549c59f41698dda4cd20b3c7190e46))) (q (ReplayFast.packedGroup 6 0x3fcc2a240c1801e05442e282b4817b328c5c994f31ac5023e30e80108073003c111822f046a196c9818ea908b227acb60822b086e443c0478038816f004c670409f818a126a047c00f0e7e196c21e822b2a3e0f4cc4f4089861a0fac3f940878be60032042d1ff061e012a027c29f2eed012e44c8821111e201cb4d92132ffe3e4200fcfa5004e007c033828b0292042c1844011806e00440448087164e0214027804b189a1f94a9f8ca4810f00448bd8011010a027c0448011009e021c59e8a4f061a0fac1eb84e90226023c0c58b94810f027c00880871526177ca9f8d0e810f027c9b98087009e022400895871f0e54fc57440ab81ae029a04fcfd300210226008937301123f4c55c4089a6e600442ef953f1b51012e8bd8011a6e600446db85e9005e012c6d980ab0d7e2fcc064820680b7176c006404ba6e617a4045802e802300dc008804b174632cc6b8805b0112013c04f8e2b023e174caa88e3f1a3a2324098800d016e250204fc05b0112013c32d804b174600446b8803719664d34006809f2aa23474abc80dc813f02240278ba303be044c04f841d1032438cbdd920105ae4de471f409f81124dcc1ef958308a6275c16b405b8096393c0088d7100b61afc618809f009a013a04fc03719662e8c9b9809f1a3a1f94ac38e3f0012059400b409f863e032428b8e3e80b738acb15800f174600dc659811f03be016c68e95510d7a174c0278e111c7e4a0c0b4816e80b7114c1ef8540809700449b980bd01560304041831f0096038c04f805b17162c442f7828f26b6293c31890e126a5016e0128899104217a48af836d00b5027e14c809e81c7012c2f485dd1c3d012e9b98083009e02ac012888d21c601ac0258b9f0d7e2c440648453125a2e52025c025113220848af83df08a6177402581f2818302ac6b785e90d7e356c5f180c90bba359205ec08b014617a42468f5e8147196c50e803e80c723242cc4011806e028c5938cb303be0044055818f1882018a008c3ad006e00440278c4123ce063c62640a3861e02f410891ff0fe2206c05191ff0fe2206c3fc88990fde438c1d6802501560044027969b0c9a517a051cba303be3dcc3f9804f07be0f840519192817b02f45d181df0182393c03183c32e0e1af471f8113023e3844a398e2a81bb176c71f40c19746521414d80c10112013a060c1df04520f9c1e197070e1a22ac47687551c7e047c00486231c565dec8f38d1c817b4cbc05580c111f22e7c05e86bf0306038402740c1804a09d403140bd8156009444690e3173e1afc58880c9172a152c03140aba6e6004c00c8d1881471c9468e409f8bd2016a047c11702362e2a045d34d007d01ae041806b0dda022c01b804104220094447884f0fe24cd413c83b9054a1b8c2bd918a80d700dc03583d5051e0bf48b880bf043501ae00780830082009418f8279011e1be42b9806b0771023e37980468117003c3978041002e160439585070ada01442d04083b022004c0458041003207a4beb80831a21022e0078765030600dc047861f10f24c8c04585370da61bbcb17812f0635023e0098019030633f4026878080271254009404d813220da009c34b00320134020808f0422004c01b8c731b2a25dc3608bf5051e1abc1ea8dbb0d520bf4116800d057645c477680bd076221a497f813e811f0d2c00c804d008208440098d95006e31cca9b87ef23da1fec8718d330e16023c6df8be912ee1b04bbb95c5039e1d4a047c34b0032004c1a085dd0e4636aa026c34b0032004c026914e80e319a40138295030201c40d4408b8cd2009c00f8eb503f20f72041c5e10019013600985e9005e012e959803e80271254009834b0032012c13c872f0bd2177471980171c8d012e1a580190026012c342870b006e0134447873101ca17a42fa8e3322462bf2026c0130696006465d804d1752012c342870b0fe2201ca9b91590422044c23f808302162fa46bb80e5035e2662026c34b0032004c5d4804b0d0a30e4026888f11321fc4410808b2a6e0a8c0ef8420809b0d2c00c870b0e6203945798eae8097004c1a58019009601342ee8e47041200fa045c03719750136009804b2f92264439081830cc25d949818251009a026430c858107120c9c1e283c126de1d6c87b873f0ac9013698189910696094411f97c9003250ec8878451030600dc38585dd194e0c340ef85f50c6e2bac1ef8fa50926431c756404b8696006424a8e5880271c2c1f5804b00261cc487288a11332223444c854f038e1fec410841b0592035c0264013806e012c00982e30116016411f834b00321b5c6e385dd011e2e9472195510bd2044c9b38e2e811f1984b24857d0bd23882045c34b0032012c01b8b29196e557c3e985f101160032009c3eb0696006438594510f1258d440e87ff00260b4c1aa83532b8a0c2c2d78cb7194e022c470800d0bda3272009c54f07d61c2c364887b0f5a47d443986ad0bee178404781d1028e004c18a82472271023e1a983570626091a026c04d0d91022e311879b1032438c3a5834b00321cbcbb286a32c52029419f849303fe0102026c81710b602ac060805f06a5012e1a5868507d61c2c00c872f009a1aa4025800d006e2ca402c823f0d12513c12482e30422158a02cc30d07d61c2c31b864d0931013600c83eb0e161cc4450888f111a22643f890e31042) (q (ReplayFast.packedGroup 6 0x317a06ac5e100e902de00c80b700f1031e012888d21c6063c8c494b701c102de1ec838d23fa0ffc6f8916480f34dcc03c40b18c220042053c8f5002101e601b80790d7a01ec05340798032009444788430fe21afc03c80b1016e2c144cd8bb2816f006435f8079004a223c0c180b10fe202dc58b9711178902de00c86bf00f200940588899104202dc5da8f73160502de00c8025111e1fc435f830f23fe0bcc0258b06814f00640208211004a223c3f880790d7e0e943b040798cd601e400c86bf014e004435e803300825ecc2ef8037181e17a4401872b1409029e2fc924d0be20034022806a812b0b2405340798bd201e40178019004a2264410831f0d7e2c348af85dd07be317460d407980f20206020807b808a00fa03cc6bf00f2006404082cd00f5020601b866b04220064012888f0ec23e5cab0806a80f719ac00c831d0726063c04180330c86424c00886292cf501e63358019004a2264410889710c22234871818f0bd2060c01786bf161a247c6118705107e00cc008854922be13d4a54910307de0352034c37d0235011e1a5909d23d500ee20b834b1c661e24171856280531d7c04a81530052439c92e803e8053025403c80291b9a00ec06e80df01d6290201dc0291d361cbc0238095006e01a4012888f0fe2054c395841107261e1c1bf830b007608447b1832f2e0a4bea01dc02900f200f4020925303dd00a604a837d00f200a411682f90082027479f402983ce02541c781530e5601ec014858d1d2200ec8f2864080f7025403c802d0b16079c1b980c7094a4ddc4d4948880f300dc03c850b03aa025403485f1001a0094447816107265c14040811323f201ec86f85e90f7e2e341538c9c80f7063c35f823a80f301a404a81530e5601041c9862f047a3d8c3058079032101a6023809502a61cac06485811baa01a403d8a05063a0102023c0950e5600dc0c180c90b02011c020861f040a0c7204ac0b7007e025400c80e726e6004a073c03f008a088205bc0e726e6006405b40e78032105c00992b681c31a7c00840b1805e060c5dd891f184603840be40a58baa003203dc61b001d007e00f93731b79007e09f8ba7014a38c408f801f186e105c03d8146814b007c0a580e6803f007c073828f174e02940588011082e396c0af807b0fa606e469081971ef9039e6ba80a50162004420b8e5b174e01ec8d440a581ce39140528009006e32e45d3811726e636f40eb8147186e02641a340e7814a177c00440dba5964542052d3731b7a00dc65c80a51aea0c3c06d80e707be0f848c987251a41039e9b9807b006e32e46de841d003e57ca052c0e7014a385407a883707c503d604c833281cf1d940b380a501b650d46c2863b007a188408340db86660296052861d01b601142c1820f001a176cab580671b96391423387231d4e3dc408584ac81b718749b980371c62039c01983dd007a5462052c0f5014a00dc65c93731b7a2e9c03d80f51c62047c0a38c3701b6059c0b7812c81eb036c30f8037197204b40a540db80224dcc01b8cb91aea2e9c03d80f51e6e044c718861f008a4d9c0a4800c8163396c058841700f6036c1ef83eb1a420c7c01b8cb9028600cc00f833282872e9c0a3932b186d036e20b807b083a206c40c87bf0fe2210c87192011c8a00dc20b807b174e32e40198e150666005c00f8e310a3a546a058c4171cb635d40588e4500f60f0a058cd751cb602c461b8ba71ee6206c40c86c1100e438c0a18e148163396c6ba813f082e007c03d9706803f2e9c08f8e310226105c51581df003e1fbc3fb87f12292218440d841d08420b1c9bf8011021e391431290d7242e176c329853d0336036c28780b0821f51cc00b401f974e047c718811326fe2e9c08f8e3103be004400f8d75033a47fcbd582111cb602647228f930c4a15ec42b94111042203404684211fd64c9a00fcba7023e38c420b801f002e08c40878e450422396cad08516803f2e9c08f8e31022e007a0a5cba7186e0cccabe80450c3e36f403d800d028e044c9b381498bb639120a3d59b0b86533200fc01f15f5050e2c493e726aa065c3118fdc827f00dc65c413b8a5a08ca09ccec10bf63c0a09ac6bd15d503c635e8ca680eb01d40788dab0d7e13dc5f840f186f601d64458daf01e236ac01b8c6f16c20064012888f0fe2210c03a8045133600ba03ac0f100ea36aa078cdaf026a2adc07885e9005d04d60b0872f2c9a058409a924f001904d65b08045008204d400c934d1b5504d61088025111e1fc401b959118dd003e00784b88263003c2ac412f801e0fca096c00f2505046e00781888233003c7a6410b801e2712083c00f0e910416022817e81c742145a6811b163501163f3804480ff1c5c3634045806e038c03f92b3008a00648919628808b00dc02240e3a24611bc30f859d033e042a022d12300124acc02289b90022177c07140f5974e01ec65c970d1ae9039e0079466808b26e495997d70c8601fc0738a692afa03d40858045253611bc9598071052a15a47da976502ad03d61d5807d03da40a2073c07f00324accabe934d01cb004c15640e399562e6c1948d6a80ff15a4071846f0c3e00dc03f810481c74acc237861f0a6613fc27d82cd096643f203fc61f08de0e4c085898d025a3e942ce807f049e05dcb3583f709f626dc35a407f88de01fc2b584f081bb) (ReplayFast.packedGroup 6 0x5d600385fc82df001c3d94169800e0a6a0b3c00708e50596003848482bf001c2734157800e07720aac0070665054e003906c829b001c2d6414b800e5a720a4c0073009050e0038954827f001c7124137800e3452097c0071ad504b60038caa8237001c69b410d800e380a083c0071a0103ee0038c1681ef001c64a40f5800e382a079c0071b3103ae0038b8481cf001c58a40e5800e31da071c00718c903860038c5281bf001c65040dd800e339206bc0071a1503560038c2081a7001c5fc40cb800e30fa05ec0071b8902b60038e1c8147001c6be409b800e393204bc0071c7102560038d548117001c5f34085800e3582041c007198102060038bd680f7001c5b4406b800e2d5a034c007175d01660038c2a8083001c5e1403b800e2cb2014c007173500960038b428033001c5c840138d4e0032003c0290102001c9b980290032010400980e7004a223c3f887bf0082063c9b980190422001c01b803b022603ec1de8335072607fc5948c73177e41c415094cc80770104014805926fe00949b98007005201ac097803a8083022c014400780d24dcc01480590e5e01041178017043e006417e807b000e124c28986a30c8603941c9909280f74dcc01480590e5e010411780170026063c041400780d24dcc0f6801900b20104117925f05fa12d4009829920564074130826f20323b74162922b01a6001a034c01900b20104117864e80b301ec0144043a00242ac2fd90a4807f160c008403b80324dcc01d809b04f2021464d403b803205ea014c029091a010a014c0192236010c24680590076010c04b80190052025401280a311fa2d9401f808500d1028e012888f0fe2010c04b811f0bda0cd406e800c812b004c00c92b680d30f7c2298b528053004c0c180191a46175c2f68e470052003202cd72f008500fe0c7870500860a6431384d913321df42a781c7012900ee01f80432e5e010c24680191b4200ec00c8043091a00a4b12403b8032010c2468d07012e060c00c8043091a38cc02c823f07d61c1425a872f00d2084405197a32bba00ea051c09703060064021848d1c66016403481f5042208fc1f5870505321cbc32681e311425144944803a80d3022432695f88087025c0c1872f015a01a49978211044617a40518c23017a05842ee9267258e11e40798043018f4dcc01740bd94ca028e0c185e900d2025c056932f0422088c2f8800d258e11e40798a290bea17749b9802f00864692034c0a3012e060c05e8025111e1fc405680370cb60aa49978211065e0cd418591a100d20e0a05ec0ad2ada0094447884f0fe2025c32d932f0552084419786e306160a9408d80110b22376a051c0ad0bd22f3c36080a319f1010e124810d1416010c04440b78592032a021d5f90592010a056c0190bd202b405b80131a0d02de2f48019015a36840c18e33012e009441f8085018e03dc1ef831f0bea2b841c9935d2c4d02b600c85e90e5e20fcb0a827a813700645f24085911e1fc40424097806e006490e848d006e028c2f4918c8107006415640798aae0032025c6230063170400840198d7a026c04b80790062006406487d10a9a006404b809b00f20324025803101060dac01b83ed00220064012888f109e026c03c80c9012e02b464b8c8d073e2c82041c041042203240c78d9b1a5a36449f18c6b07b610ac2ef8ab2809700c404b803726e631ac04180ad1a5900c60258097013619ac3978079082e005c1f68031082e020e33580828063012c0188613012e355c04b809b0cd61cbc03c8417002e383400c831f0e121cc444c8fb7170d012e02580ad812e00640208d3b0049012e20b8097013619ac3978079002e00dc44d4031882e184c04b809b0cd61cbc03c8017241a22348718031009600dc2a58c8c80974834187804b27c500c60188417012e026c335872f00f2005c1f6409581ae0252018c613012e026c03c801908a60f7c75a8031296e0042018c31f00625574020409b803200dc2f4809b015a084403c8097005e1af4012888f0fe2226464591ff065e352c185828f2a522df2056c0970081026eb9780788037187c00d4097807e01e406a8045016e0cac00c8025111e1fc40c78569017a3a6422e913b013602b419786e30022060c012888f109e04dc04b9258815b0f54147956323ad026e04d82af01be02b43c840df830600441958025111e213c3f88137065e1b8c04b86b6817b01e405e801901bb084417e919a81ab035403c873f28fd03562b480792f8e00640c78025111e02dc2b4853908ba3a6410894e700f102f60229615030602dc195801900f21cbc05e853b2342031c1ef83e708a6038c0e040bd816e0064012888f00f23e5c108915b004a223c3f89207039902de05b8037003201e40bb82fd059a1e4c05e825507020354155829681ab140430e84fd0b1e4f9c308946325ea45f437682e0817b006403c82fd016e1e4c05e828f07aa558c52092b9013602b41fd40bd835601e400c82fd006e1e4c06a803d24aa03240bb80dd04fe02f406383df13f21cac01689d506e20554375837e817b00944478011100e17a405e40dd8b26006401b807905fa0354064803d05760adc04e82111f2a275409b837102aa031c375964281ab02dc01b8011003201e417e8025111a438c447884f01ba0354695800c81bb2cbc6338f931959035606a83870bc2)))) (q (q (ReplayFast.packedGroup 6 0x5bb424a800500ae54fc00793670e7e038c03e80b90cf6032439396f5025a015c00296ed26ce1cfc07180b90b02172c06085c6819300149b3873f00ae4de4b76848101c6003ca9f807d017219ec08885bf019206340c885cf01da3efc36d40c980ae0014b76848126ce1cfc071800f2a7e01f405c81512dda43d205cc495290a19fc2df865f0a06535c889812c80fb4dcc028c3ab00f9001602b953f001e1604028932f01721674002937300fb07b403e902b0072064c04f40b980a24b5c236812721ea4cba04fc3ab03da01f4813405180ae003c2cd80510d020a4c376865f0cb22a2c60385a480a3027c07f859b00a23b3c33e409f80ae45742cd867c804f009cbae913480af4d34a9f804501720552029cf150bf63c62007c00f2dd6003c02996ed2521014e464800f806e003c39f8f47001e187c029400fa2ee003a029c0c902a90106089804101ce0594045970d02aa027c070810325d64992007d3670b02003c96b8dcb00ae014c1be9220801f003c0438008803f18a409a84390dba007a09dc06b023e0212099c5811b9641d2092cf991f3617ec7c040e18206038208bc0370075020e041811f00d1038607080b081ef3c747828ec8801b003481e9045032a3b62006c0f70342003476e40f79dae066482040ef8072469c077403981de00e42a89302807300e4240847d01ee15c40aa8243241d04060aa972f002d00e608080f701de045c00380ef01ee00e4a4241178cd65d3c94789eb2605041e07180b08203049407740f788ea01140aa847709ca03bc17e972f01ee09dc13e825704a20eac09d831681ef5cbc077847709be48d423284e51f2a087c07b859f062e03fc00481ed02c60b341d540f785fa371a077c4950176040407781af000e01140bf40ef892a11ec24680ad0d82032a05dc101017603bc0d7847b091a03dc360937301a503de9b980f281df040423a8117008a02ec08080ef2e5e03ca077c10108ea05f205dc101017603dc23a8007022e1af420b8045002e041c07a85670ade03bc1e187910129045e022815481ef00dc05d8417020205a487981af08f64604246813301de03ac07b810701f6033408b80090726519407a8147204504ce08081af082e460424680bb02d243cc099918f0d820202099c74b2d8a04cc3158147207e1b0404e41338d82053205dc03707d60d2c20b874b020205a48798133035e11ec34b84132ada097405d41338202011423a8007082e00ec33986bd01de0222080c1b3028215a40ae8101026605643f285df06f63f4cbf841598e7615a435e85df1fa62aca099cfd3020205740a085690bbe1254177410182ba050423b85690ed23f3c39984950366047408086bd1c1904063b487330e7601d41f5855d006e3f4c526815901c6167c099810123b6029a0aec73b0ed21ccc0d9837b006e3f4c0ae81b50bbe329a0dac4950bbe01d47239587172d057624a8aeb15fa2aec3f28a5082831da4399837b092a06cc1a580371fa643bc9b981b5028205745758afd2462028455d830d0c561264afc9451047e512a0aed5b10e2a1254186815d00ea391c1f581e10c6e1a2490f4141823a396465b8af91b7618ac18681412f2d06d6009805b023906ce8bd8fd30ed21ccc1bd81b31a22177c54a41b383663f4c3b48733002615a435e8cfb0bbe2a3a0d9d17b0ed21ccc08e8fd30bbe2a5a0d8c03f01c6167a0d7c1690026001a0d6c6290c4a026a0d5c1030d6506a6047810300210036260800c834b12f400641a1898600320cfc4c70019066e267800c8333136c0064195899200320c9c4d70019063e266800c83071354006415d8bc600320a3c4910019050e2f3800c825b17e432240118c2a0042084c6170021040e280801081cb069400840e38c360042070c5890021015602a95c080a7014c084401d86f6007206fc1831c65000e02e800280774dcc01d80410d7e1b0400380f71452003497d85db02ba04b201dc03b01ee030e35e80de8077039424a8083020600ec3e980e10186006c22940c38076077c24a808301c6030c1e183810259030e00880c326e6038c0a180e507ce051c42b885510422034454937b2d923f7436f81fb0c6618d43a982cf2d36076c909414781ca051c13f86b709e64d120a3c0e307ce0ed440688ab028e06b436e874d0269051e1f39211276e1b740b488b90c0504d62ff885710aa20344548fdc8207188c314862b00221704096400f801e0832066c0f701d603cc0778146813b039c0ef80d280f31af4079407186760032026c665001900ce09a8ad4805b1ed403c401b80660134019828f07aa03342c9818f02060c1c1ea8071013a14a4016801b02021d420c7c30327210336019972f019a0c7c06497bb000e1af407980ad01ea145c07540cd851e5cbcb2083d5019900ce01b803307be5eecb9780070d7a043407b818b81e603bc2a080ea806700dc01981898ad2060617e86d6806700cc06fc48d000d00ce006803300220a3c1ef972f2eca05a435381810bce5cbc017801901be077c20e881b2fea3a620c0c3df08be19dc017801901be077c20e87f310320c3487180d70572101c04b417f8d7a02b2015c02b092d05f635e800682f7077c0a3401f914a1d52003c007003d0076003801c8127001c0494179800e0b52004c007001105de003860481df001c07740c3800e030a03ec00700f9) (q (ReplayFast.packedGroup 6 0x154c2dd88928033001c39f91450dde006487d400f800e517439d800e803b001c39f8fd080371cfc36940198032001c39d83a903da0e542cd80e30e7e00148a2945d0dda183c0c0975921de14b439b80ef00ee003e207800f2e82049407b804302e6005200cc007000a16744a7873f006e006c1d485bb0032451438d802d1dda1daa00dc0070e7e43ea00cc00704de451438d802c802f0dec003400f82da00542344007801e1234003400f800e003c4eb8007001e00149a680170d82016c02c4017801e001402d80f4800f006c01b8017000e00ec00e801b092a005c003817f0032005c00380250171006e00d801702a90066003937300f2005e00b800f008a001c02d800f000a006200bc4950036005c00f8027001e001404d83e7025d009e007804500b5007e0078005008a4dcc4454017a6e6125400d8017001e001400f807500f602f4669811a803f125400d80370076003c0028017008a009c014805b003e04ba014d373014605bc0ce8770804f125400d80370076003c0028017035a001c014806900d615ec387830f0a96433c452866f0cda19c474c4017801e1254013801b0c3e0014081905b002d009e007803f0c3e040c00b841f02110096007800504520f9c45586bd01ea1c3c669875501c6188c93480a6803b1af404a40198d7e016200bc103002300fc083400f806e006400b86c101aa003c00c80170d82125401d8027002200640aa876d0f8d005e008801902aa5b6c008801902aa03ec01b803b002e03343b6865b26350066008801b0032004424a801d00624cbc0124031803a004424a822f004b001c35e810d015a045c1f3972f03150076b978011018603ca00cc0c3012900460088025003a00c400c95c70286010200cc031003a00d4b978025012600e401780190fa600f40a740398022050a00fc19d003d00c624a80112785007624a8011278600c400e82cd02d100c60128011006a5cbc1f395c2803b1c3401b803b006a5cbc01283ad003a001c35f8039007a1d5445288ab0fe2201c4108031240e4a7c0a4841b2d36084c0f2403d832e188c31481a880731c34012803700760c3c01a972f075a12541d9880d1156480415c8755009600f201ac011003a24ba012c01d000e1afc01a80d50116003e0078024806b004400d81430109004624a801d000e1afc00880d5007200962e98058802300e4008801b02ad0046008803900e50046b978035007215a400885d3005e025c3f280d680235cbc00d814b02ee0074003813f013601d409b81450622023c0818025260602340b48a170cae065c0b380110c46433a01ad72f003615a401c8051027e026c03a803d020a00a401d8145044a118c01a4051ae5e174c04b802f0786077c00c4039831200e2020c443003100e600e80070d7e00dcb0a803b001e1254013401d891a4dcc01c80630039009e195808b01a605d402080ca803b00740134041813a5c1a00ec039001e1254207814b14523aa432d812302d219fc00e93591e4e03a49e184f3276e229442794be807b04bc014813f01363cb403a403994524f42018d1ff02760cd2015c6230c5200c2012c08f0a69006e00d87ae801f4dcc0028117065600ac0078179004a03740bd8080801f125408b832b000a169c01c815f02a6052400781610d7e001c9978211003a57e412480891416555c08a862d016d00e608b8005092a00e419591590fe2206c02086c10d7e0334003803d004d010607380cb2abe034a01ed1590fee211cb7086bf08ba4b1c0034039803203540bd802e806b023c081853280570c7c08b832b000a00ac0af803502a500ae1fc831f022e001401580e701aa034c01c8fc3013a4d741ef841d10361fc442182f3066a546c00382112bbd00e61c98fc2806b0df435f80070cb604c2015c6bf231e001a013c10326b1005e086811f01d5003e041809680130c343888636800b003c00280572a7e00240d7858111c2032430f80671b9610f4754400f819254fc04c8017000a015c00481af000e003c2c0894f2e5e01447d283e9043e103c0a5904a802f54fc00b80090b0203244a7803922c9005e064861f000a015ca9f8009035e003c1d58fa50cc60944b244009aa7e002400b8027043e3e940644027802e0844a9f8005000e003c24a8037004e1afc01d80d30102032c04e8088804f54fc0028037092a005c003800f004e032495282030d7e06ac02a8080804f001411e80572afa0f4406780c126da038c01383bc802f032401b802b002e51cc089953f000a001c24a800f0d7e01bc0404017aa7e01040158005002e00f408792a5006a470a037c6bf0076034c065955101cd015604580cb0886039a015c76d005615749f44041aa7e00260048057010d00ae01b953f008203240158005001e04a495285210c3e01549b340418192187c0158041254a4d9c2908055931a1aca020c0052a7e032430f800700ae1254b97957d0d7e010402a4035851a263415e85290d7100ae24a809f00ae001406492a508ce160430f8dcb006e00ac9b381610b4e03848e1898d211e06149668187209e41147eb8f1b01a2070c01a819f00de430c3c190790f521c9c08c8251277620a4085835d20d24bac1a7900081c3027c1d1908e813f4dcca9f800f013d0326002953f020103060028057026502e635e80ea80fb403486685fb21950016002936d0902) (ReplayFast.packedGroup 6 0x2e7d981e1007a40d4817868b202d002600a806b000a002c0b08019004240c40048fb280430054001c0450005002e035800b2062003c01f807d015e1bbc077859c8013003c01f84e50011005601f800500fa01dc00a804d01821b6a00ac03f00fa003c377859d00d60014b6280ef015e016c04f400b806a0052004c08f0b39000e9a680470d7a025a000c003000200b401280270116005c1104003804a00fc0014001806e0024000800b0116005c02c86bd00e5002e01f834b00071a143a580990da61b5400182f5017e0084832400980521d2c00483eb06961a1401f86d50fda02fc05180e88013000401b8035014200a400b808b0bbe03c405840018072002434786890002195c186834b0e1a1a14024874f069e00ec443884b0b6e002a01dc03f00aa15cc0028075007615ec071809d00ba3f52024c0390092229418687fd005202d403a4049800200e4386830d0cae221c3f891590226015400280750af606c201cc00900be013c0008657061a1b0c362870d07d601249b4813d019a0184311881b110e15cc2d980ab00f2172a004c04f00020c3436186c5007244e44948008807300e402980c7014a002a029c0010072004c32b830d0e1a001403a81470d2621ac43788870efe16ac1ac4039809e000432b830d0072015c1ef83f101161af405b87af00a500ee03a857b0aea031c0d8803b255e16a42d58fd480af1c341aa87fd1002221c43685730d26123c02b85a900e9017695781b080af0214311849880ab031c2ba800a807300040278657061a1c343428055018e003c04086ef0b3a02ec9a3803880ab00a403a8575110e1ff403f8027006a0152027c6bf000100863a7806901d1000e2a98839183e12b2000c0170006000401a8063010e022c360806e801700a403a4003802e0fac000830d0d861b14386800b075a013c346824100424da402b913f10ee54dc8ac821500ba514420d881b0f7e02242d981d101fa0364b5480b300061ee43d585790afe068c3d2812101224c82044d4510b66561cb008b97000a2e3202ec001009e015c89f959680af1c3436286c300021a34010936907d60c3440e88a7083a106c87481c705ca0a8c19787ef0dca16cc07e816b016500861f58020809f0fac186913900431ff43ff87f1103a5512005c3eb061a002c89c87ff103a106c01f8f2a80170fac18686c30d8a1c3434680211012201c89f87ff10364da420e92090015008638686c50d8600043468021006a015c027806c80af1c3436286c300021a3401083eb061a013c02b803f1e56036a02bc0291acd0086186832f0112282cafc95570fde071c17286e501fa16cc0f080b280170fac1868809101a201c89f88771156206c8ac80f921d21074010841a8003000400b802700ad000618686c50e1a0fac064805d0002002c05494ed14161ffc10e881d0f965dd420d40c98196032403c83eb061a1b0c362870d009244e49b4868d027a033431180611036221c2b985ca80c31074030841a81970c3436186c50e1a032a066cf8700c25142065c01707d600d40138a6b124e01248a840c9802e009c61340ab8d7e032403a9587004e2c3a030c1c3015501263bf87ff115620743aa841d0092106a004c657061a0fac386800906aa12640e388010ffe21b440e86930836018405540c9802e00fc03a8035006e009c0508aeb14ce085c36a82e32aad012e025800f018b167c061c6ef010100f6134803c818309c401e40bf84ca00f2025c03d030a0102016c03d005a1afc013804b14b61af45e6808b010d02f601f8a6728fe2b52058c5df19190276887938b0161011e023809d1a0500ae0158b8e8173156c0078005096649f42c2859c816f4dcc4114047a6e6011a056d3730899028e9b9963a813f4dcc175409da6e6427204dd37324bd001e399800681335fa40034097a6e62fa200ad373002902569b98a5681274dcc526408f9f9e001a046d3731205022e4248006810b532c0034083a4de001a040d175000d01f68a2800680f71c7c00340798e3a001a03bc71b000d01d69b9807480e74dcc635406fa6e63652035d373081d01a69b9841280cf4dcc5594063a6e62aea02cd37318e5015e9b98bf480ab4dcc52f4053a6e62fb2028d1a7000d012e1d48006808700ac5254041a6e607b201fc769000d00f68df8006803f02fc0628555003d00ee00380e3007e1674232800524de1a44b07801080734e1c00340359fa6001a017c00f000a58f4938402b8056009401a800726e600bc3f28fd30bbe2a4201ac495000e3f4c01580318bbe2b9a015c007006200ac00b917b1a0d00c60159373000e00bc01880352b0e0dec06f4035800e0dec71086cb15c100c6003837b09d500b61ca8006805700ac01484951c4d00ae003917b004e00ac35f8c1a80574dcc01781df26e619ac01786bf107e2f3c0158f86805354fc003402789ee001a012d17b000d007e7998010803b007400f8025004e060c0298ec6804f42dc2fd9004804b06640c78138803f007c0cc818f1e0d007e78c81832175007607b8699033601f200dc6292cc50066007815b2bd2167a007c01b000e1cfc8a2861f0032100c1bd873b003a07b400280e328ba183c38f86f10e8e00dc00f80250b3643bc0778737001e46f40b897b2804b001c01b801d0e7e451438d90fb000a16ec01682711b8d007e00380052eb2))) (q (ReplayFast.packedGroup 4 0x5c01a800b000e000c24a800915c2174c57540098006002400680df0bb2391a007c02d0006009400b8d07006a2a5401f80070bb23442006c00100c9002e0148003006a028400585eb1931002e01a81a68013000c06385d900e900160218003807e020c001803f01821b52001c035000600bc008800500161254307804b2e820024007800d01de411c0b6801a8023001400584950c1e000c008976d221e58f400e4011806a001400584950c1e000c0258009001e003439b80ef208e410c2fd8fe8801f001400584950c1e005c0018093015a026c312814700264312004c495002e000c005804b000a002403880ad0026026a001c00b0186000c01f800f00fa12542cf807b0de200443689347011900462b3803f1eb21b52005c003007e001400580a700220394b07801509da11dc277839122ad0056005801101c6030c00a80c50b3a148400b9572802b0014026400b800a002c00f804d000a04aa005c005092a191a001c4950005002630780710126189486290bf034a3c72001c025006a010400a800300160054022934d006a00242ef80630d7a019a004c00b0bbe0024002860f0362002c01a811300da00dc01187ef0fe2438c40d854b012a1072005c015000a002430781b1255e00fc04180b9008a4d340358075013e047400580350065) (q (ReplayFast.packedGroup 2 0x1408e4001800200dc0054001865600040288002800b00dc0004003800600aa000c001006a000c0148ade8003000c004800f092a00fc0058007000a01d4000800d0bd6389a002c5d30006003c24a8035001600c400180c7001a0012000c03f000e125401a8af100ea000412482170d7a02f2004c00f007e) (ReplayFast.packedGroup 0 0x42e980510052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39150 : (runProg 6 (evenMask 217) (s39150,get4 s39150 0) p39150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h48 h54 h64 h69 h78 h79 h84 h108 h112 h116 h117 h119 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3577,(R Z7368 u116 116),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),Z4582,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1586,Z5249,Z1586,Z1586⟩,⟨(R (R Z2319 u46 46) u61 61),Z5711,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u84 Z187 84),Z3825,(R Z7742 u28 28),(R u84 Z187 84)⟩,⟨Z1044,Z4793,Z1044,Z1044⟩,⟨Z1758,Z5355,Z1758,Z1758⟩,⟨(R Z2611 u118 118),(R Z6542 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4099 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1223 120),Z4903,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u117 Z1905 117),Z5462,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6856,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z580,Z4367,Z580,Z580⟩,⟨Z1391,(R Z5006 u78 78),Z1391,Z1391⟩,⟨(R u121 Z2112 121),Z5588,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3341,(R Z7066 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3619,(R Z7445 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),Z4643,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5275,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2396 u78 78) u112 112),Z5755,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3880,(R Z7780 u116 116),(R (R Z295 u69 69) u78 78)⟩,⟨(R u54 Z1086 54),Z4815,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1796,Z5380,Z1796,Z1796⟩,⟨(R (R Z2664 u116 116) u119 119),Z6733,(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩⟩,⟨⟨Z462,Z4215,Z462,Z462⟩,⟨(R u121 Z1276 121),(R Z4941 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1951,Z5497,Z1951,Z1951⟩,⟨(R u121 Z3055 121),Z6885,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z621,Z4422,Z621,Z621⟩,⟨Z1436,(R Z5031 u78 78),Z1436,Z1436⟩,⟨(R Z2186 u108 108),Z5611,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3390,Z7176,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R Z7472 u116 116),(R u1 Z45 1)⟩,⟨Z932,(R Z4735 u78 78),Z932,Z932⟩,⟨Z1658,Z5313,Z1658,Z1658⟩,⟨(R (R Z2449 u79 79) u112 112),Z5795,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩⟩,⟨⟨(R u71 Z328 71),Z3999,(R Z7821 u116 116),(R u71 Z328 71)⟩,⟨Z1129,Z4837,Z1129,Z1129⟩,⟨Z1824,Z5417,Z1824,Z1824⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6771,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z503,Z4270,Z503,Z503⟩,⟨Z1336,(R Z4961 u78 78),Z1336,Z1336⟩,⟨(R u7 Z1986 7),Z5524,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3203 126),Z6906,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4467,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1484,Z5203,Z1484,Z1484⟩,⟨Z2233,Z5645,Z2233,Z2233⟩,⟨Z3454,Z7224,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R Z7604 u119 119),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z998 84),Z4772,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1735,Z5334,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5990 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4058 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),Z4862,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1848,Z5437,Z1848,Z1848⟩,⟨(R u57 Z2946 57),Z6811,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z546,Z4315,Z546,Z546⟩,⟨Z1370,(R Z4982 u78 78),Z1370,Z1370⟩,⟨(R Z2053 u56 56),Z5549,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3263 u119 119) u125 125),(R Z6980 u116 116),(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R u48 Z777 48),Z4518,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1554,Z5225,Z1554,Z1554⟩,⟨(R u44 Z2250 44),Z5674,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3524,Z7298,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3593,Z7380,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z4590,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1594,Z5256,Z1594,Z1594⟩,⟨Z2330,Z5720,Z2330,Z2330⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3837,(R (R Z7752 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1053 117),Z4799,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1762,Z5362,Z1762,Z1762⟩,⟨Z2620,Z6610,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z427 65),(R Z4119 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1228 120),(R Z4925 u78 78),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z1919 u69 69),Z5468,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z3021 57),(R Z6861 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z589,Z4377,Z589,Z589⟩,⟨Z1423,(R Z5012 u78 78),Z1423,Z1423⟩,⟨(R u121 Z2121 121),Z5593,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3355,Z7077,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R Z7450 u28 28),(R u65 Z32 65)⟩,⟨Z899,Z4675,Z899,Z899⟩,⟨Z1638,Z5280,Z1638,Z1638⟩,⟨(R u48 Z2404 48),Z5762,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u7 Z303 7),Z3885,(R Z7789 u116 116),(R u7 Z303 7)⟩,⟨(R Z1097 u30 30),Z4820,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1808,Z5385,Z1808,Z1808⟩,⟨Z2674,(R Z6746 u116 116),Z2674,Z2674⟩⟩,⟨⟨Z476,Z4230,Z476,Z476⟩,⟨Z1282,(R Z4946 u78 78),Z1282,Z1282⟩,⟨Z1957,Z5508,Z1957,Z1957⟩,⟨(R u121 Z3059 121),Z6889,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),Z4430,(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨(R u84 Z1440 84),(R Z5046 u78 78),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u44 Z2191 44),Z5617,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3422,Z7182,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,Z7506,(R u65 Z65 65)⟩,⟨(R Z942 u20 20),(R Z4740 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1689 65),Z5317,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2453 u79 79),Z5809,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨Z334,Z4006,(R (R Z7832 u116 116) u119 119),Z334⟩,⟨(R u7 Z1139 7),Z4841,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1828,Z5421,Z1828,Z1828⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6777 u116 116),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z517,Z4278,Z517,Z517⟩,⟨Z1340,(R Z4967 u78 78),Z1340,Z1340⟩,⟨(R u7 Z1993 7),Z5531,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6922 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4478,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1496 u125 125),Z5209,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2237 u108 108),Z5654,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3489,Z7262,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R Z7625 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1004 84),Z4776,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1743,Z5340,Z1743,Z1743⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6022 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4071 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4868,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z1866 u108 108),Z5443,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2951 121),(R Z6840 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z551,Z4326,Z551,Z551⟩,⟨Z1376,(R Z4989 u78 78),Z1376,Z1376⟩,⟨(R u120 Z2068 120),Z5554,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6996 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),Z4531,(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨Z1559,Z5234,Z1559,Z1559⟩,⟨(R u48 (R u44 Z2254 44) 48),Z5681,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3546,(R Z7305 u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3609,(R Z7396 u119 119),(R u1 Z14 1)⟩,⟨Z864,Z4603,Z864,Z864⟩,⟨(R Z1603 u79 79),Z5260,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R Z2342 u125 125),Z5730,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z261,Z3860,(R (R Z7762 u28 28) u119 119),Z261⟩,⟨(R u117 Z1062 117),Z4803,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1773,Z5367,Z1773,Z1773⟩,⟨Z2635,(R Z6650 u119 119),Z2635,Z2635⟩⟩,⟨⟨Z436,Z4202,Z436,Z436⟩,⟨(R u57 Z1248 57),(R Z4929 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1928,Z5475,Z1928,Z1928⟩,⟨(R u57 Z3031 57),(R Z6867 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z596 u108 108),Z4386,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1427,(R Z5019 u78 78),Z1427,Z1427⟩,⟨(R u121 Z2128 121),Z5599,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,(R Z7128 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z7456,(R u1 Z36 1)⟩,⟨(R u84 Z904 84),Z4690,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1644,Z5290,Z1644,Z1644⟩,⟨Z2413,Z5777,Z2413,Z2413⟩⟩,⟨⟨(R u7 Z308 7),Z3983,Z7798,(R u7 Z308 7)⟩,⟨Z1108,Z4826,Z1108,Z1108⟩,⟨Z1816,Z5392,Z1816,Z1816⟩,⟨(R u117 Z2764 117),Z6755,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z486,Z4247,Z486,Z486⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4952 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z1968,Z5512,Z1968,Z1968⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6893,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z654,Z4439,Z654,Z654⟩,⟨(R (R Z1469 u30 30) u61 61),Z5193,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2198 44),Z5624,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3428,(R Z7192 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R Z7588 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z947 84),(R Z4745 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1698 65),Z5322,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 (R u44 Z2472 44) 48),Z5827,(R u48 (R u44 Z2472 44) 48),(R u48 (R u44 Z2472 44) 48)⟩⟩,⟨⟨(R u7 Z339 7),Z4027,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z4848,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z1832 44),Z5426,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 Z2924 120),(R Z6783 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z523,Z4291,Z523,Z523⟩,⟨Z1361,(R Z4971 u78 78),Z1361,Z1361⟩,⟨(R u71 Z2007 71),Z5536,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6931 u119 119),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4490,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1530 126),Z5213,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2241,Z5661,Z2241,Z2241⟩,⟨Z3501,Z7273,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z163,Z3793,(R (R Z7650 u28 28) u116 116),Z163⟩,⟨(R u84 Z1013 84),Z4784,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1750,Z5344,Z1750,Z1750⟩,⟨(R u54 Z2567 54),Z6074,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z386,(R Z4082 u78 78),Z386,Z386⟩,⟨(R u120 Z1212 120),Z4875,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5448,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2957 121),(R Z6845 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u44 Z559 44),Z4331,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1381,(R Z4993 u78 78),Z1381,Z1381⟩,⟨(R Z2078 u112 112),Z5564,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3319,Z7016,Z3319,Z3319⟩⟩,⟨⟨(R (R Z809 u79 79) u112 112),Z4547,(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨Z1566,Z5238,Z1566,Z1566⟩,⟨(R u48 (R u44 Z2259 44) 48),Z5693,(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,⟨Z3564,Z7329,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R Z7421 u116 116),(R u1 Z18 1)⟩,⟨Z884,Z4619,Z884,Z884⟩,⟨Z1614,Z5267,Z1614,Z1614⟩,⟨(R Z2347 u125 125),Z5745,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z285,Z3864,Z7769,Z285⟩,⟨Z1076,Z4811,Z1076,Z1076⟩,⟨Z1790,Z5373,Z1790,Z1790⟩,⟨(R (R Z2660 u116 116) u119 119),Z6716,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩⟩,⟨⟨Z453,Z4207,Z453,Z453⟩,⟨(R u121 Z1268 121),(R Z4937 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1937,Z5482,Z1937,Z1937⟩,⟨(R u121 Z3045 121),Z6875,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z602,Z4403,Z602,Z602⟩,⟨(R u84 Z1431 84),(R Z5024 u78 78),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5606,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3384,(R Z7161 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,Z7461,(R u1 Z40 1)⟩,⟨Z909,Z4707,Z909,Z909⟩,⟨Z1652,Z5302,Z1652,Z1652⟩,⟨Z2438,Z5788,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z317 7),Z3990,(R Z7806 u116 116),(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),Z4830,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u44 Z1820 44),Z5406,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6764,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z491 u78 78),Z4262,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1322,(R Z4956 u78 78),Z1322,Z1322⟩,⟨(R Z1976 u118 118),Z5520,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6898,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4451,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1475,Z5197,Z1475,Z1475⟩,⟨Z2226,Z5631,Z2226,Z2226⟩,⟨Z3445,(R Z7200 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3754,(R (R Z7596 u28 28) u119 119),Z88⟩,⟨Z958,Z4768,Z958,Z958⟩,⟨(R u65 Z1704 65),Z5328,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),Z5856,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4043,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z4854,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z1836 44),Z5432,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 (R (R Z2928 u118 118) u119 119) 120),Z6788,(R u120 (R (R Z2928 u118 118) u119 119) 120),(R u120 (R (R Z2928 u118 118) u119 119) 120)⟩⟩,⟨⟨(R Z541 u79 79),Z4307,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1365 u28 28),(R Z4978 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u71 Z2018 71),Z5542,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3258 u119 119) u125 125),Z6941,(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨(R u48 Z771 48),Z4506,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u126 Z1541 126),Z5221,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 Z2246 44),Z5666,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3517,(R Z7290 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3818,(R Z7736 u28 28),(R u84 Z181 84)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4788,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1754,Z5351,Z1754,Z1754⟩,⟨(R Z2584 u58 58),(R Z6310 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4089 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1219 84),Z4889,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1899,Z5454,Z1899,Z1899⟩,⟨(R (R u121 Z2964 121) u125 125),Z6851,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z574,Z4347,Z574,Z574⟩,⟨Z1387,(R Z5000 u78 78),Z1387,Z1387⟩,⟨(R u57 Z2091 57),Z5579,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3325,(R Z7043 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z823 1),Z4558,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1580,Z5245,Z1580,Z1580⟩,⟨Z2295,Z5701,Z2295,Z2295⟩,⟨Z3570,(R Z7343 u28 28),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,Z7370,(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z4583,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1588,Z5250,Z1588,Z1588⟩,⟨(R (R Z2320 u46 46) u61 61),Z5715,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z189,Z3830,(R Z7743 u28 28),Z189⟩,⟨(R Z1046 u53 53),Z4794,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1759,Z5357,Z1759,Z1759⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6550 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4103 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1224 120),(R Z4921 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u117 Z1909 117),Z5463,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z3018,Z6857,Z3018,Z3018⟩⟩,⟨⟨Z583,Z4371,Z583,Z583⟩,⟨Z1392,(R Z5007 u78 78),Z1392,Z1392⟩,⟨(R u121 Z2115 121),Z5589,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3351,(R Z7072 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7446 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),Z4646,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1633,Z5276,Z1633,Z1633⟩,⟨Z2401,Z5756,Z2401,Z2401⟩⟩,⟨⟨(R Z296 u69 69),Z3881,(R Z7781 u119 119),(R Z296 u69 69)⟩,⟨(R u54 Z1089 54),Z4816,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1799,Z5381,Z1799,Z1799⟩,⟨(R Z2665 u119 119),(R Z6738 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z464,Z4219,Z464,Z464⟩,⟨(R u121 Z1277 121),(R Z4942 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1952,Z5498,Z1952,Z1952⟩,⟨(R u121 Z3056 121),Z6886,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z625,Z4423,Z625,Z625⟩,⟨(R u84 Z1437 84),(R Z5034 u78 78),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2187,Z5612,Z2187,Z2187⟩,⟨Z3412,(R Z7178 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R Z7477 u116 116),(R u65 Z62 65)⟩,⟨Z935,(R Z4737 u78 78),Z935,Z935⟩,⟨(R u1 Z1663 1),Z5314,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2450 u79 79) u112 112),Z5802,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩⟩,⟨⟨(R u71 Z329 71),Z4001,(R Z7825 u116 116),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z4838,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1825,Z5418,Z1825,Z1825⟩,⟨Z2842,Z6772,Z2842,Z2842⟩⟩,⟨⟨Z512,Z4271,Z512,Z512⟩,⟨Z1337,(R Z4964 u78 78),Z1337,Z1337⟩,⟨(R u7 Z1987 7),Z5526,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3205 126),Z6910,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4470,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,Z5206,Z1487,Z1487⟩,⟨Z2234,Z5646,Z2234,Z2234⟩,⟨Z3456,(R Z7254 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,Z7605,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z999 84),Z4773,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1739,Z5335,Z1739,Z1739⟩,⟨(R u121 Z2547 121),Z5998,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4059 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,Z4863,Z1182,Z1182⟩,⟨Z1851,Z5438,Z1851,Z1851⟩,⟨(R u57 Z2947 57),Z6815,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z547,Z4319,Z547,Z547⟩,⟨Z1372,(R Z4983 u78 78),Z1372,Z1372⟩,⟨Z2057,Z5550,Z2057,Z2057⟩,⟨(R u126 Z3291 126),Z6985,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u48 Z778 48),Z4519,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1555,Z5227,Z1555,Z1555⟩,⟨(R u44 Z2251 44),Z5675,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3525,Z7300,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3595,(R Z7382 u119 119),(R u1 Z10 1)⟩,⟨(R u65 Z854 65),Z4598,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1597,Z5257,Z1597,Z1597⟩,⟨Z2332,Z5723,Z2332,Z2332⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3854,(R (R Z7753 u28 28) u119 119),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,Z4800,Z1054,Z1054⟩,⟨Z1763,Z5363,Z1763,Z1763⟩,⟨Z2623,(R Z6622 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z428 65),Z4191,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z4926 u78 78),Z1235,Z1235⟩,⟨Z1924,Z5471,Z1924,Z1924⟩,⟨(R u57 Z3022 57),Z6863,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z593,Z4379,Z593,Z593⟩,⟨Z1424,(R Z5013 u78 78),Z1424,Z1424⟩,⟨(R u121 Z2123 121),Z5596,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3357,Z7079,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R (R Z7451 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z901 84),Z4685,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1639,Z5283,Z1639,Z1639⟩,⟨(R u48 Z2407 48),Z5766,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u7 Z304 7),Z3886,(R Z7794 u116 116),(R u7 Z304 7)⟩,⟨Z1103,Z4821,Z1103,Z1103⟩,⟨Z1813,Z5388,Z1813,Z1813⟩,⟨Z2680,Z6749,Z2680,Z2680⟩⟩,⟨⟨Z480,Z4231,Z480,Z480⟩,⟨Z1288,(R Z4947 u78 78),Z1288,Z1288⟩,⟨Z1961,Z5509,Z1961,Z1961⟩,⟨(R u121 Z3060 121),Z6890,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),Z4431,(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1443,(R Z5049 u78 78),Z1443,Z1443⟩,⟨(R u44 Z2193 44),Z5619,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3424,(R Z7187 u119 119),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R Z7522 u28 28),(R u65 Z66 65)⟩,⟨Z943,(R Z4741 u78 78),Z943,Z943⟩,⟨(R u65 Z1692 65),Z5318,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 (R u44 Z2459 44) 48),Z5810,(R u48 (R u44 Z2459 44) 48),(R u48 (R u44 Z2459 44) 48)⟩⟩,⟨⟨(R u7 Z335 7),Z4010,(R Z7835 u116 116),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z4843,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z1829 44),Z5422,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6778 u119 119),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z518,Z4279,Z518,Z518⟩,⟨Z1341,(R Z4968 u78 78),Z1341,Z1341⟩,⟨(R u7 Z1995 7),Z5532,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3211,Z6925,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z719 7),Z4479,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1497 u125 125),Z5210,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2238 u108 108),Z5655,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3491,(R Z7263 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3786,(R Z7630 u116 116),Z141⟩,⟨(R u84 Z1007 84),Z4778,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1744,Z5341,Z1744,Z1744⟩,⟨Z2560,Z6030,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z368 71),(R Z4073 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1206 u56 56),Z4870,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z1867 u116 116),Z5444,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2953 121),(R Z6841 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u44 Z553 44),Z4327,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1377,(R Z4990 u78 78),Z1377,Z1377⟩,⟨Z2069,Z5557,Z2069,Z2069⟩,⟨(R u126 Z3303 126),(R (R Z6999 u28 28) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z4534,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1560,Z5235,Z1560,Z1560⟩,⟨(R u48 (R u44 Z2255 44) 48),Z5682,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨Z3547,Z7320,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,(R Z7401 u28 28),(R u1 Z15 1)⟩,⟨Z873,Z4614,Z873,Z873⟩,⟨(R Z1604 u79 79),Z5262,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2344 u125 125),Z5731,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z267,Z3861,(R (R Z7766 u28 28) u116 116),Z267⟩,⟨(R u117 Z1064 117),Z4805,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1787,Z5368,Z1787,Z1787⟩,⟨Z2637,(R Z6682 u116 116),Z2637,Z2637⟩⟩,⟨⟨Z440,Z4203,Z440,Z440⟩,⟨(R u57 Z1250 57),(R Z4931 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u54 Z1930 54),Z5476,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z3032 57),(R Z6868 u119 119),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z597 u108 108),Z4387,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1428 84),(R Z5020 u78 78),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2131,Z5600,Z2131,Z2131⟩,⟨Z3375,Z7138,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,Z7458,(R u1 Z37 1)⟩,⟨(R u84 Z905 84),Z4691,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1646,Z5291,Z1646,Z1646⟩,⟨Z2415,Z5778,Z2415,Z2415⟩⟩,⟨⟨(R u7 Z309 7),Z3985,(R Z7801 u116 116),(R u7 Z309 7)⟩,⟨Z1114,Z4827,Z1114,Z1114⟩,⟨Z1817,Z5395,Z1817,Z1817⟩,⟨(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),Z6757,(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R Z487 u78 78),Z4251,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4953 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z1971 u118 118),Z5515,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6894,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z657,Z4446,Z657,Z657⟩,⟨(R (R Z1470 u30 30) u61 61),Z5194,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2202,Z5626,Z2202,Z2202⟩,⟨Z3430,Z7193,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R Z7590 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z948 84),(R Z4746 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1700 65),Z5325,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z5830,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4030,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z4849,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z1833 44),Z5429,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 (R (R (R Z2925 u116 116) u118 118) u119 119) 120),Z6784,(R u120 (R (R (R Z2925 u116 116) u118 118) u119 119) 120),(R u120 (R (R (R Z2925 u116 116) u118 118) u119 119) 120)⟩⟩,⟨⟨Z529,Z4295,Z529,Z529⟩,⟨(R Z1362 u28 28),(R Z4973 u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u71 Z2010 71),Z5537,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6936 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4491,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1533 126),Z5214,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u48 (R u44 Z2243 44) 48),Z5662,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨Z3503,Z7275,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3795,(R Z7704 u119 119),(R Z164 u20 20)⟩,⟨(R u84 Z1017 84),Z4785,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1751,Z5346,Z1751,Z1751⟩,⟨(R u54 Z2573 54),Z6082,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z387,(R Z4083 u78 78),Z387,Z387⟩,⟨(R u84 Z1213 84),Z4877,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1871,Z5449,Z1871,Z1871⟩,⟨(R u121 Z2961 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u44 Z561 44),Z4334,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1384,(R Z4994 u78 78),Z1384,Z1384⟩,⟨Z2083,Z5565,Z2083,Z2083⟩,⟨Z3321,(R Z7020 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z811,Z4550,Z811,Z811⟩,⟨Z1574,Z5239,Z1574,Z1574⟩,⟨(R u48 (R u44 Z2260 44) 48),Z5696,(R u48 (R u44 Z2260 44) 48),(R u48 (R u44 Z2260 44) 48)⟩,⟨Z3566,Z7332,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R Z7434 u28 28),(R u65 Z19 65)⟩,⟨(R Z885 u20 20),Z4627,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5268,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2380 126),Z5746,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z289,Z3866,Z7771,Z289⟩,⟨Z1077,Z4812,Z1077,Z1077⟩,⟨Z1791,Z5374,Z1791,Z1791⟩,⟨(R (R Z2661 u116 116) u119 119),Z6724,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩⟩,⟨⟨Z456,Z4210,Z456,Z456⟩,⟨(R u121 Z1270 121),(R Z4938 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u54 Z1940 54),Z5483,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z3046 121),(R Z6876 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z603,Z4414,Z603,Z603⟩,⟨Z1432,(R Z5027 u78 78),Z1432,Z1432⟩,⟨Z2180,Z5607,Z2180,Z2180⟩,⟨Z3385,(R Z7170 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R Z7466 u116 116),(R u1 Z41 1)⟩,⟨Z910,Z4730,Z910,Z910⟩,⟨Z1654,Z5305,Z1654,Z1654⟩,⟨Z2439,Z5790,Z2439,Z2439⟩⟩,⟨⟨(R u71 Z319 71),Z3991,Z7809,(R u71 Z319 71)⟩,⟨(R Z1126 u118 118),Z4832,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1821,Z5407,Z1821,Z1821⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),Z6766,(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩⟩,⟨⟨(R Z492 u78 78),Z4263,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1326,(R Z4957 u78 78),Z1326,Z1326⟩,⟨Z1977,Z5521,Z1977,Z1977⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6899 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4462,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1476,Z5198,Z1476,Z1476⟩,⟨Z2228,Z5638,Z2228,Z2228⟩,⟨Z3446,(R Z7217 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,Z7598,(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,Z4769,Z961,Z961⟩,⟨Z1706,Z5329,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5862,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4046,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z4857,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1837,Z5433,Z1837,Z1837⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6790,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨Z543,Z4310,Z543,Z543⟩,⟨(R Z1366 u28 28),(R Z4979 u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u71 Z2021 71),Z5543,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3259 u119 119) u125 125),Z6947,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z772,Z4507,Z772,Z772⟩,⟨(R u126 Z1544 126),Z5222,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u48 (R u44 Z2247 44) 48),Z5667,(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,⟨Z3519,Z7294,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3821,(R Z7738 u28 28),(R u84 Z183 84)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4789,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1755,Z5352,Z1755,Z1755⟩,⟨Z2596,Z6422,Z2596,Z2596⟩⟩,⟨⟨(R u1 Z398 1),(R Z4091 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),Z4892,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u117 Z1900 117),Z5455,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6853,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z575,Z4362,Z575,Z575⟩,⟨Z1388,(R Z5001 u78 78),Z1388,Z1388⟩,⟨(R u57 Z2095 57),Z5580,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,(R Z7058 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z828 1),Z4559,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1581,Z5246,Z1581,Z1581⟩,⟨Z2310,Z5707,Z2310,Z2310⟩,⟨Z3572,Z7346,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z7372,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z4586,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1590,Z5252,Z1590,Z1590⟩,⟨Z2323,Z5716,Z2323,Z2323⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,(R Z7749 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u53 53),Z4797,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1760,Z5358,Z1760,Z1760⟩,⟨Z2613,(R (R Z6562 u28 28) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z422 65),(R Z4114 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z4923 u78 78),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u117 Z1911 117),Z5465,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3019 57),Z6858,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z584,Z4374,Z584,Z584⟩,⟨Z1393,(R Z5010 u78 78),Z1393,Z1393⟩,⟨(R u121 Z2117 121),Z5590,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,Z7073,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,(R Z7447 u28 28),(R u65 Z27 65)⟩,⟨Z895,Z4647,Z895,Z895⟩,⟨Z1634,Z5277,Z1634,Z1634⟩,⟨(R u48 Z2402 48),Z5759,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3882,(R Z7785 u116 116),(R (R Z297 u69 69) u78 78)⟩,⟨(R u54 Z1092 54),Z4817,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1802,Z5382,Z1802,Z1802⟩,⟨Z2668,Z6741,Z2668,Z2668⟩⟩,⟨⟨Z469,Z4223,Z469,Z469⟩,⟨(R u121 Z1279 121),(R Z4943 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1954,Z5501,Z1954,Z1954⟩,⟨(R u121 Z3057 121),Z6887,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z644,Z4426,Z644,Z644⟩,⟨(R u84 Z1438 84),(R Z5042 u78 78),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2188 u108 108),Z5615,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3413,Z7179,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R Z7481 u116 116),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R Z4738 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1666 1),Z5315,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2451 u79 79) u112 112),Z5805,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩⟩,⟨⟨(R u71 Z332 71),Z4002,(R Z7830 u116 116),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z4839,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z1826 44),Z5419,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2843,Z6773,Z2843,Z2843⟩⟩,⟨⟨Z514,Z4274,Z514,Z514⟩,⟨Z1338,(R Z4965 u78 78),Z1338,Z1338⟩,⟨(R u7 Z1990 7),Z5527,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3206 126),Z6919,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4474,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1490,Z5207,Z1490,Z1490⟩,⟨Z2235,Z5652,Z2235,Z2235⟩,⟨Z3458,(R (R Z7255 u28 28) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3764,Z7615,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1001 84),Z4774,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1740,Z5338,Z1740,Z1740⟩,⟨(R u121 Z2548 121),Z6002,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4063 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,Z4866,Z1196,Z1196⟩,⟨Z1857,Z5441,Z1857,Z1857⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6817 u119 119),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z548,Z4322,Z548,Z548⟩,⟨Z1373,(R Z4985 u78 78),Z1373,Z1373⟩,⟨(R u120 Z2059 120),Z5551,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6993 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z779,Z4523,Z779,Z779⟩,⟨Z1556,Z5229,Z1556,Z1556⟩,⟨(R u44 Z2252 44),Z5678,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3531,Z7301,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R Z7390 u116 116),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z4599,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1600 u79 79),Z5258,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2334,Z5724,Z2334,Z2334⟩⟩,⟨⟨Z247,Z3858,(R Z7754 u28 28),Z247⟩,⟨(R u117 Z1056 117),Z4801,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1764,Z5364,Z1764,Z1764⟩,⟨Z2626,Z6634,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z430 65),Z4195,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z4927 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1925,Z5472,Z1925,Z1925⟩,⟨(R u57 Z3029 57),Z6864,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z594 u108 108),Z4382,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1425 84),(R Z5015 u78 78),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2125 121),Z5597,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3359,Z7098,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3647,(R (R Z7452 u28 28) u119 119),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z902 84),Z4686,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1640,Z5284,Z1640,Z1640⟩,⟨(R u48 Z2409 48),Z5767,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3974 u78 78),(R (R Z7796 u116 116) u119 119),(R u7 Z305 7)⟩,⟨Z1104,Z4824,Z1104,Z1104⟩,⟨Z1814,Z5389,Z1814,Z1814⟩,⟨(R (R Z2689 u20 20) u56 56),Z6750,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z481,Z4235,Z481,Z481⟩,⟨Z1296,(R Z4950 u78 78),Z1296,Z1296⟩,⟨Z1963,Z5510,Z1963,Z1963⟩,⟨Z3069,(R Z6891 u28 28),Z3069,Z3069⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4434,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1447,(R Z5050 u78 78),Z1447,Z1447⟩,⟨(R u44 Z2194 44),Z5620,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3425,Z7188,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R Z7550 u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z944 84),(R Z4742 u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1694 65),Z5319,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 (R u44 Z2461 44) 48),Z5816,(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩⟩,⟨⟨(R u7 Z336 7),Z4014,(R Z7846 u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z4844,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1830,Z5423,Z1830,Z1830⟩,⟨(R Z2850 u56 56),Z6779,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z519,Z4283,Z519,Z519⟩,⟨Z1355,(R Z4969 u78 78),Z1355,Z1355⟩,⟨(R u7 Z1996 7),Z5533,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3228,Z6926,Z3228,Z3228⟩⟩,⟨⟨(R u7 Z720 7),Z4482,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1498 u125 125),Z5211,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2239 u108 108),Z5657,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3498,(R Z7264 u119 119),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z156,Z3789,(R Z7631 u119 119),Z156⟩,⟨(R u84 Z1008 84),Z4782,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1746,Z5342,Z1746,Z1746⟩,⟨(R u54 Z2561 54),(R Z6062 u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4074 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z4871,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5445,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2955 121),(R Z6842 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u44 Z555 44),Z4329,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1378,(R Z4991 u78 78),Z1378,Z1378⟩,⟨(R u120 Z2072 120),Z5558,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7007 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u112 112),Z4535,(R (R (R Z807 u78 78) u79 79) u112 112),(R (R (R Z807 u78 78) u79 79) u112 112)⟩,⟨Z1562,Z5236,Z1562,Z1562⟩,⟨(R u44 Z2256 44),Z5685,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3550,Z7324,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,(R Z7413 u28 28),(R u1 Z16 1)⟩,⟨Z881,Z4615,Z881,Z881⟩,⟨(R Z1605 u79 79),Z5263,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2345 u125 125),Z5741,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z269,Z3862,(R (R Z7767 u28 28) u119 119),Z269⟩,⟨(R u117 Z1067 117),Z4807,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1788,Z5371,Z1788,Z1788⟩,⟨Z2655,Z6713,Z2655,Z2655⟩⟩,⟨⟨Z450,Z4205,Z450,Z450⟩,⟨(R u57 Z1251 57),(R Z4935 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1931,Z5479,Z1931,Z1931⟩,⟨(R u57 Z3033 57),Z6869,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z598 u108 108),Z4391,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1429 84),(R Z5021 u78 78),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2136,Z5602,Z2136,Z2136⟩,⟨Z3376,Z7153,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R Z7459 u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z906 84),Z4702,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1649,Z5298,Z1649,Z1649⟩,⟨Z2417,Z5781,Z2417,Z2417⟩⟩,⟨⟨(R u7 Z314 7),Z3986,(R Z7802 u119 119),(R u7 Z314 7)⟩,⟨Z1119,Z4828,Z1119,Z1119⟩,⟨Z1818,Z5396,Z1818,Z1818⟩,⟨(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),Z6761,(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R Z488 u78 78),Z4255,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4954 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z1974 u118 118),Z5516,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z3119 u116 116),Z6895,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z663,Z4447,Z663,Z663⟩,⟨(R (R Z1471 u30 30) u61 61),Z5195,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2207,Z5627,Z2207,Z2207⟩,⟨Z3441,Z7195,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R Z7594 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z950 84),(R Z4749 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1701 65),Z5326,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z5837,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z341 7),Z4031,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z4850,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1834,Z5430,Z1834,Z1834⟩,⟨(R u120 (R (R (R Z2926 u116 116) u118 118) u119 119) 120),Z6785,(R u120 (R (R (R Z2926 u116 116) u118 118) u119 119) 120),(R u120 (R (R (R Z2926 u116 116) u118 118) u119 119) 120)⟩⟩,⟨⟨Z535,Z4305,Z535,Z535⟩,⟨(R Z1363 u28 28),(R Z4974 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u71 Z2012 71),Z5540,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6937,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z758,Z4494,Z758,Z758⟩,⟨(R u126 Z1535 126),Z5216,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2244 44),Z5663,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3505,(R Z7276 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3799,(R Z7716 u116 116),(R Z165 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4786,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1752,Z5347,Z1752,Z1752⟩,⟨Z2576,(R Z6094 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u1 Z389 1),(R Z4086 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z4881,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R Z1894 u53 53),Z5452,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2962 121),Z6848,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u44 Z564 44),Z4339,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1385,(R Z4996 u78 78),Z1385,Z1385⟩,⟨(R u57 Z2086 57),Z5575,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3322,(R Z7021 u119 119),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z814 1),Z4551,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1577,Z5241,Z1577,Z1577⟩,⟨(R u48 (R u44 Z2261 44) 48),Z5697,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨Z3568,(R Z7333 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z7442 u116 116),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),Z4631,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5269,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2382 126),Z5752,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z292,Z3868,(R Z7774 u116 116),Z292⟩,⟨(R u54 Z1080 54),Z4813,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1793,Z5376,Z1793,Z1793⟩,⟨(R (R Z2662 u116 116) u119 119),Z6731,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩⟩,⟨⟨Z457,Z4211,Z457,Z457⟩,⟨(R u121 Z1271 121),(R Z4939 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u54 Z1943 54),Z5486,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z3047 121),(R Z6881 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z609,Z4415,Z609,Z609⟩,⟨(R u84 Z1434 84),(R Z5028 u78 78),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2183 u108 108),Z5608,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3386,Z7173,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,Z7469,(R u1 Z43 1)⟩,⟨Z915,Z4731,Z915,Z915⟩,⟨Z1655,Z5306,Z1655,Z1655⟩,⟨Z2441,Z5791,Z2441,Z2441⟩⟩,⟨⟨(R u71 Z321 71),Z3995,(R Z7810 u116 116),(R u71 Z321 71)⟩,⟨(R Z1127 u118 118),Z4833,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1822,Z5410,Z1822,Z1822⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6767,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z493,Z4265,Z493,Z493⟩,⟨Z1328,(R Z4958 u78 78),Z1328,Z1328⟩,⟨(R u7 Z1981 7),Z5522,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3200 126),(R Z6900 u119 119),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4463,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1479,Z5199,Z1479,Z1479⟩,⟨Z2230,Z5641,Z2230,Z2230⟩,⟨Z3451,Z7218,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,Z7602,(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z4770,Z969,Z969⟩,⟨Z1712,Z5330,Z1712,Z1712⟩,⟨(R u121 Z2541 121),Z5868,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4047,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z4858,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z1838 44),Z5434,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u57 Z2940 57),(R Z6791 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4311,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1368,(R Z4980 u78 78),Z1368,Z1368⟩,⟨Z2030,Z5545,Z2030,Z2030⟩,⟨(R Z3260 u125 125),(R Z6949 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u48 Z773 48),Z4510,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R Z1547 u78 78),Z5223,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u48 (R u44 Z2248 44) 48),Z5670,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨Z3521,Z7295,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3823,(R (R Z7739 u28 28) u116 116),(R u84 Z184 84)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4790,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1756,Z5353,Z1756,Z1756⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6446 u119 119),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4097 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z4893,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1902,Z5458,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6854 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z577,Z4363,Z577,Z577⟩,⟨Z1389,(R Z5002 u78 78),Z1389,Z1389⟩,⟨(R u57 Z2097 57),Z5586,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3333,Z7061,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z840 65),Z4567,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1583,Z5247,Z1583,Z1583⟩,⟨(R (R Z2316 u46 46) u61 61),Z5708,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3574,Z7347,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R Z7375 u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z4587,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1592,Z5253,Z1592,Z1592⟩,⟨Z2325,Z5719,Z2325,Z2325⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,(R Z7751 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,Z4798,Z1051,Z1051⟩,⟨Z1761,Z5361,Z1761,Z1761⟩,⟨Z2619,Z6602,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z424 65),(R Z4115 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z4924 u78 78),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u117 Z1914 117),Z5467,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3020 57),Z6860,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z586,Z4375,Z586,Z586⟩,⟨(R u84 Z1422 84),(R Z5011 u78 78),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2119 121),Z5592,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,Z7075,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7448 u28 28),(R u65 Z31 65)⟩,⟨Z897,Z4674,Z897,Z897⟩,⟨Z1637,Z5279,Z1637,Z1637⟩,⟨(R u48 Z2403 48),Z5760,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u7 Z302 7),Z3883,Z7788,(R u7 Z302 7)⟩,⟨(R u54 Z1095 54),Z4818,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1805,Z5384,Z1805,Z1805⟩,⟨Z2669,Z6743,Z2669,Z2669⟩⟩,⟨⟨Z470,Z4229,Z470,Z470⟩,⟨(R u121 Z1280 121),(R Z4944 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1955,Z5502,Z1955,Z1955⟩,⟨(R u121 Z3058 121),Z6888,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),Z4427,(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨Z1439,(R Z5045 u78 78),Z1439,Z1439⟩,⟨Z2189,Z5616,Z2189,Z2189⟩,⟨Z3415,Z7181,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R Z7486 u116 116),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R Z4739 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1672 1),Z5316,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2452 u79 79) u112 112),Z5806,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4003,(R Z7831 u119 119),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u7 Z1137 7),Z4840,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z1827 44),Z5420,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2847 u53 53) u56 56),Z6774,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨Z515,Z4275,Z515,Z515⟩,⟨Z1339,(R Z4966 u78 78),Z1339,Z1339⟩,⟨(R u7 Z1992 7),Z5530,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3209 126),Z6920,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4477,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1495 u125 125),Z5208,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2236 u108 108),Z5653,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3472,Z7258,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,(R Z7616 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),Z4775,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1741,Z5339,Z1741,Z1741⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6010,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4067 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u20 20),Z4867,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5442,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z2949 121),(R Z6839 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u44 Z550 44),Z4323,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1375,(R Z4986 u78 78),Z1375,Z1375⟩,⟨(R u120 Z2062 120),Z5553,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 Z3294 126),(R Z6995 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z801,Z4530,Z801,Z801⟩,⟨Z1557,Z5233,Z1557,Z1557⟩,⟨(R u48 (R u44 Z2253 44) 48),Z5679,(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,⟨Z3545,Z7302,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3606,(R Z7391 u119 119),(R u1 Z13 1)⟩,⟨Z859,Z4602,Z859,Z859⟩,⟨(R Z1602 u79 79),Z5259,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2336,Z5726,Z2336,Z2336⟩⟩,⟨⟨Z258,Z3859,(R (R Z7761 u28 28) u116 116),Z258⟩,⟨(R u117 Z1058 117),Z4802,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1765,Z5365,Z1765,Z1765⟩,⟨Z2632,(R Z6646 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z431 65),Z4199,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z4928 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u54 Z1927 54),Z5473,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z3030 57),Z6866,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z595 u108 108),Z4383,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1426,(R Z5016 u78 78),Z1426,Z1426⟩,⟨(R u121 Z2126 121),Z5598,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,Z7112,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z7454,Z35⟩,⟨(R u84 Z903 84),Z4687,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1641,Z5286,Z1641,Z1641⟩,⟨(R u48 Z2411 48),Z5774,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3975 u78 78),Z7797,(R u7 Z306 7)⟩,⟨Z1105,Z4825,Z1105,Z1105⟩,⟨Z1815,Z5391,Z1815,Z1815⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6754 u28 28),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z482,Z4246,Z482,Z482⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4951 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z1965,Z5511,Z1965,Z1965⟩,⟨Z3071,Z6892,Z3071,Z3071⟩⟩,⟨⟨Z653,Z4435,Z653,Z653⟩,⟨Z1461,(R Z5056 u78 78),Z1461,Z1461⟩,⟨(R u44 Z2196 44),Z5623,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3427,Z7191,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R Z7559 u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z945 84),(R Z4743 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1695 65),Z5321,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u48 Z2463 48),Z5826,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u7 Z337 7),Z4026,(R (R Z7852 u116 116) u119 119),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z4847,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1831,Z5425,Z1831,Z1831⟩,⟨(R Z2851 u53 53),Z6782,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z522,Z4290,Z522,Z522⟩,⟨Z1358,(R Z4970 u78 78),Z1358,Z1358⟩,⟨(R u7 Z1997 7),Z5534,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3231,Z6927,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z722 7),Z4489,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1499 u125 125),Z5212,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2240 u108 108),Z5658,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3500,Z7265,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3792,(R Z7649 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z1010 84),Z4783,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1749,Z5343,Z1749,Z1749⟩,⟨(R u54 Z2566 54),Z6070,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4079 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1209 84),Z4874,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5446,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2956 121),(R Z6843 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z557,Z4330,Z557,Z557⟩,⟨Z1379,(R Z4992 u78 78),Z1379,Z1379⟩,⟨(R u120 Z2075 120),Z5560,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3318,Z7009,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u112 112),Z4546,(R (R (R Z808 u78 78) u79 79) u112 112),(R (R (R Z808 u78 78) u79 79) u112 112)⟩,⟨Z1563,Z5237,Z1563,Z1563⟩,⟨(R u44 Z2258 44),Z5686,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3563,Z7327,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,Z7414,(R u1 Z17 1)⟩,⟨Z882,Z4618,Z882,Z882⟩,⟨Z1606,Z5266,Z1606,Z1606⟩,⟨(R Z2346 u125 125),Z5742,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z270,Z3863,(R (R (R Z7768 u28 28) u116 116) u119 119),Z270⟩,⟨(R Z1070 u69 69),Z4808,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1789,Z5372,Z1789,Z1789⟩,⟨Z2659,Z6715,Z2659,Z2659⟩⟩,⟨⟨Z452,Z4206,Z452,Z452⟩,⟨(R u121 Z1265 121),(R Z4936 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u54 Z1934 54),Z5480,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3034 57),(R Z6872 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,Z4399,Z599,Z599⟩,⟨Z1430,(R Z5023 u78 78),Z1430,Z1430⟩,⟨(R u44 Z2151 44),Z5603,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3382,(R Z7156 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R Z7460 u119 119),(R u1 Z39 1)⟩,⟨Z908,Z4703,Z908,Z908⟩,⟨Z1651,Z5301,Z1651,Z1651⟩,⟨Z2427,Z5782,Z2427,Z2427⟩⟩,⟨⟨(R u7 Z315 7),Z3987,Z7803,(R u7 Z315 7)⟩,⟨(R Z1124 u118 118),Z4829,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1819,Z5403,Z1819,Z1819⟩,⟨(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R Z6762 u116 116),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R Z489 u78 78),Z4259,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1320,(R Z4955 u78 78),Z1320,Z1320⟩,⟨(R Z1975 u118 118),Z5519,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3120 u108 108),Z6896,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z673 u30 30),Z4450,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5196,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2215,Z5630,Z2215,Z2215⟩,⟨Z3443,Z7199,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z87,Z3741,(R (R Z7595 u28 28) u116 116),Z87⟩,⟨(R u84 Z952 84),(R Z4750 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1703 65),Z5327,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z5855,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4042,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z4853,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z1835 44),Z5431,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 (R (R (R Z2927 u116 116) u118 118) u119 119) 120),Z6786,(R u120 (R (R (R Z2927 u116 116) u118 118) u119 119) 120),(R u120 (R (R (R Z2927 u116 116) u118 118) u119 119) 120)⟩⟩,⟨⟨(R Z540 u79 79),Z4306,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1364 u28 28),(R Z4977 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u71 Z2016 71),Z5541,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3247,Z6939,Z3247,Z3247⟩⟩,⟨⟨Z770,Z4495,Z770,Z770⟩,⟨(R u126 Z1539 126),Z5220,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u44 Z2245 44),Z5664,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3506,(R Z7285 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3800,(R Z7734 u28 28),(R Z166 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4787,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1753,Z5350,Z1753,Z1753⟩,⟨(R u54 Z2579 54),Z6206,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4087 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1217 120),Z4882,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z1897 u53 53),Z5453,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2963 121),Z6849,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z573,Z4346,Z573,Z573⟩,⟨Z1386,(R Z4997 u78 78),Z1386,Z1386⟩,⟨(R u57 Z2089 57),Z5576,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,Z7038,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z817 1),Z4554,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1579,Z5242,Z1579,Z1579⟩,⟨(R u44 Z2262 44),Z5700,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3569,Z7337,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R Z7444 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),Z4642,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5271,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 Z2391 126),Z5753,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3875,Z7777,(R (R Z294 u69 69) u78 78)⟩,⟨(R u54 Z1083 54),Z4814,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1794,Z5377,Z1794,Z1794⟩,⟨(R Z2663 u116 116),Z6732,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z459,Z4213,Z459,Z459⟩,⟨(R u121 Z1274 121),(R Z4940 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1946 u46 46),Z5487,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z3048 121),Z6884,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z620,Z4419,Z620,Z620⟩,⟨(R u84 Z1435 84),(R Z5030 u78 78),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2185 u108 108),Z5609,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3388,Z7175,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,Z7471,(R u1 Z44 1)⟩,⟨Z917,(R Z4734 u78 78),Z917,Z917⟩,⟨Z1656,Z5312,Z1656,Z1656⟩,⟨Z2444,Z5794,Z2444,Z2444⟩⟩,⟨⟨(R u71 Z322 71),Z3998,(R Z7815 u116 116),(R u71 Z322 71)⟩,⟨(R Z1128 u118 118),Z4836,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u44 Z1823 44),Z5411,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6769 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z499,Z4266,Z499,Z499⟩,⟨Z1331,(R Z4960 u78 78),Z1331,Z1331⟩,⟨(R u7 Z1984 7),Z5523,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3202 126),Z6902,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4466,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1481,Z5202,Z1481,Z1481⟩,⟨Z2232,Z5642,Z2232,Z2232⟩,⟨Z3452,Z7220,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R Z7603 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),Z4771,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1726,Z5331,Z1726,Z1726⟩,⟨(R u121 Z2542 121),Z5954,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4055 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z4859,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1845,Z5435,Z1845,Z1845⟩,⟨(R u57 Z2941 57),(R Z6808 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4313,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1369,(R Z4981 u78 78),Z1369,Z1369⟩,⟨(R u48 Z2041 48),Z5546,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3261 u119 119) u125 125),Z6964,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨(R u48 Z774 48),Z4511,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1553,Z5224,Z1553,Z1553⟩,⟨(R u48 (R u44 Z2249 44) 48),Z5671,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3522,(R Z7297 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3824,(R Z7741 u28 28),(R u84 Z186 84)⟩,⟨Z1023,Z4791,Z1023,Z1023⟩,⟨Z1757,Z5354,Z1757,Z1757⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6538 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4098 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,Z4897,Z1222,Z1222⟩,⟨(R u117 Z1903 117),Z5459,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6855 u119 119),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z578,Z4366,Z578,Z578⟩,⟨Z1390,(R Z5003 u78 78),Z1390,Z1390⟩,⟨(R u57 Z2100 57),Z5587,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3339,Z7063,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z843 65),Z4571,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1584,Z5248,Z1584,Z1584⟩,⟨(R (R Z2318 u46 46) u61 61),Z5709,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3575,(R Z7353 u28 28),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39150 ok39150)
