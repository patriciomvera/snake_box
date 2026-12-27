import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s39342 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 7674566185375712411656) (lf 57349)) (node (lf 35736342749209) (lf 1035945571368353878) (lf 7453277323980437848090) (lf 35736342749209)) (node (lf 15235375299) (lf 105565196386356) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 8855491123045232099428) (lf 1859683) (lf 1859683))) (node (node (lf 9740205143287027277830) (lf 3162479) (lf 855765302456254476) (lf 9740205143287027277830)) (node (lf 1368103) (lf 774702707247513624) (lf 7969903257133114802212) (lf 1368103)) (node (lf 15772278987) (lf 963880277192015930) (lf 15772278987) (lf 15772278987)) (node (lf 1126030764498763978) (lf 134702926299156) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 11879456909) (lf 1035913685262712860) (lf 7969669061156398088212) (lf 11879456909)) (node (lf 3288719399) (lf 7379472334386467536924) (lf 122058542137414) (lf 3288719399)) (node (lf 5839151123) (lf 981890280339488832) (lf 5839151123) (lf 5839151123)) (node (lf 1728691) (lf 1103489671985922086) (lf 1728691) (lf 1728691))) (node (node (lf 10330573015638421438472) (lf 131948912001035) (lf 6493974572352735019030) (lf 10330573015638421438472)) (node (lf 3422871575) (lf 1080949680932519964) (lf 3422871575) (lf 3422871575)) (node (lf 6376087627) (lf 128657893703776) (lf 6376087627) (lf 6376087627)) (node (lf 3293449) (lf 1130522267282505802) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335429) (lf 3522881) (lf 7674593206973476683784) (lf 1335429)) (node (lf 123708011454621) (lf 1026943867054456843) (lf 6494001599448057430048) (lf 123708011454621)) (node (lf 47834058006599) (lf 117659824472116) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778806309) (lf 1130485978969063432) (lf 6778806309) (lf 6778806309))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 6051225687487578062860) (lf 80999653353768227677749252)) (node (lf 1351817) (lf 105563317338136) (lf 936839987327451174) (lf 1351817)) (node (lf 1695823) (lf 1035947767908483130) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 134700241305622) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403094675) (lf 11543863340) (lf 855771900062990356) (lf 10403094675)) (node (lf 1450033) (lf 963856087936090140) (lf 8191291225207982391364) (lf 1450033)) (node (lf 52232641470487) (lf 9150666030031676768320) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130791) (lf 1103489672254357546) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563942553) (lf 1080969471201902599) (lf 7453232285785140805654) (lf 14563942553)) (node (lf 32439015923739) (lf 7379562415175108132908) (lf 32439015923739) (lf 32439015923739)) (node (lf 191321466421276) (lf 136355548954736) (lf 191321466421276) (lf 191321466421276)) (node (lf 3277077) (lf 7231754255613330292744) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 104462732017672) (lf 2483101701)) (node (lf 11208532131) (lf 125353386295396) (lf 882793492593016864) (lf 11208532131)) (node (lf 40136939708425) (lf 8486484157588052852788) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526567) (lf 1130514566271811592) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253969) (lf 702645113813434392) (lf 855775198061051916) (lf 253969)) (node (lf 129204361715875) (lf 126454038577176) (lf 1071961176328224810) (lf 129204361715875)) (node (lf 16040714443) (lf 126452293746746) (lf 16040714443) (lf 16040714443)) (node (lf 7584210993) (lf 1103473178908606496) (lf 7584210993) (lf 7584210993))) (node (node (lf 99516339658901) (lf 900818890580885556) (lf 6494019607249497178132) (lf 99516339658901)) (node (lf 11879686289) (lf 864776898818342940) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568621101206) (lf 8486529204579442917448) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2007229) (lf 1130517867491098672) (lf 2007229) (lf 2007229))) (node (node (lf 1286173) (lf 1053952273028038728) (lf 972881983183716374) (lf 1286173)) (node (lf 1564846) (lf 126455380754476) (lf 1564846) (lf 1564846)) (node (lf 122610245099727) (lf 1117010363788755030) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211553) (lf 666607516339306504) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 1071931485487415304) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 136348502573176) (lf 747687702794911780) (lf 10773132750418740527108)) (node (lf 119311039013061) (lf 9150639001836842729524) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121000009) (lf 1103478675124649996) (lf 8121000009) (lf 8121000009))) (node (node (lf 1695919) (lf 1080947482513244184) (lf 7453367388276404027404) (lf 1695919)) (node (lf 103915728511147) (lf 8855446045267516456984) (lf 972874282441424944) (lf 103915728511147)) (node (lf 123709085573321) (lf 123158187999296) (lf 123709085573321) (lf 123709085573321)) (node (lf 679987) (lf 1130496975964553252) (lf 679987) (lf 679987))) (node (node (lf 963853893275631750) (lf 109960491499578) (lf 7969876226739257507860) (lf 963853893275631750)) (node (lf 12148170899) (lf 9150548916650155622428) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930391) (lf 123159664394326) (lf 136904298930391) (lf 136904298930391)) (node (lf 3219847) (lf 1103492972534120516) (lf 3219847) (lf 3219847))) (node (node (lf 88521223348365) (lf 15301640203) (lf 8781623039076013375510) (lf 88521223348365)) (node (lf 106115557105825) (lf 1035922480751755308) (lf 106115557105825) (lf 106115557105825)) (node (lf 12986944728738332016672) (lf 1117012562812010586) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3309867) (lf 7969669054559328321544) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548869) (lf 3522871) (lf 6493992579054663139336) (lf 548869)) (node (lf 35736342700049) (lf 1008926172627337306) (lf 972881983452151834) (lf 35736342700049)) (node (lf 11953940559313576148996) (lf 8486367063997741006900) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 106993846205060452603936802) (lf 1080989263351119972) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 13490135177) (lf 3342703) (lf 7674512144379207122956) (lf 13490135177)) (node (lf 10847144907794593103878) (lf 7896017195049270280216) (lf 7453250308979743342630) (lf 10847144907794593103878)) (node (lf 129207314800843) (lf 14362001466) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444022773874507946) (lf 1103496267847827476) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14026940553) (lf 1080949681804935196) (lf 6125012668180596998164) (lf 14026940553)) (node (lf 7449468967) (lf 9150359765465805717532) (lf 999910180702109770) (lf 7449468967)) (node (lf 14430134467) (lf 9150593972437638709312) (lf 14430134467) (lf 14430134467)) (node (lf 2007221) (lf 1130514568285077542) (lf 2007221) (lf 2007221))) (node (node (lf 88520954929289) (lf 8456192011) (lf 7674566193072293806102) (lf 88520954929289)) (node (lf 170432221560854) (lf 98967589650476) (lf 170432221560854) (lf 170432221560854)) (node (lf 52232909905947) (lf 126459138850916) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244301) (lf 1130525566220091472) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3162439) (lf 6494019600652427411464) (lf 1335431)) (node (lf 864779649611399312) (lf 1117015860944044039) (lf 7674593220167616217120) (lf 864779649611399312)) (node (lf 56630151012419) (lf 126455917625396) (lf 56630151012419) (lf 56630151012419)) (node (lf 134155788370116) (lf 1103472077786349576) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 9887652997285959254020) (lf 3219847) (lf 7453178237092054122508) (lf 9887652997285959254020)) (node (lf 32438747504683) (lf 8633941001194523066392) (lf 7969903258232626429990) (lf 32438747504683)) (node (lf 7449747535) (lf 119855223881786) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058063) (lf 1103500666028621846) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013723795) (lf 1026915279751708683) (lf 7969714097152671875092) (lf 12013723795)) (node (lf 62126769446929) (lf 1035913683047759900) (lf 972891874627551302) (lf 62126769446929)) (node (lf 103367511432038939215151126) (lf 123158724870216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147481) (lf 1130517867088445482) (lf 8121147481) (lf 8121147481))) (node (node (lf 32437673631771) (lf 105562176995392) (lf 6494019608349008805910) (lf 32437673631771)) (node (lf 1414162721943142426) (lf 8633941012189639344172) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701911) (lf 8855419057754612645974) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227927) (lf 7969624018563054534664) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483200005) (lf 3227987) (lf 999903580008464392) (lf 2483200005)) (node (lf 11476983971) (lf 1080990363466727526) (lf 8191237162221244547104) (lf 11476983971)) (node (lf 5973286983) (lf 8412724202890844700724) (lf 5973286983) (lf 5973286983)) (node (lf 130857387704486) (lf 1130522262853320712) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 647179) (lf 810731505138958360) (lf 855777397084340236) (lf 647179)) (node (lf 1053936882281627786) (lf 10201579544) (lf 972870983906541610) (lf 1053936882281627786)) (node (lf 53331750412361) (lf 131949851967546) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363537) (lf 1130500274231050272) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 810733705035423890) (lf 12080734260) (lf 855780696156143636) (lf 810733705035423890)) (node (lf 12953460881) (lf 9150485866255372320796) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769431) (lf 1026930674659786824) (lf 66526963769431) (lf 66526963769431)) (node (lf 210015244697694) (lf 1103512762401538096) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 15944730714125) (lf 1117002668079775816) (lf 7453367393773962166294) (lf 15944730714125)) (node (lf 175926222913568) (lf 11543756844) (lf 175926222913568) (lf 175926222913568)) (node (lf 123160269340878) (lf 9150593986731289870426) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195173) (lf 8191020976244990836744) (lf 3195173) (lf 3195173)))) (node (node (node (lf 188423) (lf 3342691) (lf 8781559980984648679432) (lf 188423)) (node (lf 12148056227) (lf 8043483061248158040088) (lf 7969759141945038684196) (lf 12148056227)) (node (lf 118761216090308) (lf 1116991672091082804) (lf 118761216090308) (lf 118761216090308)) (node (lf 1621361844068073544) (lf 134699570216972) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 2214731789) (lf 774704907143184412) (lf 1071933684510670860) (lf 2214731789)) (node (lf 103915460059277) (lf 8634103130781108699160) (lf 7969930285327948841008) (lf 103915460059277)) (node (lf 14027399313) (lf 131954281152576) (lf 14027399313) (lf 14027399313)) (node (lf 2007267) (lf 1103489671851704356) (lf 2007267) (lf 2007267))) (node (node (lf 18143619768341) (lf 117656804573242) (lf 999880487445512212) (lf 18143619768341)) (node (lf 169328347856932) (lf 8412724189696705167388) (lf 169328347856932) (lf 169328347856932)) (node (lf 136903762043033) (lf 131955757547606) (lf 136903762043033) (lf 136903762043033)) (node (lf 3285391) (lf 1130522266879852612) (lf 3285391) (lf 3285391))) (node (node (lf 720662262378037388) (lf 16107044871) (lf 855771900465643546) (lf 720662262378037388)) (node (lf 141300197630113) (lf 9150666019036560490540) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345490641) (lf 1026943868799320160) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440941) (lf 855768600722751496) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548875) (lf 3473723) (lf 7453223270889304653832) (lf 548875)) (node (lf 87046200935750735069642768) (lf 1035947770123173978) (lf 936833390257684506) (lf 87046200935750735069642768)) (node (lf 15369543875) (lf 109963242962996) (lf 15369543875) (lf 15369543875)) (node (lf 15369789603) (lf 1080990362862747750) (lf 15369789603) (lf 15369789603))) (node (node (lf 221195) (lf 3391859) (lf 5682272791614206427148) (lf 221195)) (node (lf 11879637157) (lf 8855247886883911794712) (lf 104464745283622) (lf 11879637157)) (node (lf 14027415693) (lf 15435874362) (lf 14027415693) (lf 14027415693)) (node (lf 69826572574823) (lf 1103466581167652886) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7674638256168252833928) (lf 1116978478823964700) (lf 693635711173345300) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 8264952078723155656732) (lf 999917877283504216) (lf 16040468655)) (node (lf 981902380672499858) (lf 8855464081656258527296) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 1130522264866586662) (lf 8121147479) (lf 8121147479))) (node (node (lf 119307280507017) (lf 12885426187) (lf 6125057705276382412822) (lf 119307280507017)) (node (lf 16711688373) (lf 8486313016404165951532) (lf 16711688373) (lf 16711688373)) (node (lf 1126021967331868874) (lf 15301853284) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244303) (lf 5534653800828964536328) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3293511) (lf 7969759126551875895304) (lf 1597579)) (node (lf 1008911880453030032) (lf 123154631475296) (lf 7453250305681208459296) (lf 1008911880453030032)) (node (lf 98531217785703672605851654) (lf 12080627764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1103478674856214536) (lf 1892455) (lf 1892455))) (node (node (lf 11611021453) (lf 3408255) (lf 855771899526119436) (lf 11611021453)) (node (lf 58827831861283) (lf 8265042148516679974936) (lf 8781650069469870669862) (lf 58827831861283)) (node (lf 6375989319) (lf 1117015860944044090) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913796814) (lf 1130500273828397082) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7748434236364146507923) (lf 1080958476085461003) (lf 6493992585651732906004) (lf 7748434236364146507923)) (node (lf 11216124835161333661712) (lf 7379562406379015110684) (lf 1071978764487606342) (lf 11216124835161333661712)) (node (lf 135804653084887) (lf 131954818023496) (lf 135804653084887) (lf 135804653084887)) (node (lf 17249018073) (lf 134702926528560) (lf 17249018073) (lf 17249018073))) (node (node (lf 50031738740763) (lf 13422362635) (lf 855780696290361366) (lf 50031738740763)) (node (lf 12685058221) (lf 109962706092076) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 9150593984532266614870) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424537) (lf 5682263782215928414216) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3277145) (lf 7674728314962298044424) (lf 10000343173)) (node (lf 15235113123) (lf 126452897923174) (lf 999887084515278880) (lf 15235113123)) (node (lf 44535120437257) (lf 1008905281033994292) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584145509) (lf 1103463281961631756) (lf 7584145509) (lf 7584145509))) (node (node (lf 1187979) (lf 10201686040) (lf 855780695619272716) (lf 1187979)) (node (lf 26941055131661) (lf 8634040080386325397528) (lf 8191264189316566958122) (lf 26941055131661)) (node (lf 12396716473473078771784) (lf 8043681241621995257920) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140753663541456) (lf 1103492970118201376) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1237015) (lf 1080962875676033076) (lf 882809990501924884) (lf 1237015)) (node (lf 8855301943827497320592) (lf 123155772080156) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426882073) (lf 1035937873914544200) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249018049) (lf 134703731949642) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214830093) (lf 14362001419) (lf 909809593067552790) (lf 2214830093)) (node (lf 12953575601) (lf 8634058105779951190060) (lf 12953575601) (lf 12953575601)) (node (lf 6510338129) (lf 8634112174264247173210) (lf 6510338129) (lf 6510338129)) (node (lf 3227943) (lf 6124994647185017716744) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1237127) (lf 3228009) (lf 8781623031379431981064) (lf 1237127)) (node (lf 11611185285) (lf 702645113209454616) (lf 909831589339938852) (lf 11611185285)) (node (lf 972891882211803272) (lf 1008911876090232890) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 61030076604459) (lf 1103500665357533196) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473609) (lf 10469212171) (lf 6051207677487115059220) (lf 3288473609)) (node (lf 103915460010125) (lf 8855473066865280729112) (lf 107764890779716) (lf 103915460010125)) (node (lf 132506252353737) (lf 8265105220901695832128) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023651) (lf 1103496268921569316) (lf 2023651) (lf 2023651))) (node (node (lf 48930482233367) (lf 123151745237003) (lf 8191264177221939052564) (lf 48930482233367)) (node (lf 12685058227) (lf 8486529180390187106332) (lf 12685058227) (lf 12685058227)) (node (lf 1117015867454570696) (lf 125358956118106) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3482023) (lf 134704133701702) (lf 3482023) (lf 3482023))) (node (node (lf 846764701413179532) (lf 16644104312) (lf 738675005982015514) (lf 846764701413179532)) (node (lf 5033730115) (lf 12080070708) (lf 5033730115) (lf 5033730115)) (node (lf 123709622460577) (lf 9150639026026098540640) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244337) (lf 6051252706886319079432) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 855775197792616456) (lf 77978150488493595035746308)) (node (lf 106113677893785) (lf 119855828156506) (lf 6125057710773940551712) (lf 106113677893785)) (node (lf 15369543813) (lf 8486403092794760036404) (lf 15369543813) (lf 15369543813)) (node (lf 15772442819) (lf 1117024657439916144) (lf 15772442819) (lf 15772442819))) (node (node (lf 1269899) (lf 3252619) (lf 675616914617319436) (lf 1269899)) (node (lf 11879637129) (lf 10201022488) (lf 1071961176059789350) (lf 11879637129)) (node (lf 114362766885004) (lf 1032250) (lf 114362766885004) (lf 114362766885004)) (node (lf 69826438324303) (lf 1130500273559961622) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5570207763) (lf 864785695783780396) (lf 6051252713483388846100) (lf 5570207763)) (node (lf 12819226791) (lf 9150395794262824747036) (lf 972885277557702724) (lf 12819226791)) (node (lf 52232775721031) (lf 9150620994035402981440) (lf 52232775721031) (lf 52232775721031)) (node (lf 1040503) (lf 1130534359494672422) (lf 1040503) (lf 1040503))) (node (node (lf 119307280490633) (lf 1026926277485690944) (lf 7453223278585886048278) (lf 119307280490633)) (node (lf 2040001) (lf 11543199788) (lf 2040001) (lf 2040001)) (node (lf 9224371956382669815962) (lf 15436071014) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490065) (lf 6124949611188743929864) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 7453277314084833198088) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 1080989262411497483) (lf 909831589071503392) (lf 2886000675)) (node (lf 1646665) (lf 8855401024664405458996) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1103489669972656136) (lf 7449927719) (lf 7449927719))) (node (node (lf 11611119757) (lf 3539327) (lf 855774098549407756) (lf 11611119757)) (node (lf 90068884532267569981440010) (lf 117657945423896) (lf 104465013719082) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 1117018059967332410) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317645164718) (lf 1130514567479771162) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10182728842672787832836) (lf 94566456066055) (lf 855775198597922836) (lf 10182728842672787832836)) (node (lf 12953460911) (lf 8412580074508629049372) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568621101266) (lf 8486484168583169130568) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2105595) (lf 138000521019440) (lf 2105595) (lf 2105595))) (node (node (lf 85772310036618) (lf 981894679258415176) (lf 882809990636142614) (lf 85772310036618)) (node (lf 12886466734) (lf 117659287601196) (lf 12886466734) (lf 12886466734)) (node (lf 105784551419033653416149022) (lf 1035945570495938646) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244315) (lf 6272559592575707807752) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3244383) (lf 909801896486158344) (lf 11074117765)) (node (lf 55528894275619) (lf 128652189614186) (lf 8781559994178788212768) (lf 55528894275619)) (node (lf 5973352521) (lf 1026919679543509044) (lf 5973352521) (lf 5973352521)) (node (lf 7584145481) (lf 1130493675819008012) (lf 7584145481) (lf 7584145481))) (node (node (lf 1433739) (lf 1026904287253135384) (lf 7969786150348663422988) (lf 1433739)) (node (lf 1351106279510458380) (lf 8634058094784834912280) (lf 972881984928546864) (lf 1351106279510458380)) (node (lf 12396716473473078722576) (lf 9150485886046581620800) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 140753663295664) (lf 1130525562998865952) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 5838725143) (lf 1116991672963498036) (lf 972881983049498644) (lf 5838725143)) (node (lf 483379) (lf 131951865233436) (lf 483379) (lf 483379)) (node (lf 66526426767385) (lf 9150666034429723279432) (lf 66526426767385) (lf 66526426767385)) (node (lf 1157561459784024256) (lf 138003609010270) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 88521223397517) (lf 15033491552) (lf 1071939182068809750) (lf 88521223397517)) (node (lf 141300197744817) (lf 9150611975841031946284) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332689952801) (lf 8855491117547673960538) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162411) (lf 7231799291609604079624) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9739988966106397196292) (lf 3391851) (lf 6051198665889813790732) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 8412490000317058220056) (lf 936838887815823396) (lf 15369281669)) (node (lf 12175328513094792527882) (lf 1080969471201902650) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1630361895557480490) (lf 1103469879568367636) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5436219409) (lf 981870490002604060) (lf 855766402504769556) (lf 5436219409)) (node (lf 846771849111306380) (lf 9150638986443679940632) (lf 1071964476205285444) (lf 846771849111306380)) (node (lf 8855446076609906933904) (lf 8412697187890150195264) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056403) (lf 1103478676869480486) (lf 2056403) (lf 2056403))) (node (node (lf 48929945329673) (lf 128649974464519) (lf 6272586621870053474326) (lf 48929945329673)) (node (lf 12685058197) (lf 9150620974244193681436) (lf 12685058197) (lf 12685058197)) (node (lf 9150593986187843141784) (lf 136354072559706) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3178761) (lf 134706147213382) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 981902375571374166) (lf 7453232287984164061210) (lf 2080595991)) (node (lf 13624713411) (lf 1080962874132086836) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976446263456) (lf 8634112179761805312100) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375413) (lf 855771899257683976) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 7969714090555602108424) (lf 90117)) (node (lf 35736342732825) (lf 1080981567373705302) (lf 882809990904578074) (lf 35736342732825)) (node (lf 1017928978064244931) (lf 8043645206227906461748) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6913040483) (lf 9150639028225121796196) (lf 6913040483) (lf 6913040483))) (node (node (lf 13490004101) (lf 3244399) (lf 7231790286609372577804) (lf 13490004101)) (node (lf 3154436131) (lf 7084360455804573614104) (lf 8781559996377811468324) (lf 3154436131)) (node (lf 14698504387) (lf 981894675969933370) (lf 14698504387) (lf 14698504387)) (node (lf 1126030764498763946) (lf 138001461182484) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 14026940557) (lf 1035913685531148316) (lf 8191029990041315360788) (lf 14026940557)) (node (lf 7449485359) (lf 94568469331996) (lf 130854635290694) (lf 7449485359)) (node (lf 6107586627) (lf 8412724209487914467392) (lf 6107586627) (lf 6107586627)) (node (lf 9224480056518695862450) (lf 134701315047462) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88520954929301) (lf 131950724382778) (lf 855771900197208086) (lf 88520954929301)) (node (lf 7986274327) (lf 1116978477951549468) (lf 7986274327) (lf 7986274327)) (node (lf 6376087579) (lf 131956428636256) (lf 6376087579) (lf 6376087579)) (node (lf 3326217) (lf 1130525565817438282) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597573) (lf 3547567) (lf 7969741112153366380552) (lf 1597573)) (node (lf 123705863905425) (lf 1035951068658057312) (lf 7231871362397781671968) (lf 123705863905425)) (node (lf 56630151028807) (lf 119858847760436) (lf 56630151028807) (lf 56630151028807)) (node (lf 6778560549) (lf 1130488177992351752) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887580933094851559428) (lf 3506553) (lf 6272586616372495335436) (lf 9887580933094851559428)) (node (lf 1450121) (lf 8265006119719660945432) (lf 972868784883286054) (lf 1450121)) (node (lf 5436465227) (lf 1053962166686400570) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090855) (lf 1103492969447112726) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12013707411) (lf 981879282806915079) (lf 720657308937617428) (lf 12013707411)) (node (lf 35737416622125) (lf 981870486714007580) (lf 936859778536783942) (lf 35737416622125)) (node (lf 65427317907527) (lf 1116998269160849472) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712130775) (lf 134701583482922) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563877001) (lf 1080969473014235200) (lf 7674593214670058078230) (lf 14563877001)) (node (lf 172627285393450) (lf 105564659515436) (lf 172627285393450) (lf 172627285393450)) (node (lf 1826911) (lf 16107159664) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 630578719320277000) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 909831587460890632) (lf 4630585349)) (node (lf 11476967587) (lf 125352782102539) (lf 7453367399271520305184) (lf 11476967587)) (node (lf 48933703852103) (lf 8855419039062914973748) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941351) (lf 1103496267042521096) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385041) (lf 702645114081869848) (lf 747674508655378444) (lf 385041)) (node (lf 783720904639398026) (lf 128653061865496) (lf 7453367404769078444074) (lf 783720904639398026)) (node (lf 16040845519) (lf 1080992560946430010) (lf 16040845519) (lf 16040845519)) (node (lf 62129856716849) (lf 1130494776672829472) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516339626117) (lf 900818886352863243) (lf 855777397621211156) (lf 99516339626117)) (node (lf 16174686381) (lf 109961632350236) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553951382) (lf 8634103157169387765832) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754267570364) (lf 1103500667773452336) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 18143888236565) (lf 1080973870792310856) (lf 999903580947988502) (lf 18143888236565)) (node (lf 1581121) (lf 128654404042796) (lf 1581121) (lf 1581121)) (node (lf 1008928926708973774) (lf 8412724223781565628506) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244321) (lf 7453151213295266594824) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 7674755336560062316552) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 136348771008632) (lf 7453232293481722200100) (lf 10773348923200854310916)) (node (lf 114912455598217) (lf 1053941277307781172) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121098313) (lf 1130500272888872972) (lf 8121098313) (lf 8121098313))) (node (node (lf 927837190414745734) (lf 1116976279532273688) (lf 909804095509413900) (lf 927837190414745734)) (node (lf 97318390292621) (lf 9150593950447406153752) (lf 7674755358550294872112) (lf 97318390292621)) (node (lf 132505178595529) (lf 125357211287616) (lf 132505178595529) (lf 132505178595529)) (node (lf 1666396739890462770) (lf 1103478676735262756) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117657945956486) (lf 1105978) (lf 909808493555925012) (lf 117657945956486)) (node (lf 98968060313746) (lf 8486484144393913319452) (lf 98968060313746) (lf 98968060313746)) (node (lf 123709622509721) (lf 125358687682646) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227907) (lf 1103496271069052996) (lf 3227907) (lf 3227907))) (node (node (lf 103914654638229) (lf 15301959780) (lf 6051252716781923729434) (lf 103914654638229)) (node (lf 12953460897) (lf 8855491092258906521644) (lf 12953460897) (lf 12953460897)) (node (lf 123710025179345) (lf 8486529217773582450784) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326251) (lf 8191029983444245594120) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286727) (lf 3359035) (lf 855774098280972296) (lf 286727)) (node (lf 53330676293657) (lf 1026940568519524359) (lf 882790194058133530) (lf 53330676293657)) (node (lf 1459221259681832964) (lf 8855301945472603127860) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 15504023779) (lf 1117018060370149476) (lf 15504023779) (lf 15504023779))) (node (node (lf 7379382255801213173892) (lf 3457393) (lf 7969660049559096819724) (lf 7379382255801213173892)) (node (lf 15503515811) (lf 8264952076524132401176) (lf 7969759143044550311974) (lf 15503515811)) (node (lf 129207314768067) (lf 14630469690) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 1130517865612050452) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 1116978477548142599) (lf 6272586620770541846548) (lf 11879587985)) (node (lf 11879702699) (lf 7379508363183486566428) (lf 1071967774740168778) (lf 11879702699)) (node (lf 14430134419) (lf 1008911878103760960) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 1103496269055787046) (lf 2023543) (lf 2023543))) (node (node (lf 10805780631) (lf 9329164346) (lf 7969714098252183502870) (lf 10805780631)) (node (lf 1396180759026647062) (lf 7896017206044386557996) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 52232909840411) (lf 128658162139236) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 1130534362313244752) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597575) (lf 3211591) (lf 855777396815904776) (lf 1597575)) (node (lf 1008894837687255184) (lf 1117015861950873696) (lf 7969741125347505913888) (lf 1008894837687255184)) (node (lf 56630687883331) (lf 128654940913716) (lf 56630687883331) (lf 56630687883331)) (node (lf 134155788370084) (lf 1103473177297993736) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 9731940485) (lf 3416479) (lf 7969687071156861091852) (lf 9731940485)) (node (lf 32438613270563) (lf 864774699795087384) (lf 8781559997477323096102) (lf 32438613270563)) (node (lf 5302214727) (lf 1026943867054456890) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058031) (lf 1130534358420930582) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 1026915282369413164) (lf 8191075026037589147668) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 1080949679992553500) (lf 999913472794427462) (lf 11215908654132681342992)) (node (lf 103367511405016791359471638) (lf 125357748158536) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 206716307161176) (lf 1130525563669954602) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 50029859676187) (lf 105562445430848) (lf 855777397755428886) (lf 50029859676187)) (node (lf 12953559221) (lf 8855301941074556616748) (lf 12953559221) (lf 12953559221)) (node (lf 53332690001951) (lf 9150566962934502342742) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277079) (lf 8190984947447971807240) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 1071961174046523400) (lf 4630683653)) (node (lf 12013854883) (lf 1080990363735162982) (lf 909815090625691680) (lf 12013854883)) (node (lf 48933166964745) (lf 8486511179185817124916) (lf 48933166964745) (lf 48933166964745)) (node (lf 135255434215590) (lf 1130525561388253192) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 647199) (lf 900803497418096664) (lf 765688907164893196) (lf 647199)) (node (lf 1053937981793255562) (lf 8043744270026546003992) (lf 1071950177185087530) (lf 1053937981793255562)) (node (lf 62127843434569) (lf 136347898544186) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419363505) (lf 134702926397472) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 810731505810817156) (lf 963869285364187188) (lf 792714902975676436) (lf 810731505810817156)) (node (lf 16174817457) (lf 900805695837372444) (lf 16174817457) (lf 16174817457)) (node (lf 53332287348761) (lf 8634112164368642523208) (lf 53332287348761) (lf 53332287348761)) (node (lf 210015244632158) (lf 1130534360165761072) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 1946378261) (lf 109960223506504) (lf 7674728322658879438870) (lf 1946378261)) (node (lf 175926222913568) (lf 8265105209906579554348) (lf 175926222913568) (lf 175926222913568)) (node (lf 122610177982670) (lf 8486529214475047567450) (lf 122610177982670) (lf 122610177982670)) (node (lf 3227941) (lf 5682272789415183171592) (lf 3227941) (lf 3227941)))) (node (node (node (lf 319495) (lf 3457381) (lf 7969930263337716285448) (lf 319495)) (node (lf 15369281699) (lf 8264843990133075312664) (lf 855780697229885476) (lf 15369281699)) (node (lf 114362699776136) (lf 900825483422728250) (lf 114362699776136) (lf 114362699776136)) (node (lf 1621361844068057160) (lf 1130514566540247052) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 3288473613) (lf 810733704162213916) (lf 7674755338759085572108) (lf 3288473613)) (node (lf 103915728511141) (lf 8855464059666025971736) (lf 8191291214212866113584) (lf 103915728511141)) (node (lf 16175079633) (lf 136352327729216) (lf 16175079633) (lf 16175079633)) (node (lf 2007251) (lf 134701180829732) (lf 2007251) (lf 2007251))) (node (node (lf 13745439023113) (lf 119852807700491) (lf 1071938082557181972) (lf 13745439023113)) (node (lf 169328347856916) (lf 8486511165991677591580) (lf 169328347856916) (lf 169328347856916)) (node (lf 136904298930377) (lf 136353804124246) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293443) (lf 1130525565414785092) (lf 3293443) (lf 3293443))) (node (node (lf 846764701413228692) (lf 16107233392) (lf 720660607472500762) (lf 846764701413228692)) (node (lf 9445602264933595480224) (lf 1080958477025542188) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025113761) (lf 9150621011627589025888) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457325) (lf 693629114103578632) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3522875) (lf 7674584199774221926408) (lf 286739)) (node (lf 87046201075363972919820304) (lf 1035947770391609434) (lf 972862187813519386) (lf 87046201075363972919820304)) (node (lf 15369576645) (lf 8043681235024925491252) (lf 15369576645) (lf 15369576645)) (node (lf 15772475619) (lf 1117019159881777254) (lf 15772475619) (lf 15772475619))) (node (node (lf 352267) (lf 3424627) (lf 6051207673089068548108) (lf 352267)) (node (lf 1368229) (lf 9150395792063801491480) (lf 909831589474156582) (lf 1368229)) (node (lf 13624713357) (lf 15704342586) (lf 13624713357) (lf 13624713357)) (node (lf 62129856897103) (lf 1103472078725873686) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1204243) (lf 810742494416699403) (lf 7453178241490100633620) (lf 1204243)) (node (lf 11745452199) (lf 8412526031313100505116) (lf 1071978769856446558) (lf 11745452199)) (node (lf 1761367) (lf 9150611986836148224064) (lf 1761367) (lf 1761367)) (node (lf 991351) (lf 1103503965637296166) (lf 991351) (lf 991351))) (node (node (lf 14563877015) (lf 963875882433953856) (lf 6272631657866327261206) (lf 14563877015)) (node (lf 1482905) (lf 8855247897879028072492) (lf 1482905) (lf 1482905)) (node (lf 1126021967331868826) (lf 128658296356966) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260687) (lf 5682227753418909384712) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3342663) (lf 855780695350837256) (lf 1335443)) (node (lf 1335331) (lf 1035953267681312868) (lf 855780696961450016) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 8043744285419708792884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927779) (lf 1130500272620437512) (lf 7449927779) (lf 7449927779))) (node (node (lf 95118293049477) (lf 3441023) (lf 720652910891106316) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 8486403077401597247512) (lf 855780697632538666) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 123153758814266) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317913796782) (lf 138001461231642) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1220629) (lf 1080958477897957420) (lf 855774099086278676) (lf 1220629)) (node (lf 11879702701) (lf 105563585773596) (lf 7969930299621600002122) (lf 11879702701)) (node (lf 122610110881943) (lf 136352864600136) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153058410315284696) (lf 138001461411888) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85231410240267290920763402) (lf 13422911560) (lf 7453277321781414592534) (lf 85231410240267290920763402)) (node (lf 12685058205) (lf 8486403088396713525292) (lf 12685058205) (lf 12685058205)) (node (lf 69825364451407) (lf 8486529212276024311894) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490073) (lf 5903624711100845686792) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074084997) (lf 3178845) (lf 7969876220142187741192) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 126453166358630) (lf 7674755349754201849888) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 8486529193584326639668) (lf 5973286981) (lf 5973286981)) (node (lf 8121016421) (lf 1130484879725854732) (lf 8121016421) (lf 8121016421))) (node (node (lf 1187975) (lf 963853892201398296) (lf 792710504929165324) (lf 1187975)) (node (lf 24741897609229) (lf 9150548914451132366872) (lf 8781559999676346351658) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 8265042170506912530496) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140753663541424) (lf 1130514567882424352) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1677910035) (lf 1080962874132037643) (lf 104463537324052) (lf 1677910035)) (node (lf 1466419) (lf 125354795368476) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 8855491107652069310536) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248952545) (lf 138002266832970) (lf 17248952545) (lf 17248952545))) (node (node (lf 1946329101) (lf 14362435670) (lf 936831191234428950) (lf 1946329101)) (node (lf 12953575585) (lf 9150593961442522431532) (lf 12953575585) (lf 12953575585)) (node (lf 6510338081) (lf 8855473103149164445786) (lf 6510338081) (lf 6510338081)) (node (lf 3260711) (lf 6272568599774962565128) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1368199) (lf 3309929) (lf 5534689831825006821388) (lf 1368199)) (node (lf 15369347237) (lf 7084324427007554584600) (lf 972881984123240484) (lf 15369347237)) (node (lf 1663051) (lf 1026926274868150330) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 1130525561656688652) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5435957257) (lf 10470121500) (lf 6124994653782087483412) (lf 5435957257)) (node (lf 846773498580123812) (lf 9150620972045170425880) (lf 909834889619652676) (lf 846773498580123812)) (node (lf 123709085524113) (lf 8412679173491640680512) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023635) (lf 1103512761596231716) (lf 2023635) (lf 2023635))) (node (node (lf 48929945346057) (lf 123154631229498) (lf 8781559987581718446100) (lf 48929945346057)) (node (lf 12148170917) (lf 8855464061865049227292) (lf 12148170917) (lf 12148170917)) (node (lf 1008925627905540248) (lf 126458467762266) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3514795) (lf 134704670638150) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 16643981323) (lf 7453223280784909303834) (lf 2214846491)) (node (lf 5033746499) (lf 1026919677798334516) (lf 5033746499) (lf 5033746499)) (node (lf 141302345441441) (lf 9150666047623862812768) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260721) (lf 6125039683181291503624) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 7231871349203642138632) (lf 1106053)) (node (lf 123705863938201) (lf 119856096591962) (lf 855774099891585056) (lf 123705863938201)) (node (lf 1026930679425286276) (lf 8855337974269622157364) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772442787) (lf 1103458883646619656) (lf 15772442787) (lf 15772442787))) (node (node (lf 1400971) (lf 3375481) (lf 7453160222693544607756) (lf 1400971)) (node (lf 1368201) (lf 1053925882802421784) (lf 882796791127900198) (lf 1368201)) (node (lf 13960298636) (lf 1008923970718318650) (lf 13960298636) (lf 13960298636)) (node (lf 69826438324271) (lf 134702926315542) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1812127763) (lf 900814488306286603) (lf 6125039689778361270292) (lf 1812127763)) (node (lf 16040452263) (lf 810733703289798684) (lf 999906875724578884) (lf 16040452263)) (node (lf 52232775720983) (lf 1035933475868033088) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 1103478677137915946) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877013) (lf 1035933476472012864) (lf 7969732112650693017622) (lf 14563877013)) (node (lf 16711688345) (lf 981879282807029804) (lf 16711688345) (lf 16711688345)) (node (lf 794715) (lf 131957099724906) (lf 794715) (lf 794715)) (node (lf 3178773) (lf 6272523563778688778248) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3293515) (lf 7674638242969750470664) (lf 1089541)) (node (lf 3422871587) (lf 1080989264223535204) (lf 936853186835775520) (lf 3422871587)) (node (lf 44535120453701) (lf 963869284760207412) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 134699301781512) (lf 6912794663) (lf 6912794663))) (node (node (lf 6346382602072256233604) (lf 94567060045835) (lf 7453223273088327909388) (lf 6346382602072256233604)) (node (lf 96218878664867) (lf 119856968712216) (lf 909831589742592042) (lf 96218878664867)) (node (lf 14966989007) (lf 125352782102586) (lf 14966989007) (lf 14966989007)) (node (lf 1076488969238724782) (lf 1130517866014703642) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 86321931657363) (lf 94567329153068) (lf 747678906701889556) (lf 86321931657363)) (node (lf 16174686383) (lf 8486367050803601473564) (lf 16174686383) (lf 16174686383)) (node (lf 999917878962176150) (lf 8486511190180933402696) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2056381) (lf 1103492971191943216) (lf 2056381) (lf 2056381))) (node (node (lf 119857237680266) (lf 1008916276754251848) (lf 104463671541782) (lf 119857237680266)) (node (lf 1573055) (lf 119858310889516) (lf 1573055) (lf 1573055)) (node (lf 123710025195735) (lf 9150639020528540401750) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277083) (lf 6493920521460625080328) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221601413) (lf 3277151) (lf 936823494653034504) (lf 13221601413)) (node (lf 29140078338053) (lf 1117024658312331376) (lf 8191291205416773091360) (lf 29140078338053)) (node (lf 48933703852041) (lf 8855473082258443518004) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121016393) (lf 1103473177566429196) (lf 8121016393) (lf 8121016393))) (node (node (lf 1695883) (lf 1035911486239457304) (lf 909831587729326092) (lf 1695883)) (node (lf 1351104630041640972) (lf 9150566928849641881624) (lf 999903582692818992) (lf 1351104630041640972)) (node (lf 14027448521) (lf 900825487046672448) (lf 14027448521) (lf 14027448521)) (node (lf 974947) (lf 1130534359092019232) (lf 974947) (lf 974947))) (node (node (lf 84023517438318590189256710) (lf 98964502642699) (lf 999903580813770772) (lf 84023517438318590189256710)) (node (lf 417827) (lf 136349911810076) (lf 417827) (lf 417827)) (node (lf 12691900403601495359512) (lf 1080973870188331080) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3162371) (lf 134706147868782) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638235) (lf 15033524320) (lf 7674755344256643710998) (lf 103914654638235)) (node (lf 141300197744801) (lf 1026915281496997932) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510288929) (lf 9150639022727563657306) (lf 6510288929) (lf 6510288929)) (node (lf 3195179) (lf 675614715594063880) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760533807327459983364) (lf 3441003) (lf 6124985642184786214924) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 8486276976612030644248) (lf 972867685371658276) (lf 125906229502117)) (node (lf 12175328519692063694858) (lf 1116998268757737530) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131407411962027) (lf 1103472078591655956) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 82209907429036952849055752) (lf 1008892087498440732) (lf 675621312663830548) (lf 82209907429036952849055752)) (node (lf 846773498580074636) (lf 1053925884144992280) (lf 111063425695814) (lf 846773498580074636)) (node (lf 1728595) (lf 8486484164185122619456) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 1130500274633703462) (lf 2056371) (lf 2056371))) (node (node (lf 48930482233353) (lf 128649974464523) (lf 693636810684973078) (lf 48930482233353)) (node (lf 12148056213) (lf 1035913684658733084) (lf 12148056213) (lf 12148056213)) (node (lf 1117015867454455960) (lf 14630764634) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3211529) (lf 138004682096710) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 1008923973335646294) (lf 765696603746287642) (lf 6375596059)) (node (lf 14161584323) (lf 1116991671687921716) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564909216) (lf 8855473108646722584676) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3391797) (lf 7231844327605877866504) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 8191075019440519381000) (lf 155653)) (node (lf 53328528777241) (lf 1117010364392734806) (lf 104463939977242) (lf 53328528777241)) (node (lf 1613893) (lf 8265006135112823734324) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 1053967665586847844) (lf 7181475939) (lf 7181475939))) (node (node (lf 10268844169) (lf 3285391) (lf 666609715362562060) (lf 10268844169)) (node (lf 6912532515) (lf 7379508360984463310872) (lf 855777398829170726) (lf 6912532515)) (node (lf 15772246211) (lf 1008916274136809530) (lf 15772246211) (lf 15772246211)) (node (lf 1126030764498567338) (lf 1103489670777962516) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10805715081) (lf 1053928084040663068) (lf 8781325800401094754324) (lf 10805715081)) (node (lf 3154468903) (lf 8412490002516081475612) (lf 936859785918808138) (lf 3154468903)) (node (lf 12470404365078690807826) (lf 8486511185782886891584) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2040053) (lf 137999849930790) (lf 2040053) (lf 2040053))) (node (node (lf 84122774184073) (lf 136348502523962) (lf 720658408449245206) (lf 84122774184073)) (node (lf 170427658059798) (lf 7084360466799689891884) (lf 170427658059798) (lf 170427658059798)) (node (lf 6107586587) (lf 136354475212896) (lf 6107586587) (lf 6107586587)) (node (lf 3178765) (lf 1130534361910591562) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1138823) (lf 3195205) (lf 8191102041038283653128) (lf 1138823)) (node (lf 123708011454617) (lf 1035951068926492768) (lf 747685503771656224) (lf 123708011454617)) (node (lf 56630687899719) (lf 123157382692916) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603336999258325028) (lf 1103469878763061256) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9887652990688889487364) (lf 3539321) (lf 855768600991186956) (lf 9887652990688889487364)) (node (lf 96768164659336) (lf 8412580072309605793816) (lf 999890383050162214) (lf 96768164659336)) (node (lf 5436465223) (lf 1080983764853276730) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090831) (lf 1130514567211335702) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14161191059) (lf 981879286095626284) (lf 7453205263087864905748) (lf 14161191059)) (node (lf 35737416605713) (lf 1008892084880883740) (lf 972888576092618822) (lf 35737416605713)) (node (lf 52232641372183) (lf 117661166649416) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 1103492970789290026) (lf 16577781975) (lf 16577781975))) (node (node (lf 7969714099905612644488) (lf 1116998269764829248) (lf 7969741119849947774998) (lf 7969714099905612644488)) (node (lf 172627285393434) (lf 8412580083304722071596) (lf 172627285393434) (lf 172627285393434)) (node (lf 53332690034775) (lf 16644030584) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 7453115184498247565320) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 936853185225162760) (lf 1409392645)) (node (lf 12013838499) (lf 125353654730852) (lf 7674728328156437577760) (lf 12013838499)) (node (lf 5436416071) (lf 9150566944242804670516) (lf 5436416071) (lf 5436416071)) (node (lf 135255904018658) (lf 1130517864806744072) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 647185) (lf 774702707851493400) (lf 7453232280287582666764) (lf 647185)) (node (lf 8633859947400709554314) (lf 131951596797976) (lf 909820588183830570) (lf 8633859947400709554314)) (node (lf 1071978771065200842) (lf 1117021358502264890) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 7583965233) (lf 1130496975696117792) (lf 7583965233) (lf 7583965233))) (node (node (lf 6641530511650192507012) (lf 12080701492) (lf 7453250299084138692628) (lf 6641530511650192507012)) (node (lf 106114751766673) (lf 8043681221830785957916) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 8855464086054305038408) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640414) (lf 1130522265537675312) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143888236557) (lf 1080973871060746312) (lf 1071961174986047510) (lf 18143888236557)) (node (lf 21475369008) (lf 131952938975276) (lf 21475369008) (lf 21475369008)) (node (lf 123160269373654) (lf 8486511200076538052698) (lf 123160269373654) (lf 123160269373654)) (node (lf 3277089) (lf 7674512142180183867400) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1105927) (lf 3514795) (lf 7969903241739952013320) (lf 1105927)) (node (lf 10773348927598900822020) (lf 7379400274593406222360) (lf 855777398694952996) (lf 10773348927598900822020)) (node (lf 119310502109321) (lf 9150666023434607001652) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361844068073572) (lf 134702926233612) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 1187857) (lf 1116976279800709144) (lf 936825693676290060) (lf 1187857)) (node (lf 103915460059301) (lf 1008889887871205400) (lf 7969903263730184568880) (lf 103915460059301)) (node (lf 15101206729) (lf 126456722931776) (lf 15101206729) (lf 15101206729)) (node (lf 2023669) (lf 1130500274499485732) (lf 2023669) (lf 2023669))) (node (node (lf 117657878806662) (lf 475147) (lf 936830091722801172) (lf 117657878806662)) (node (lf 1482805) (lf 8855419025868775440412) (lf 1482805) (lf 1482805)) (node (lf 136903762043081) (lf 126458199326806) (lf 136903762043081) (lf 136903762043081)) (node (lf 3252619) (lf 1130517868833275972) (lf 3252619) (lf 3252619))) (node (node (lf 103914654638221) (lf 15436144742) (lf 6272613645666841002010) (lf 103914654638221)) (node (lf 17248559281) (lf 9150638997438796218412) (lf 17248559281) (lf 17248559281)) (node (lf 141302345490649) (lf 8855464099248444571744) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375405) (lf 8781325793804024987656) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 7231862342004387381256) (lf 155659)) (node (lf 53330676293649) (lf 1026940568519524363) (lf 7453367395972985421850) (lf 53330676293649)) (node (lf 13490495683) (lf 9150449850652492824628) (lf 13490495683) (lf 13490495683)) (node (lf 15772459235) (lf 9150639029324633423974) (lf 15772459235) (lf 15772459235))) (node (node (lf 1138699) (lf 3482023) (lf 8191020978444014092300) (lf 1138699)) (node (lf 15503581351) (lf 8412526029114077249560) (lf 8781415882289246978086) (lf 15503581351)) (node (lf 8634058124478159274122) (lf 15033172026) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 1103500665894404116) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14027071633) (lf 1116978478555529244) (lf 6493947549655459119124) (lf 14027071633)) (node (lf 11879702695) (lf 98966515908636) (lf 972891881472720976) (lf 11879702695)) (node (lf 14698569923) (lf 8486529200181396406336) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 1130517866820010022) (lf 8523817079) (lf 8523817079))) (node (node (lf 119307817394327) (lf 900825487650652224) (lf 8191075027137100775446) (lf 119307817394327)) (node (lf 170432221462550) (lf 8043591158634331406380) (lf 170432221462550) (lf 170432221462550)) (node (lf 122610245066907) (lf 131956697071716) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 1130534363252768862) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3227975) (lf 765686708141637640) (lf 1204363)) (node (lf 1008911880453062808) (lf 1117015860944044043) (lf 8191102054232423186464) (lf 1008911880453062808)) (node (lf 56630687948871) (lf 131953475846196) (lf 56630687948871) (lf 56630687948871)) (node (lf 1099004218327990436) (lf 1103475376321282056) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 95118293082253) (lf 3359103) (lf 6125039685380314759180) (lf 95118293082253)) (node (lf 58827831877675) (lf 109961363914776) (lf 8191291208715307974694) (lf 58827831877675)) (node (lf 6375989323) (lf 1035951066443415610) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 1130494776270176282) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12013756563) (lf 1035922481624170540) (lf 8781370836397368541204) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 1116978477548388380) (lf 999917870841004102) (lf 11216124826914795126800)) (node (lf 122610110882003) (lf 126457259802696) (lf 122610110882003) (lf 122610110882003)) (node (lf 17249018103) (lf 1103512761998884906) (lf 17249018103) (lf 17249018103))) (node (node (lf 32437539397651) (lf 13422362631) (lf 7453250300183650320406) (lf 32437539397651)) (node (lf 12953559213) (lf 9150449846254446313516) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701903) (lf 8634085150467459645526) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293463) (lf 8781280757807751200776) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 882780298453483528) (lf 4630814725)) (node (lf 15235080355) (lf 1117019160485757030) (lf 936836688792567840) (lf 15235080355)) (node (lf 4899528713) (lf 8855446060660679245876) (lf 4899528713) (lf 4899528713)) (node (lf 135255904018598) (lf 1103512759717183496) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 647215) (lf 10201653272) (lf 7453250294686092181516) (lf 647215)) (node (lf 1417261) (lf 8265105198911463276568) (lf 7674755355251759988778) (lf 1417261)) (node (lf 62128917192777) (lf 109964048269376) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 138001461280800) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810733704834072708) (lf 1026919677798285323) (lf 7453277320681902964756) (lf 810733704834072708)) (node (lf 16174686353) (lf 117658213859356) (lf 16174686353) (lf 16174686353)) (node (lf 66526426882121) (lf 8855473093253559795784) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018097) (lf 138001864179780) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143888187405) (lf 14362001415) (lf 7969876227838769135638) (lf 18143888187405)) (node (lf 12953575613) (lf 8412697176895033917484) (lf 12953575613) (lf 12953575613)) (node (lf 1843297) (lf 8855464095949909688410) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 5903633718300100444168) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3539301) (lf 8191291192222633558024) (lf 581639)) (node (lf 125905692565667) (lf 8412417942723020161048) (lf 7453277329477995986980) (lf 125905692565667)) (node (lf 118760746287240) (lf 12885426234) (lf 118760746287240) (lf 118760746287240)) (node (lf 1925227) (lf 1103496267310956556) (lf 1925227) (lf 1925227))) (node (node (lf 5435957261) (lf 900805696709787676) (lf 7969903243938975268876) (lf 5435957261)) (node (lf 97318390243469) (lf 9150611964845915668504) (lf 8781623053369664536624) (lf 97318390243469)) (node (lf 15101206673) (lf 12885934144) (lf 15101206673) (lf 15101206673)) (node (lf 2007219) (lf 1103492970386636836) (lf 2007219) (lf 2007219))) (node (node (lf 48929945346069) (lf 119856096297018) (lf 7674755343157132083220) (lf 48929945346069)) (node (lf 1387137825643986964) (lf 9150593952646429409308) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622395033) (lf 14362329174) (lf 123709622395033) (lf 123709622395033)) (node (lf 3318163) (lf 1130534361507938372) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413228684) (lf 16107044875) (lf 7453205266386399789082) (lf 846764701413228684)) (node (lf 1597507) (lf 1116987274044571692) (lf 1597507) (lf 1597507)) (node (lf 141302345490593) (lf 1035951068054077536) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178801) (lf 7453178234893030866952) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3350935) (lf 7969732104954111623176) (lf 548883)) (node (lf 87046201075363972919787536) (lf 1053962168901124186) (lf 7674755346455666966554) (lf 87046201075363972919787536)) (node (lf 13490495621) (lf 8265042163909842763828) (lf 13490495621) (lf 13490495621)) (node (lf 15504007363) (lf 9150666053121420951658) (lf 15504007363) (lf 15504007363))) (node (node (lf 614411) (lf 3506547) (lf 6272568601973985820684) (lf 614411)) (node (lf 11208532105) (lf 810731504266543128) (lf 972881984257458214) (lf 11208532105)) (node (lf 14027366541) (lf 16107044922) (lf 14027366541) (lf 14027366541)) (node (lf 69826572574767) (lf 1130494776001740822) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1543675923) (lf 94561892663307) (lf 7969687075554907602964) (lf 1543675923)) (node (lf 12819226795) (lf 8486313007608072929308) (lf 909834881834991684) (lf 12819226795)) (node (lf 52232775721043) (lf 1026926276613275712) (lf 52232775721043) (lf 52232775721043)) (node (lf 8523800679) (lf 1130525563401519142) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780629) (lf 1026926274868150279) (lf 6493992586751244533782) (lf 10805780629)) (node (lf 2039989) (lf 9150395803058917769260) (lf 2039989) (lf 2039989)) (node (lf 1126021967331803290) (lf 131956831289446) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293455) (lf 5903588682303826657288) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3162443) (lf 7231916385199915925512) (lf 1597587)) (node (lf 2617548835) (lf 1080989262411497479) (lf 7453277327278972731424) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 8265105214304626065460) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6913024039) (lf 134702926200840) (lf 6913024039) (lf 6913024039))) (node (node (lf 10537246853) (lf 3473791) (lf 7453205258689818394636) (lf 10537246853)) (node (lf 90068884478223274941366282) (lf 9150485864056349065240) (lf 7453277332776530870314) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1053967664244621370) (lf 7449862223) (lf 7449862223)) (node (lf 8855513644349823500462) (lf 134700509741082) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29139004497941) (lf 1116987274648551468) (lf 7453223277486374420500) (lf 29139004497941)) (node (lf 106114751783085) (lf 8043645193033766928412) (lf 8781623070961850581072) (lf 106114751783085)) (node (lf 122609976631447) (lf 13422805064) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056427) (lf 1130511270421233712) (lf 2056427) (lf 2056427))) (node (node (lf 85232590831888008332066826) (lf 963880280480464968) (lf 7674638250666331865110) (lf 85232590831888008332066826)) (node (lf 12684992669) (lf 9150485875051465343020) (lf 12684992669) (lf 12684992669)) (node (lf 69825364418639) (lf 8855464093750886432854) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162395) (lf 6051198663690790535176) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 3293533) (lf 8191237149027105013768) (lf 13221568645)) (node (lf 1351717) (lf 1080992562758418538) (lf 7969903254934091546656) (lf 1351717)) (node (lf 48933166948361) (lf 8855464075059188760628) (lf 48933166948361) (lf 48933166948361)) (node (lf 6913040457) (lf 1130491476795719692) (lf 6913040457) (lf 6913040457))) (node (node (lf 1433745) (lf 1008889888475185176) (lf 7453277316283856453644) (lf 1433745)) (node (lf 26941055082509) (lf 963853891597418520) (lf 104465416372272) (lf 26941055082509)) (node (lf 12396716465226540187664) (lf 8412616123096857378880) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507124760752) (lf 1103496268653133856) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 2080579607) (lf 1080962875944468532) (lf 909831588266197012) (lf 2080579607)) (node (lf 434227) (lf 126454307012636) (lf 434227) (lf 434227)) (node (lf 53332287234073) (lf 9150639012831959007304) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248952513) (lf 138002669486160) (lf 17248952513) (lf 17248952513))) (node (node (lf 10477894764999764770828) (lf 14630838362) (lf 972859988790263830) (lf 10477894764999764770828)) (node (lf 17248559295) (lf 8486529189186280128556) (lf 17248559295) (lf 17248559295)) (node (lf 53332690018385) (lf 9150621008329054142554) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 6493929528659879837704) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3342697) (lf 5682263784414951669772) (lf 1122313)) (node (lf 12148056197) (lf 94568200896536) (lf 7453367401470543560740) (lf 12148056197)) (node (lf 58829174300739) (lf 1035933474257109050) (lf 58829174300739) (lf 58829174300739)) (node (lf 1630363545429098538) (lf 1130534357749841932) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288604689) (lf 963856091224653852) (lf 6272568606372032331796) (lf 3288604689)) (node (lf 792728653582860428) (lf 1035911485635477528) (lf 936856487383924804) (lf 792728653582860428)) (node (lf 132505178546321) (lf 963875881829974080) (lf 132505178546321) (lf 132505178546321)) (node (lf 2023603) (lf 1130534359360454692) (lf 2023603) (lf 2023603))) (node (node (lf 18143619751945) (lf 125351036928011) (lf 8781623037976501747732) (lf 18143619751945)) (node (lf 12148170901) (lf 9150611967044938924060) (lf 12148170901) (lf 12148170901)) (node (lf 1117015867454570648) (lf 128657491050586) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3547567) (lf 134705073340486) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 16644137080) (lf 855775199000576026) (lf 2214846487)) (node (lf 5570650179) (lf 1035926877187293236) (lf 5570650179) (lf 5570650179)) (node (lf 141302345375905) (lf 1080987064327864416) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309873) (lf 6272613635771236352008) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 747672309632122888) (lf 1138821)) (node (lf 106113677893777) (lf 1026943867054456839) (lf 7453223284083444187168) (lf 106113677893777)) (node (lf 47833655337027) (lf 9150485879449511854132) (lf 47833655337027) (lf 47833655337027)) (node (lf 8634112179769926238370) (lf 1103463281693196296) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1663115) (lf 3408249) (lf 7969669056758351577100) (lf 1663115)) (node (lf 1450149) (lf 1116976278525132824) (lf 7453367402570055188518) (lf 1450149)) (node (lf 13557596300) (lf 1008926169741606970) (lf 13557596300) (lf 13557596300)) (node (lf 69826438291535) (lf 138001461198870) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5570224147) (lf 11543085063) (lf 6272613642368306118676) (lf 5570224147)) (node (lf 16040583343) (lf 900805692213379100) (lf 1071964470836248644) (lf 16040583343)) (node (lf 48934106488855) (lf 8855491103254022799424) (lf 48934106488855) (lf 48934106488855)) (node (lf 974951) (lf 1130500274902138922) (lf 974951) (lf 974951))) (node (node (lf 10805780617) (lf 1035933476740448320) (lf 855775198732140566) (lf 10805780617)) (node (lf 2039961) (lf 1053936877918699564) (lf 2039961) (lf 2039961)) (node (lf 745501) (lf 136355146301546) (lf 745501) (lf 745501)) (node (lf 3195157) (lf 6493884492663606050824) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3342667) (lf 7969786148149640167432) (lf 872488965)) (node (lf 6644097059) (lf 1117018060974129252) (lf 972881983854805024) (lf 6644097059)) (node (lf 48933166964805) (lf 8265123228703135580212) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808365607) (lf 137997836664840) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 139275) (lf 123154362793995) (lf 7969732107153134878732) (lf 139275)) (node (lf 129204361732267) (lf 123155503644696) (lf 936853187506864170) (lf 129204361732267)) (node (lf 16040730831) (lf 1053968763756265530) (lf 16040730831) (lf 16040730831)) (node (lf 1974385) (lf 1130534358689366042) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 98959939239947) (lf 7453232284685629177876) (lf 99516339626131)) (node (lf 132504104607919) (lf 8855301932278463594524) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798002144061571222) (lf 9150593976835685220424) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105589) (lf 1130514568956166192) (lf 2105589) (lf 2105589))) (node (node (lf 981870491076804746) (lf 1035937874518523976) (lf 909831588400414742) (lf 981870491076804746)) (node (lf 12886466734) (lf 123156845821996) (lf 12886466734) (lf 12886466734)) (node (lf 123710025195727) (lf 9150666042126304673878) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440925) (lf 855765302187819016) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 972852292208869384) (lf 11074183301)) (node (lf 55528894341157) (lf 131950456062064) (lf 8191327234213792120864) (lf 55528894341157)) (node (lf 5436416009) (lf 9150620987438333214772) (lf 5436416009) (lf 5436416009)) (node (lf 8121098341) (lf 1103475376589717516) (lf 8121098341) (lf 8121098341))) (node (node (lf 1433735) (lf 1053925884748972056) (lf 972881982512627724) (lf 1433735)) (node (lf 1351106279510409228) (lf 8412724187497681911832) (lf 7453367408067613327408) (lf 1351106279510409228)) (node (lf 15101206735) (lf 117660629778496) (lf 15101206735) (lf 15101206735)) (node (lf 974899) (lf 1103473179177041956) (lf 974899) (lf 974899))) (node (node (lf 118207768879251) (lf 105557411708939) (lf 1071961174851829780) (lf 118207768879251)) (node (lf 417811) (lf 10470015004) (lf 417811) (lf 417811)) (node (lf 12691900407449987383320) (lf 1117002667207360584) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3187075) (lf 138004682752110) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 15301640199) (lf 7969903249436533407766) (lf 86322065875085)) (node (lf 12953559217) (lf 8855473077860397006892) (lf 12953559217) (lf 12953559217)) (node (lf 6510223393) (lf 9150666044325327929434) (lf 6510223393) (lf 6510223393)) (node (lf 3244331) (lf 7453160220494521352200) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205138888510980100) (lf 3457387) (lf 6272559594774731063308) (lf 9740205138888510980100)) (node (lf 125906229436549) (lf 8855211858086892765208) (lf 999889283538534436) (lf 125906229436549)) (node (lf 99740291233317385788735498) (lf 105561572507706) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 1103473178103300116) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9731940489) (lf 1008892087766876188) (lf 7453160227091591118868) (lf 9731940489)) (node (lf 1433647) (lf 9150666008041444212760) (lf 114361960628294) (lf 1433647)) (node (lf 6107619411) (lf 8855419045659984740416) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 134702926446630) (lf 1859795) (lf 1859795))) (node (node (lf 10330573015638421454868) (lf 128652189450298) (lf 7453178242589612261398) (lf 10330573015638421454868)) (node (lf 103915996881045) (lf 9150638988642703196188) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 125359358771296) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 1103496271471706186) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 1026938369496236043) (lf 7453250302382673575962) (lf 6375596055)) (node (lf 15235326147) (lf 98964502691892) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564843680) (lf 9150621013826612281444) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3424565) (lf 720650711867850760) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 6272631650169745866760) (lf 286725)) (node (lf 53330676293661) (lf 117656804900950) (lf 909831588668850202) (lf 53330676293661)) (node (lf 11953940559313576148996) (lf 8412580087702768582708) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181492323) (lf 9150666049822886068324) (lf 7181492323) (lf 7181492323))) (node (node (lf 13490069641) (lf 3309935) (lf 7453151215494289850380) (lf 13490069641)) (node (lf 6912598055) (lf 98966247473176) (lf 765703200816054310) (lf 6912598055)) (node (lf 15772377291) (lf 1117002666804314170) (lf 15772377291) (lf 15772377291)) (node (lf 1126029114627145898) (lf 134700107087892) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 11879456905) (lf 1080949681536499740) (lf 6051225691885624573972) (lf 11879456905)) (node (lf 7449468971) (lf 8486276978811053899804) (lf 972888582937837642) (lf 7449468971)) (node (lf 14698602707) (lf 8634085138372831739968) (lf 14698602707) (lf 14698602707)) (node (lf 2007269) (lf 1103492970520854566) (lf 2007269) (lf 2007269))) (node (node (lf 10268893333) (lf 136348770959418) (lf 7453205264187376533526) (lf 10268893333)) (node (lf 170432221560870) (lf 7379508371979579588652) (lf 170432221560870) (lf 170432221560870)) (node (lf 6107521051) (lf 15033417824) (lf 6107521051) (lf 6107521051)) (node (lf 3195149) (lf 1103500669920936016) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3342661) (lf 8781397851398063046664) (lf 1204359)) (node (lf 123708011454609) (lf 1053965467436007520) (lf 7453232291282698944544) (lf 123708011454609)) (node (lf 47834057990211) (lf 125356405981236) (lf 47834057990211) (lf 47834057990211)) (node (lf 125909316706469) (lf 1130491476527284232) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9887652997286160605194) (lf 3187075) (lf 693631313126834188) (lf 9887652997286160605194)) (node (lf 1400875) (lf 8486367048604578218008) (lf 7674755353052736733222) (lf 1400875)) (node (lf 6376005711) (lf 1117012562409111610) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090799) (lf 1130517865746268182) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403111059) (lf 1008900883859898412) (lf 7674566191972782178324) (lf 10403111059)) (node (lf 62126769446957) (lf 1026906483658801180) (lf 1071967769371164742) (lf 62126769446957)) (node (lf 103367511432038939215151174) (lf 119860189937736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 1130514568553513002) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1116998270033264704) (lf 8191102048734865047574) (lf 1269787)) (node (lf 172627285327898) (lf 8486367059599694495788) (lf 172627285327898) (lf 172627285327898)) (node (lf 69825498701915) (lf 8412697199984778100822) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 7674476113383164837896) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483134469) (lf 3195219) (lf 972881982244192264) (lf 2483134469)) (node (lf 15235063971) (lf 1053968765970890854) (lf 7969876233336327274528) (lf 15235063971)) (node (lf 44535120453641) (lf 981883683269722164) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846502) (lf 1103500665089097736) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385035) (lf 810731504870522904) (lf 8191102043237306908684) (lf 385035)) (node (lf 1053937981860438154) (lf 136349643374616) (lf 936842186350706730) (lf 1053937981860438154)) (node (lf 1712209) (lf 1117024657037197370) (lf 1712209) (lf 1712209)) (node (lf 1657386792661942320) (lf 1103478676466827296) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 702645114753925252) (lf 12080021515) (lf 7969759133148945661972) (lf 702645114753925252)) (node (lf 132504104607917) (lf 8265042150715703230492) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348809) (lf 9150611991234194735176) (lf 53332287348809) (lf 53332287348809)) (node (lf 210015244697710) (lf 1130525564072607792) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 2214830107) (lf 1117002667811340360) (lf 882787995034877974) (lf 2214830107)) (node (lf 21475368992) (lf 136350985551916) (lf 21475368992) (lf 21475368992)) (node (lf 123160269373646) (lf 8855446081551400173658) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178789) (lf 7969660047360073564168) (lf 3178789) (lf 3178789)))) (node (node (node (lf 73735) (lf 3195235) (lf 8191264170624869285896) (lf 73735)) (node (lf 11611185315) (lf 85772107743256) (lf 7453250307880231714852) (lf 11611185315)) (node (lf 119311039013001) (lf 1080962875072053300) (lf 119311039013001) (lf 119311039013001)) (node (lf 1621357445350457416) (lf 138001461116940) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 1140957193) (lf 83571944439832) (lf 972854491232124940) (lf 1140957193)) (node (lf 95119232770189) (lf 8486529178191163850776) (lf 8781560002974881234992) (lf 95119232770189)) (node (lf 16174948553) (lf 128655746220096) (lf 16174948553) (lf 16174948553)) (node (lf 2056437) (lf 138001461313572) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 1138746) (lf 972858889278636052) (lf 1253401)) (node (lf 29140480991253) (lf 9150566931048665137180) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441666201) (lf 128657222615126) (lf 119311441666201) (lf 119311441666201)) (node (lf 3260675) (lf 1103500669115629636) (lf 3260675) (lf 3260675))) (node (node (lf 103914386137229) (lf 15435874315) (lf 6493974574551758274586) (lf 103914386137229)) (node (lf 17248559265) (lf 1053936879261270060) (lf 17248559265) (lf 17248559265)) (node (lf 123710025179297) (lf 9150612004428334268512) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391789) (lf 5903651732698609958920) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286731) (lf 3440955) (lf 738665110377365512) (lf 286731)) (node (lf 87045020344130017658339344) (lf 1026940571136852058) (lf 909811792090808346) (lf 87045020344130017658339344)) (node (lf 125907571876035) (lf 864790092957876276) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 9150666050922397696102) (lf 15369789635) (lf 15369789635))) (node (node (lf 106507) (lf 3359091) (lf 8781316788803793485836) (lf 106507)) (node (lf 1035923583015338118) (lf 8486313005409049673752) (lf 7453277330577507614758) (lf 1035923583015338118)) (node (lf 14027415749) (lf 15301640250) (lf 14027415749) (lf 14027415749)) (node (lf 69826572574827) (lf 1130534358286712852) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14027202705) (lf 1116978477548142603) (lf 855768601528057876) (lf 14027202705)) (node (lf 12819243183) (lf 7896017197248293535772) (lf 1071971073275052112) (lf 12819243183)) (node (lf 14698569875) (lf 8634103152771341254720) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 1103500667102363686) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893321) (lf 12886007872) (lf 8781370837496880168982) (lf 10268893321)) (node (lf 1581237) (lf 8412526040109193527340) (lf 1581237) (lf 1581237)) (node (lf 122610245001371) (lf 136354743648356) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 5460866824533992112136) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3260743) (lf 7453250292487068925960) (lf 1335435)) (node (lf 1008911880453062800) (lf 123154363039840) (lf 855777398426517536) (lf 1008911880453062800)) (node (lf 98530627489893313900199942) (lf 136351522422836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134155788124324) (lf 1130496974085505032) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 10537279629) (lf 3383707) (lf 6272613637970259607564) (lf 10537279629)) (node (lf 58827831894059) (lf 7896107267041817853976) (lf 8191327237512327004198) (lf 58827831894059)) (node (lf 7449731147) (lf 1053965465221333050) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 1130496975293464602) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161240211) (lf 1053936880133685292) (lf 6272631656766815633428) (lf 14161240211)) (node (lf 11216124835161333678096) (lf 85770363158556) (lf 1071975465952673862) (lf 11216124835161333678096)) (node (lf 119311441748119) (lf 128656283091016) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130777) (lf 1130534359763107882) (lf 16712130777) (lf 16712130777))) (node (node (lf 50031738724379) (lf 13422878792) (lf 7969759134248457289750) (lf 50031738724379)) (node (lf 12953559197) (lf 864785694911365164) (lf 12953559197) (lf 12953559197)) (node (lf 52232909938767) (lf 8855446079352376918102) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326231) (lf 5534689829625983565832) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 7453367386077380771848) (lf 9463472261)) (node (lf 12013887651) (lf 1117019160754192486) (lf 972865486348402720) (lf 12013887651)) (node (lf 5436416069) (lf 9150593965840568942644) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365720846502) (lf 1130534357481406472) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81605370723245044590002182) (lf 10200743947) (lf 7969759128750899150860) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 8412679151501408124952) (lf 7969903260431649685546) (lf 26941055131685)) (node (lf 53331750363153) (lf 7896107289032050409536) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419117745) (lf 1103489671583268896) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 810733705035423876) (lf 1053941278180196404) (lf 7969786154746709934100) (lf 810733705035423876)) (node (lf 132504104607889) (lf 119857237147676) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106505241) (lf 9150620998433449492552) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249018081) (lf 16845881414) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830101) (lf 14362402902) (lf 8191237156723686408214) (lf 2214830101)) (node (lf 106115691421857) (lf 8486484153190006341676) (lf 106115691421857) (lf 106115691421857)) (node (lf 6510338137) (lf 9150612001129799385178) (lf 6510338137) (lf 6510338137)) (node (lf 3211559) (lf 6051207670890045292552) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122439) (lf 3178857) (lf 8191327221019652587528) (lf 1122439)) (node (lf 12148121765) (lf 9150287705672744402968) (lf 7969786163542802956324) (lf 12148121765)) (node (lf 118761216090248) (lf 981890277923356730) (lf 118761216090248) (lf 118761216090248)) (node (lf 61030076801067) (lf 1130517865075179532) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 2214731785) (lf 10470088732) (lf 5903633724897170210836) (lf 2214731785)) (node (lf 103915728511117) (lf 1026904286380720152) (lf 8781650074967428808752) (lf 103915728511117)) (node (lf 16174948497) (lf 8043744292016778559552) (lf 16174948497) (lf 16174948497)) (node (lf 2056439) (lf 1130514568150859812) (lf 2056439) (lf 2056439))) (node (node (lf 18143619768329) (lf 123151745236999) (lf 7969903248337021779988) (lf 18143619768329)) (node (lf 169328347742228) (lf 1008892086894460956) (lf 169328347742228) (lf 169328347742228)) (node (lf 136904298930329) (lf 123159932829786) (lf 136904298930329) (lf 136904298930329)) (node (lf 3449251) (lf 138002265882694) (lf 3449251) (lf 3449251))) (node (node (lf 846763051944411276) (lf 16107266160) (lf 7969714100451206758426) (lf 846763051944411276)) (node (lf 4765294659) (lf 900818886352912436) (lf 4765294659) (lf 4765294659)) (node (lf 141302345441489) (lf 8855491120846208843872) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211569) (lf 7969687068957837836296) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548899) (lf 3375425) (lf 6272640657369000624136) (lf 548899)) (node (lf 88521223381137) (lf 1080983766665396314) (lf 7969903251635556663322) (lf 88521223381137)) (node (lf 125907571875973) (lf 8412616116499787612212) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007331) (lf 1117021358905032810) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155211) (lf 3539315) (lf 6493929530858903093260) (lf 1155211)) (node (lf 1450151) (lf 900803493190123544) (lf 999903582021730342) (lf 1450151)) (node (lf 13960298692) (lf 16643981370) (lf 13960298692) (lf 13960298692)) (node (lf 69826438324327) (lf 1103478675795738646) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812111379) (lf 94567328596012) (lf 8781343814799604269076) (lf 1812111379)) (node (lf 16040452267) (lf 8855247889082935050268) (lf 936856480001867844) (lf 16040452267)) (node (lf 48934106587159) (lf 8634112159970596012096) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800663) (lf 1103512761730449446) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268876937) (lf 1026926274868150283) (lf 738672806958759958) (lf 10268876937)) (node (lf 1581209) (lf 810742499382820908) (lf 1581209) (lf 1581209)) (node (lf 1126020317460381850) (lf 136354877866086) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326223) (lf 6051162634893771505672) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3195211) (lf 792708305905909768) (lf 1597603)) (node (lf 2885984291) (lf 1080989263955099748) (lf 7969786161343779700768) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 8412679166894570913844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927751) (lf 138001461084168) (lf 7449927751) (lf 7449927751))) (node (node (lf 11610988677) (lf 3506559) (lf 7969714092754625363980) (lf 11610988677)) (node (lf 90068884532267570048622602) (lf 900803496814116888) (lf 7969786166841337839658) (lf 90068884532267570048622602)) (node (lf 100949364644900102929465414) (lf 1080989262411497530) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080995317913600174) (lf 137999044624410) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 83417800140907063963435012) (lf 1116987274916986924) (lf 7969732111551181389844) (lf 83417800140907063963435012)) (node (lf 132503030849709) (lf 8265006121918684200988) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653068439) (lf 8265105225299742343240) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056411) (lf 134701986136112) (lf 2056411) (lf 2056411))) (node (node (lf 120407060603027) (lf 981894678989979720) (lf 7969786155846221561878) (lf 120407060603027)) (node (lf 864795044384964764) (lf 900814491930394668) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 69825364418591) (lf 8855473100950141190230) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195163) (lf 6124985639985762959368) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 3211615) (lf 8781532959386884407304) (lf 10000375941)) (node (lf 29140078338083) (lf 1117021359777448042) (lf 8191264183819008819232) (lf 29140078338083)) (node (lf 4899512329) (lf 9150611980239078457396) (lf 4899512329) (lf 4899512329)) (node (lf 8121098343) (lf 1103472078054785036) (lf 8121098343) (lf 8121098343))) (node (node (lf 1695889) (lf 1026904286984699928) (lf 7674638245168773726220) (lf 1695889)) (node (lf 1351106279510458404) (lf 8265123213309972791320) (lf 909831590145245232) (lf 1351106279510458404)) (node (lf 101553901350691461298454544) (lf 8486403099391829803072) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1153054011731607728) (lf 1130517866417356832) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 5838675991) (lf 1116991672695062580) (lf 936853186030469140) (lf 5838675991)) (node (lf 3959857203) (lf 128653330300956) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769369) (lf 1053952272424058952) (lf 66526963769369) (lf 66526963769369)) (node (lf 17248821441) (lf 138003206357080) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223397525) (lf 14630871130) (lf 999881586957139990) (lf 88521223397525)) (node (lf 106115691323553) (lf 8634103141776224976940) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018337) (lf 1035947769519194202) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326247) (lf 855766401699463176) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852274697) (lf 3359083) (lf 5903624713299868942348) (lf 40133852274697)) (node (lf 15369412773) (lf 7895981166252251250712) (lf 909817289648947236) (lf 15369412773)) (node (lf 12175256455500754599946) (lf 1053947873035026490) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1630363545428901930) (lf 1103464382010146836) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5436088337) (lf 963856091493089308) (lf 6493929535256949604372) (lf 5436088337)) (node (lf 846773498580123788) (lf 8855491081263790243864) (lf 972885284402954308) (lf 846773498580123788)) (node (lf 132506252353681) (lf 8265123235300205346880) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056419) (lf 1130496976098770982) (lf 2056419) (lf 2056419))) (node (node (lf 48930482233365) (lf 126453166161978) (lf 6051225692985136201750) (lf 48930482233365)) (node (lf 12685058213) (lf 8855473069064303984668) (lf 12685058213) (lf 12685058213)) (node (lf 1117012018962432152) (lf 131956025983066) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3383707) (lf 138003608223814) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 1106046) (lf 747682205236772890) (lf 6375612447)) (node (lf 6644392003) (lf 1053941275965210676) (lf 6644392003) (lf 6644392003)) (node (lf 1153045214564909264) (lf 1117015861346893920) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326257) (lf 6493974564656153624584) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 7453232278088559411208) (lf 1204357)) (node (lf 123705863938193) (lf 1026943869403299936) (lf 7969732118148251156512) (lf 123705863938193)) (node (lf 56629748359235) (lf 900818889976905780) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876069) (lf 1103464381204840456) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3424633) (lf 5903651734897633214476) (lf 1155085)) (node (lf 11879620745) (lf 7379562404179991855128) (lf 909818389160575014) (lf 11879620745)) (node (lf 13960249484) (lf 1026940568519524410) (lf 13960249484) (lf 13960249484)) (node (lf 69826438291503) (lf 1103489670912180246) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10134659219) (lf 11543830572) (lf 6493974571253223391252) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 10469457948) (lf 7969903274725300846660) (lf 8781505959783715651750)) (node (lf 52232641470535) (lf 9150639008433912496192) (lf 52232641470535) (lf 52232641470535)) (node (lf 974935) (lf 138001461362730) (lf 974935) (lf 974935))) (node (node (lf 119307817394313) (lf 1053947875249963072) (lf 747680006213517334) (lf 119307817394313)) (node (lf 136352328220824) (lf 94566456180780) (lf 136352328220824) (lf 136352328220824)) (node (lf 794653) (lf 15704506474) (lf 794653) (lf 794653)) (node (lf 3227925) (lf 855760904141242376) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409359877) (lf 3440975) (lf 882809989696618504) (lf 1409359877)) (node (lf 6644129827) (lf 1117018061242564708) (lf 1071961175657136160) (lf 6644129827)) (node (lf 4899528773) (lf 8412697181293080428596) (lf 4899528773) (lf 4899528773)) (node (lf 61029808136231) (lf 1103492968507588616) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 139271) (lf 126452897726475) (lf 6272640659568023879692) (lf 139271)) (node (lf 129204227498147) (lf 125354526933016) (lf 972881984525893674) (lf 129204227498147)) (node (lf 14966972619) (lf 1080990361923141690) (lf 14966972619) (lf 14966972619)) (node (lf 7584211025) (lf 1103472079396962336) (lf 7584211025) (lf 7584211025))) (node (node (lf 86321931657349) (lf 864790088797028363) (lf 8191102047635353419796) (lf 86321931657349)) (node (lf 12953460909) (lf 9150449837458353291292) (lf 12953460909) (lf 12953460909)) (node (lf 1108004270019068054) (lf 1008916276150272072) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105533) (lf 1103496269726875696) (lf 2105533) (lf 2105533))) (node (node (lf 119857170497674) (lf 1035937874786959432) (lf 936853186164686870) (lf 119857170497674)) (node (lf 12886466734) (lf 125355869110316) (lf 12886466734) (lf 12886466734)) (node (lf 123710025162959) (lf 1080981566769725526) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178785) (lf 7231790284410349322248) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221666949) (lf 3342687) (lf 999873890375745544) (lf 13221666949)) (node (lf 55528894275589) (lf 131950724497520) (lf 855775199671664676) (lf 55528894275589)) (node (lf 5973286921) (lf 1035926878798266420) (lf 5973286921) (lf 5973286921)) (node (lf 7584129097) (lf 1130496974353940492) (lf 7584129097) (lf 7584129097))) (node (node (lf 1695879) (lf 1053925885017407512) (lf 882782497476739084) (lf 1695879)) (node (lf 97318390292645) (lf 8486511163792654336024) (lf 909823886718713904) (lf 97318390292645)) (node (lf 16174948559) (lf 119859653066816) (lf 16174948559) (lf 16174948559)) (node (lf 811091) (lf 1103475378200330276) (lf 811091) (lf 811091))) (node (node (lf 83573018345606) (lf 105562444922938) (lf 882786895523250196) (lf 83573018345606)) (node (lf 12148170915) (lf 8855401011470265925660) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509769) (lf 119861129461846) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195139) (lf 134703328313412) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186381) (lf 15301927012) (lf 8191291199919214952470) (lf 103914386186381)) (node (lf 12953559201) (lf 9150620983040286703660) (lf 12953559201) (lf 12953559201)) (node (lf 53332287299617) (lf 1080983765792981082) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260715) (lf 7674521149379438624776) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740205143286557491204) (lf 3539307) (lf 6493920523659648335884) (lf 9740205143286557491204)) (node (lf 8412526040113556504708) (lf 9150359763266782461976) (lf 7674755351953225105444) (lf 8412526040113556504708)) (node (lf 14698537163) (lf 13422362682) (lf 14698537163) (lf 14698537163)) (node (lf 129207851638955) (lf 1103478675661520916) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10805715085) (lf 1026906486276390940) (lf 7674521155976508391444) (lf 10805715085)) (node (lf 3288719403) (lf 1116976278928293912) (lf 118760007204934) (lf 3288719403)) (node (lf 5839151171) (lf 9150566950839874437184) (lf 5839151171) (lf 5839151171)) (node (lf 1859763) (lf 138001461329958) (lf 1859763) (lf 1859763))) (node (node (lf 10330573015638421454856) (lf 131950455947322) (lf 6125039690877872898070) (lf 10330573015638421454856)) (node (lf 9002857884217955877012) (lf 9150666010240467468316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376087635) (lf 126458870415456) (lf 6376087635) (lf 6376087635)) (node (lf 3260681) (lf 1130517869235929162) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 1035945571099918422) (lf 855780696558796826) (lf 1318945)) (node (lf 14161633475) (lf 7379562419573154644020) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214162190496) (lf 1035953267077333092) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3473717) (lf 7453205256490795139080) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p39342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d029e8c1f303ea3ac49e88e98a81f08e4184806b0f221d943e8940d8c720a22a05c3bb1cc603a41e98ec8a81312cc79c540781324f423b0c08f09521f543b688310f9e1d8441b8f45097e3cf479c867107e611e27a2c4a900d61cdc2e385cb0bce144c7a28f39088618fc21a5405819e1e343ae87ed0d820cb2a01c32b0f0e500645487eea7ff027425c80e2a7fb22643d453f58f5222643c847f58eda1fd29f8c6370d414f660048430a7ab3ac40fc8e98a793025c0f093c8a797229c3d24be780d22f9a7b6c069008203bc0b78f4b80f2033c797d3cb0ef11da644287ba835b1cec39a876927ea025c0d68e4f06323a3c17982490595393e0d687690e76393c9ea8edb27d20bcc78cc3150781393e3b48e4f1e960c3c19f83bc9c9f06b478c93f5012e1da4166873b0e6a0c841798315059600cc9e28ebd01223cbc72780f51cea3b6a797c3150e6a4fd404b82cb00524fc425080e29c9f0c0403593cf173f0f0c1dd41ad835a1fce18c83c0835b4f649fa876905da3d2c1508e4f01e20b9c7978f19047201ac5cf81c11dea3af417f8093059a4f541dd83c306561fcc3f68f8b0eba1254248875b0fb23db47c282b300860fc40d6801897372e6c3e64bd183b23bd25cfd3d917a24fd43b482e71e5e0f0418c8f19047203741768f4b05fe024c1dd83c3173d4fee45387cca7f30f441de53f791521eda9fac76927e60c3c1de876907a24fce39d873505ee0bec04d831527e54fc63b4873b0e6a034406a83bd068a4fc417b82fb27e7090c16553f181621da29f7c8a710514fb6252806d03f6033c3c687910eba1d94420882d09a6169421753eb91521e3a9f4c30f07ae0ef241cc7bb110a20e29f3c7bf04214f763e688a70f7d4f6e06793cb0f7d3bd639b8eab813206ea3b4c76901ba0f02747c3d1077539d61e983bc8ed31da41e04be78236033c3c6878f0f221d743b087650f7e1edc3d48211036a16940ad47698ed24f1c797809301aa036417e8319061e3c647a58239059e0b4477a8e7500b202ec0e083bb07860f4c76d8b9f17a30a847274b9f973e059c0ba816f1d1e3aac5e5c11f02bd2e7e07a93d500d6083c3df87c30eba1d943c687cd0efa033c144808108463dea3d5c7ab110a1f4a5cdc8a70ef124e63e0892391521e723b4c3bb07820f0c9e38f2f0e6e24e45cd873517a20abc492892327b6024c3b44939a7b64f1c79780930e6a2f2c49c893b173e2f9c15783bb07860f043b4c0d501c20c3c7a5876907a63b6a9e3c73501364f725e5c3bb07864f6c39b809317963e341e080d501b2038417e8319061e3c647a5806b27cd2f2e04983bb07862f2c9ed83c1278e036417e8319061e4f4478c8f4b1d7a01ac9e7858b0fe603ac7c28f8b092239d25e5c3bb17963e34755806927b61cdc1e183c101aa036407082fd061e0c547a58f2f01264f9e3b487f31db64d547c55379813a4de25e5ceab00d24f1c5e580950b163af41dd83c30782026439b81bb27b6035407082fd061e3d2c3b493cf1db603ac0ec8e74a7cb1db43ea4bcb8b4e16c42d187390e6e1cd437c86ef1f0a02742a18bcb0b063af40dd81bf006a123407084b9077a4f8e11085fca7c322c443cc8ab10f14f7e3ea80cf0eda1e529e8c73727a14f7618a82c6a7b74f549eccedb27af0f4c1dd53d58e6e07cc0fa8ebd1d564f4e04c93d1824e06fa9e7c32b279b033c3f693cb914e1e323f9c0f906561fb43ae878d019e12947bd47698e6e03d419587ed0fe61d743b4878d0f8a033c9e38f8d0b8e173410981c1279606ec75e53cb8382070c0e28e8f1cea4f2602b80baa78f12c47bd488b81aa0f023b8c77111154f1639b93c3813206fa9e0c4e50da1202618e83bc8eeb1dd440453a1a742202a125c24b049a1c0a456d3ab0eef1ddc45653bf815e127a9dec70d0e914e6e9cd880aa7770d5c9dcc72b06d64ede44e87fb91561fea9dac81b07891dde3bb889b0e554ece1d987428a4f1c6c2128526a7631c143a68732a75f1c3439553ad8eee205a9d5c7190e914ea63bb8817078d4e9e1e38389274b205c401c8af10051ff60a881a48edf1ff41e3876f10354e8e45693a1915e1fe29cfc35506d54e76044846e9127055c1c447b391261b8a3b9c7730f654e6e457889aa7331c143995397844217fa9cac76f100e0e22425c8af10950d3e45087fc867b0d3c19e80e2a72702bc10f81eca7231bdc374934aa71f0c54161538d865208241e5538b86260b129c4c487092d4e1e38c838685cb090c17282c288b31164835844520b9116622c844920b54e16003800106020a249c1c32d27031f349bfc8a70fd94df61d68742a6f722143d5424781b6037c01c4245848a091c3815379897e12329bbc37b02894dd6037810d033e119c04553738da21b6418893718986038a9b7c6f10dfa14f29b6c10500de067c232808aa6d717ac9b4c4bb09f14d9e0858350a6cb10bc269936390524d8645388408a831504379853aa6bf17d43a1535d8bd21d0a9adce410b16392a9acc22904564d5e3ab8742a6ab17ac25d85c6a6a701bc084846301154d4638985570e554d3e1da8742a69b1be4375934b875e1d0a9a4c24905854d1e092812f03d54d1627084f301c54d0e3a3889b268322bc456533f9b0615246b4533d8e261caa99dc35907454c0698993010c7e4a5a99cc24906260a3a99bc32705ad) (ReplayFast.packedGroup 6 0x47ca1f4833902a20caa3ac0970e6a0b8c1635409a812033aa39c78f019d4d8626993610f1951c618886d0a8df026c657546d9b5a0f2aa35d435041d51a637b86ef0c95519e03380e7014201eca30d4330f11517e18783bca8bb024c159541786160b2a657c735195d50160fe93bd074a5006458880d915620329d6d3fd0f854ea644287dea6ff0ad4050935b8fc221743c54f6f812e040417694169e5f08942ff4dad913e206a657c24906260b2a3b5c85d0ed531de0678f2f00f52fde36686b690174ea4405489f9142227a3cac795019d2a6e75994071d3922de4278865116d25e60b4836a925f0d5c1b541bb92f22a6ca29945d280e3a745fb8ecd03ea01a4799892f0e761cdc39a81bf0376009c01a812103e231dc78f8caf1b5a3d747b784a1095e12347a94f6f85fe024c7b74dad9d9a3a7437787390e6a1be465a84bd09863d547ac85fd1e9e150c2ec85251b5932d639c873501c61adc08186d8995f3ccc78f82ff012603d449787370e6a03842468f53195e0c6c77f9415047218c415a86b10fb61af4a004caf9e663c7c17f809301ea3d74257940498ef02e4a2c4bf7925e501c74e80691e661cdc39a81bf03762f440198035024207047338e83011e03ac02280a10f0e1e1445488a70f1e1fbc3ec8bf70596038417e8317091a0cb47ae8f530d8612bc7aa80cf26aa07f47ac4bf79cce023c7998f1f05fe0ad411c82371dfe0a4c7734be39e661cec39b87390e6a0f0c1f581bf03762f4401981210382399c741808f01d60114050878711521fbc19582fd05fe0b2c78f4b9d8fb24dfc195492f8e761cd404d809705ee24ba54dc979173a2a6c190835917ae0e925cec7350dee1b9c14e862b173a0a5c3778ba91a1e0d0c68e86510c96345a5ebc3c5275a202a5cec33f07320d2c5f18bd70cba2f9254dc735173a0d0c39a8cc30dce1bdc3778297053a18ac65a86510c9632f24bcd45312f2518475983210dce1bdc39a8297053a18ac65a8a9b18ee0e641a58cc50cba330a54dc2cd28b2501c1e28e9d1e3e3bfc40c830507021fec9ad4979a8c2514ca2e8f33059a516439a897d0e761cdc39c897918ee0e641c7839707d633145fb8a9b06aa06ec5e882211cb232bc12a935128ab4edc1b44979864a0c8c1669459280e1cd44bd89791d3a3c7ca2f82cf05a23bfc7738e6704720a84a2a82b91c6e3a0c3ee945702d622643be8078a8cb1c5c2d48748a8c70d5c1b45461a8a2202c45787f9059a0d64a2e945328b23c7c154935b1dfe517e14982971dce0b3c799535ba8a60b34a2c8f1f01264d6c16782d31e66399c1518e370202501c74e80990e6e1cd40df8bd1004e00d476681f51eda1284071848d0622516e7a984af1eb9516604c873528b54d6e04c82cd0e6a3b9c1b482a1053a38dc799935b1cce0b4478f824305914d6e0789457280e3a74a2a8e83022a05aca0f935b28b15176a298eb2a8b70b2401993c4a8b3026439b94551d0604dc0e081baa8ab026439b9454a8af026439b803d007e399c7419455824207740de545387820c741878760a8a30d641d2544f81fe4f229adc79d11521dea711d35b1c45513639b87390e6a4d54261944b8db21adaa24c6f70dde1cd4a23c64b0d75511625e80e2a887130c2e353d981fa4f62a20c121278950fe038815ea87b0c741e0543b86421d82a1cc19d07a60414114542f86ae50ba770c8a70fb139667708e591cbd50de01e80a2a78f22643e84eefa78e3bba770c2d505a23b82a1ac7c3286722643be541f80d6507aa18c16f041d50be1b493a1074950b6457880aa78f0b3416793c71e4d50ae08694298be208c2a13c3f9093d509604782d50149508e1cb83baa8431f6ca00d401065939661678e58a83f00fc03c541b973e0cba7b7c0f528093c16784863f1edd1d863b0941b1e0950764548786a79b4f341964f058fe606b431b8f04a83706b431c8760a8331e343ec80cf03620ae2a0bc05901755056049806b04723ac415a87cf282722a43ed541180d63ac2a07c68f1bad50360f981c52817033c05194098f1a229c3c253d9812e013c05d4b07960e2c5412e8b70a7ab1cd4660868f19793d16027805103dd1db625784b31edd1d763e687d50eba1db43bc88311e894f463c880ce8ecb033c3c687910eba1d943bc882d1e8b4f6403e47618fe61bbc37b864f0ec13cd644c882c8ec31d840d687390da61b046ca4f1d8faa21744184ee58fea0cb276cd3d71db13ac611c82888ec33ac43b08e3301de37e69eb8ec88ec31fcc0d687611e323bec78e823928120c24035873b0e721bdc37786e705421b4c3238ee50c560bcc31c82890fa21d944418df91e821afc5ee86a1055a32fa6fcc735092a124479a8f3d0c4619c46fc4f3987e6149421b4eb18ec2025c3f98efb035a502c78c8f1d078203847588f3927a93ac611c830900d65034a038eb128120c2403587370fa21f543b2876d0f2220c406793d103f63b247a393551e8a3d02a05c7350122024c7588f1d278a0c549f9c03305954f56a04830900d6033c3c887650fa20f0418a8f1d0472503279cc09727a24f5474ccbd11d911d860d694090fe63bec184806b0e6e4fcc73193c7011e3c741dd940b281e033c1e080d901c24f4476487611d324f540fe8ef51e8e08842e3476184720c240358737280e3ac479c81fb0c7e3d1c14493550ec2)) (q (ReplayFast.packedGroup 6 0x39cc2598ef71db620b444c8791019e07cc3b08cc38e6e330a580c7970e6e0acc7a085c70e6a3c4476184ab1602112c2208f811da60274246831d07f21adca5e8f6496033d040d587971e223b0c25582b30e6e171c0d3873b28920c7418b8f551e663d4c78f849126aa399c17b81ed1d9a13940e282d116013c4637b86ef0e6a0bf4a234ec38f2e0acc39b8f410b8e1bdc37787351d86112c769831d288d3b4e7aa85e31ead3b0e3cb82b30e6e3d042e585130122019c76180cf0f1a1e4445388990ef220b47bb842e9d870acc39b81f328920c74661cf5526aa3b323cbc1ab0e6e0acc7a085c70b9a172c289809100ce12942238ed328de3b0c73987f31e3e3ccc18386c309ae210c4228899102a20b43cb8435019e06c46614ec386363b0a769c447094a06ac39b82b31e82171c2e685cb0a2602440338cbd1ce63b6c76981b126c2033a769c6ef0dee193c7949364997b111c25280671d860bf418e83171e3e3bfc11c876d085e0fb41f98f8b1ea51db639a88291062229c42e88410faa135c14486bd0c621ac20d5c73705663d042e5809100ce06ac7a3830d1da632f47888e730eda3dfc18393d5019e4d8c9f653d583e60f04766536387e6144c0338791113220b4a424f7fa8de0f0478f4f11861a1cd435b86cd29853b4e0d5830d1e823d1c9f680671e820acc39b85cb0a26171c2e68447094a3dfa761c4a50e6a1adc35d86bd1cab18c49b141ab9e820acc0488067199239cc2598ec31e223bdc41688990f22033c0f981ab197a3b4c766830f293d32f639b935527d23d520d5cf41199239cc25980911d863c4403382b31dee20b444c8791019e06ac0d881f31052229c3c28473197a50dc72a4ef789661cdc2e585130b8e019c77b83ed07e63e2c7828f8108693e2e39b87351ed702742464f1185fa4fe4a4e4ef789661cdc2e585130b8e019c2178437089618fc7884ec39e82332473984b30e6e0acc2e385cd0122019c2238f8b26c23dac31f8ef71dfe0c1c9f480cf03e63b0a7b5c0671e820acc39b85cb0a26171c2e68cc91ce6111c9b084b30dde1bdc32780911ed64d9277bc7370e6a3c1431f809d091a3bdc01b9416a6cb12cc9ea9363886a4d8c26b536189664d827c5c4471e82332473984b30e6e0acc2e385cd0b96144c0338f7f87e64d927b5c1b1019e0bf41848f6a9e830acc25f80e10b0e4fb2794c63f19863bea786d3d5197d3b6e18183091df53b26039830d01c532f639b86f70dde1cd4664864f1d924d547698edb1d8619c465e4ec99efe3e2c3388f0c9d8b1cdc76493551e81395639b8f2926aa3b14a3a8e549e5339bca3a8f289e1b1bdc3778735299a3c32a67c7390e6a131c2548f7b1ed30c6ca254f5d889611047b44f47813a1cdc39a848d07f200ac1868f471eba038aa5cc4eb0db13e36040943504293e0622584471f02178c7bf4f838d8613527bbc00900f93cae2e684d69e2b18ec7584f119e22178c7864ed9862e523a664c6f70dde1cd4188944685670acc2c18f831eee3cac6648f591e2a07cc76c4f159f1a3c5418384b30122019c11c863f27bd332607380f32971330e39c8735098e1b0c36b8cc90d2e330a795c5831e563c647ac54cd8c9e32f631f8cbca8eb0c2ca3a4f158fe63c52a65c2d11969530e7478f54a93f3d1c9f48ed69ed74fe477f4f47813a1cdc39a8f469ebb040424f4f478972043ca61848c9ce706b47ae4cb5807a0292159c09100ce1cdc39a8cb50b063e0c04e84c1297612347bb8f2b07da0fe47b580430882527c7c484911ce6039ca5282fd06220c6c7a38f1505a208e4159807d299350cc3ee54a5813a130439b8735091a00aca5286b6a93f527c25280f30e6a1adc35d86bd0c6213549b194c4a98f03c425587649f07160c2c38f82a983128c03383f32981531603394c1888e10c2731c0f101ce398aa5fc0f1096218ec3b254bd8e6e1cd4a6254098e6a026c16580292811529604e94bea8131cec39a809b058e0b2c0718243297932d665a9409293f0c747ac540987823d6265ac1af036202440338cb5098e530417e8311063a0c5ca528f1f293e3ccc073803d05a2502405054c1996a12f439b87350d6e5304a62c09d091a13bca61c02b01c553062c593ed87823d4a65ac0910e6e1cd4a60809d098212341f683f9093e027c65a82fd063a52949f68f4e996b1cd4a60809d0e6e130424683f9093e00ac0718101196953062c5943d1ea552fe27780e2a97b040c17d54bb81361cd418b82cb006e1cdc260848c995f12f437b86ef0e6a026c6578317288d4fb6079844727d952c60678041296152e673984911f1152967ac8f551cce162ca5254b78f2e033aa5acf1f060e3d72a59c0cf29631e34453877900f952be0b5815aa95b019c0b7815a88fb19c423e54ab914e210426a54a9a866210a3b2c44d00ce1d923b6c76d1ef612ac7c254a78f1a033aa52c4911ea5528ea458f1ea9434f3478f82cf1dcd527e2588f4ea93b3d741848efea93718fc75853dfa7be0a22a4cc68b0ec1224645588910dc552460339490a92f50cc3f8549582de03bca49c067010152460208078a91f18c435d548d80ce3d2aa45c2ff1e655226033804308ae01eaa43c44d08615216226842ea907176426b548183820842a3fd3fd0f714fae00c80cf27d61d7aa3ec85d0fc151ee18886baa8f301c42998160a8ef) (q (ReplayFast.packedGroup 6 0x19c067815b094212b428985cb1eb131de033878d0f22229c44c88410f5231dc7538dd91f1131de2238f8297ef03bc0788e991cc50cde0d581bb00ce1cdc39a83371d662a6c7398099037e515c01a81211d0605ac5fb8093060e19c47a9848d1e9e128425c84bf1bf23d547ac844703fa31da5fbc2b306163c7a19bc1ab0e761cdc18883371bf23acc7aa80991dea06fc01381211ba206ac54d8eb30e6e02640df81211d0605aca2b8067094213042618f531eb23d3c1f98bf69ba337440714e4f819e52ac3c64df9835603bc07380f31dae39bc5e88eba9bb31494a578e8a9ba3040408581f097ef111c292807b085e2d169f78778866f12f45fb42b383561cdc39a8eb31e3e02649f981be83570cdc07780f103560acc6fc4797863a39d2159ce8f03570cdc0788f33052e0acc0d5833701ce03cc3cb8f551cce39cc2488f530ce23bfc73987370dee1bbc39a864f1e9e18fc6e842b3866e03c4799833701ce0aca3cbc797097a2fdc19b80f11e651e5e19b80f31ea911f63258ca0866f0cdc23e8761106e11f67a78dd908fa12843cb81ab034e1cec39b84ab09623d647a985c719864d54248848f0bc613940f68e671eba07145a24cbd862e502223ec33708fa1d8423e88378d163b0a23ecf4f1da63a743cb8e550122019c65e83371c9e51bca5180cf0f1e22a441b878d114e1e140d58f551ce611f47a984912996399a769cf651c9d3a763cb8e5501220cdc727946f29461cd418d8f55097a1aec31887651e9d393e7a787971caa02440338e4f293a033c3c888990fa23a7477f949b1ce53a763778e4f0dee193ca4e87971caa32f40d5809100ce1cdc39a8eff1e3e39cc04d863f1ba24f7c6eb82330d1e0b2416693cc9c9f1e5c72a8e4f1e9d39560f98cc31421393e72783372916024403380cf1dfe1e4444c87d100ce3c52727cdd9195e3c7a6ecc7971ea932f619b8ed30ec250f47694797866e1ce4263879709421294a6786d9094a12a47bd8735094251a43584797866e32f43b08796997b50f43cbcf4f098e0cdc0d587370dee1bbc39c87350f2e1b5c65e87f31c9e193c4148dd31df618fca078dd0997b131c19b87390f2e1b5c6ec84470356019c39b8f33197a284473985cb0b8e1b0c41485130b9a395265ec797197a51bca5a83371f023cca65ec4c7066e1ce43cb86d703561bdc377864f1ce63ccc414c6c31ba51e5e6ec84c7066e1ce439a8797066e131c6ec882d0e6e20a450885cb0b8e144c2e68cbc905b1ce439a8f689053376422383370122019c39a88292916033c3c68791114e22643bc882d1dfe3ca403e80810c6200240b386bb085e0374289815702c63a72414ced310520c0477f48299bb202440338735019e3c7ca5d8317291e20a2769c3371e653766263833703561cdc39c87351dee51bc76987f30dae3ccc7c28a111ce63c7c25f86c31ea619c46ec4f85866e3bdca378ed30fe63ccca5a8f81888e024403380cf0f1a229c4208f831ce53b4e07084c31f0203841e084c101c2111c19b809100ce1cd47698ef71ecb51bc78f4ec587e63b1277bc4c7066e06ac37b86ef0e723bdc36b864f1ce6374c3618f651e65374e39b87351bbe376434b8dd29def03842618ef71f030f045084ef781c20f0477b4f6581c20f0277bc0e101b6111c19b809100ce1cd477b8f1f0596090c77f8f331dce0c04a584f058db21aca77bc4c101c2111c19b809100ce1cd4769d48b019e1e3441488a70c62210435986bd09a93b160678ec50f1d332604e849a88fb0fcc23e4a1183f63d6219bc297066d20a63c88899105a53047a943379d1e06ac4148f55021e28442508336942320a47aa810f035628447ac84bb066d28464148f55021e06ac0fd8cc9066f2fdc7a78e731dfe1cdc37b86ef0e6a18fc3278a11142637446508dd701c61a3c1858dd31e3e0cdc1568bce97ef1cd41888bf6999320a47aa8eff0122019c25c84bd1ea63d3ca4e8e7307e618fc0678791113220b4a4348299eca3bfc77b81ab0e6e3b4c2e585c71992144c2e68e731e9e1cdc37b86ef0e6a111c782863f0c9e20a46eb8dd1114e1a3c42084d69da706ac04884c3097e3d3c7398f530c7e0fcc76994c09eff20ac7bbc8a9106d3d9625084a5095233247bd4f4781360c2c0714f0580ce111c7824ef79dee3d3a7a0c10b01c53c460858f109e53019c067878d114e1de403e800727bd3c461f182289def06ac04880670e6e1bdc3778735094a111c77b8cc9293a193c7ac8eff1ce607ec31f80cf1bae37443c687910d1e229c44c8841105a135c2d48f05885e10d41f683f31f163c147c24ef7888e12940d5809100ce1cdc37b86ef0e6a3d6477f81fb1dee39cca4e864f0c7e033c6eb8dd10f1a1e4434788a71132210441684d70b5210d277bc4a5035602442608f5307e63b4c31d94c09da720ac762c8a9106e11da159ce6728ea3c7a0d5c2b3035603bc07880f319863a3c76241ab9da606aca4c8e8f03553b4e0d58ec3a87a39ca0d5c1ab1e9d2c0606793f502b51e5e18e944a83570acc39b8f410b96144c2e3809100ce06ac3cb8b011d8639cc3f984b31e663b4c6618303089607cc0bd8edb819e1e343c888a711321de4416807b001210ba761c2b301221ce439a831b0d6e1aec7bf86310db25134a5293d5287a3ccca4594c71ea52c063cb81ab1e820acc04880671602) (ReplayFast.packedGroup 6 0x3d44038815f02c600cc00f812b0252330c0e085971796032c0fd93090a6614dc983870302f2507c3bc877b114e22a43ec94190f3a0ad456c8137059a0b3c306836504fe49c25e5c03f01e2045c11c8091060201ac3c78179260e14cc97d80cf26111e3e01f80f1022e3a523c6c0711795107ea358078819f12c406793df0f1a1e3c45388a90ef21d7c03e841f00312f2e0c5815e830701c40c18bca8367024408b81c303653ac60c394769d4f177c22d8f8c9d3b186401c4e99892a4b0a74ad41f1d171dec741c8a90f3a04e2737c2db0ffe1fae44687ea9ccf117c8b74e6381e2507a72cc7530db13956272846e9c6f0f9c3a14cc381fe025c05d8229198637e61d682f2998703fc04b80bb045608a41789356997b01c40c4815e98ef18ec96f47db87620bca399c5650e461cca3d2c06b0fba1e943ed4be397c607140e1908697c742d40e4912497a30a8485d483d8c76492a3e6c2d1059e42ea3d4c2a123e60b3ca0a863b241d020604092930f234b5c95d8301054249c416794150c764bea39cc63b23a10a26150926281031ce494992d7240e4aec82191bd00d60c04048823901e207e4040816702de05cc0b59239260e455407f8bd081031ea40fc80f104720244180806b0512455404087cd0f2248e23e6cf5101fe06549e487b7a6b20eb411440818512455403581c103c248e4040877d83f203c43be88990f861ed62cd8210810303c403c804325e6020424a87b726090a2608d80f104720244180806b007e507c3bc88a70eb61f34a0c8019051210a621492fa8f5307e4078823901220c0403587b5247205bc3d481c10f231e44a0a82b50fba1f6c44c88a90efa1e3c04080cf08464bea3c8c0f1060201ac04b82cd059e49c402c80bb02064c1441e88990f22033c25292fa907b05bc035877d01021ede22392fa8f5305bc08d81f9012201ac0da87b90f6e2264454877d0f521e3c040883d29591ed60fc80f104720244180806b01fe1ed40b3817302d64c1c8aa8bd183c24f243f082cd26120ad43ed88a90f1e1fbc63b832b260a0f0c54dc5f104591ed608d81f901e208e4048830100d61ed415a87dd0fb62264454877d0f521e3c040815b107b033c21092fa8f6b03fc0788091012e0b34167944f24e2455402c941f01761de40e088a70f6a06d23f0c5e704551f5621492de8e734a4c96b92072576410c86d8301012208e4078803d05a21ce415a47d18b8e172428385968f774ea43dd47398fc221743c580a48dcf205441e44759d1e06c2159c8a70f6906fe25e849a83630acc0d881bf1ea5075e04780eb05aa011c05041bf81321cec37387370df632bc037829b054211d45e88105033a3bd40df82fb03ae007ca2c837f01163ccc72c8be30dce1bbc39c8231073e15ac39947a5913222a43e587d10fde098c144876b8ca20cb223ad4070f4a069c54d8eff1d9a3ccc77381f501ea4f1411a8301012a069c0dd811302423a0c02487d527be0a2423a876a8fab18ec7a7476b80321dac3ea4caf835638da508c0990f41214e39a94168f4b01a40358e94836306c40d587a4905301cc0af47a5853638da3b6c53f0b9506c675982b30e6e1ce40488f531dfe3ccc3d281ff0eda39cca2d885326aa330c36b80f9142239cc77f86f70dde193c7a788290c7e06c47864a11835638dc1508ee7046a0c040358df890a732f43b6c1ff1dfe3ccc0d58e370e6e214c2618cc30b8e179c7ab876d05423b9a3b6c7370986172c28985c70b9a03e4251830100d608d47a783f308861db421748539dfe02445088f59095a162c0d58e370dce1bdc0ce82a110a6374c7a6862d195e3b9c799873b0e6e3c7c17982cf0c462f326e9c05526a5214e79981ab1c6e0a847738235060201ac39c87351eaa03e49ef863110a60c5c78248539e6603e47738f1f059e1b149e647a585663d4c3d2858710a532f67ac858b10a739cc79986f70dde1ce436986470d82374a3d2cf331d9a3bfc42987a5035638dc1508ee7046a130c07a81f3060201ac048873527be3b6465e4e11862e1aea65ecf1f01ea07cc180806b0122033c65e80f5060201ac0d58e551c6d32f63c888990fa2130c70848539d9a07cc0488f59095a214c25e8cbd035638dc25e8f3301ea01ac18080cf0f2222643e88f1f1c22395615094a09c230c0403587350d7a1ac43188eb090a73b340f980911e6603d403583011eb212b4067878d114e214c2c58f550bb2071c2d04df98c724f7a6ecce090ca638426e8c06b051131de07c84a7019d2fde0378bf68f271e4c0674bf78ac6157c045483781d25032416c56d0bfd1e8608787878976038a3b0c33901c50cde19d80e2856706ac1518e3683570acc0d583370ec1123644287a0866f20dc0d542b39d1e06ae0d580670e6e1cd419b8eb31e662a6c04c9407037e2fdc0198035022604843c38f53091a3d3c07084a1098212e425f82b3059652d47398f59012607f463b80ce8f0f06ac54d8eb30e6e02640df81211d0605ac19b8bf728ae06ec04a87871dfe51bc78f94a30ce239cc3d2948d03fa07d47ac8ecd09864d5441647a589563d3a3c3c09503562a6c7598737013206fc0908e8302d63bd40e0833717ee515ca0f877b11521e1c3d281f51d9a2f440518e668f4b0cdc79981ab15363acc39b8099037e0484741816b17ee507c3bc88a70f4a1e3418080950226)))) (q (q (ReplayFast.packedGroup 6 0x495a9b2ced11e664d8e0f393629e670dec79953639e3e1d0a9b0cef7107a4d4c90e805902be08e417f8081224a045c731803f0ef21dec7708923056a0b3409c935b8382222c05d5359848a09fa9abd43300f9399e0788e631cce524a9a9c0f105fe0b3c78e53398e121c141cf478fa6720b3c3c79134a69320fc3fc533981e208e417f8f1d056a44d43ee94331cc51a4e349906926130c7435c483d82be3bdc41e52a98c7622bca0851a18c764c92875c63b2645438618e80e30942130c3ca81fb20cd3d663d282b4907b3ffc7ac82cf107a21f27c6d35f045d3e2611881e526bd39662728e589f0b08e43e68f6505fe0ad443e8e8b1e2a1e94362804d21d6374c8704f81973e3c327bdc2f307623cca7b6c19504513da627386d89ecb0bfca1082b49ebb128434980e3063a49627acc2a124393bfe11c82ff059e3bfc15a4f5581260f0c3ce82cd27b23d4e1d781ea9dff08e417f8efe9e9f1b6457b4f4d8c7610d2752c413272218a2751cea51d461d0a79cc31d01c53bfe02487a49d1718ec93b484f8c76458a423c84f108d08fe1e183b882bf3bdc91380f502be407c11f90c505a2071401e80a10f1250cc7458079227a05bc75891a09df750cca4942b7a86601e211fc0f505fe3a2c89e80571d6246840b78efb03364aa411f82b71153117ca4942b7859a05bc07a81f30f061df442281c10176040c953845b0bbe22a419384d8847f05bc11f877900f2524c021845b1dfd08fe08d93cb1dc2221c15b82b50e3e145c1d0823f070e3ca63ba86e29df705bc07a8f29059e498c1bd8f3303821df403c949300864a7422e8efa8efb046c0b781f30ef20acc3be81b49e67015c0a74f2982de019c07a81f305fe024c0e38f29000e010c15a929d0fba504ca1987ef28e6524c19684cb1df53ca60f980f502de046c3dac0790ef21dfc15987c50f6a06d278fc3d507753c7611b8041056a532403c4e8b81ea070c0ba8117007e0a26745807882bf3bdc91380f505fe02040af90c505a207141448f15808e08dc76cc0a126b60ad20afd22702be059c0c78197234244f408d81c305120bfc167823700920ad43ee879f0271057e07a81f31db2057c89e4f0d81260b3c11b879c82bf03f404b82ff01260a84758926323420b3c11b8069056a504c0af94729db303d417f82a124c60b3c11b8049056a1f74a0987cb0fde098c19686230d8a3b62782c821078d0ff61fe83fb0e053bfe94e8efb892a4a9a77bd3d701012f9e0ca8be69ddf200c3fc4ee78f961f7276cd29d1ba64a9a040c1b101013b5e1bd8ed380ba052a766c77b283a028a761c78901453a9e0e080ba9c47179c2f892d1094e4b32661ce8b1cc532d69af84f897cf015c0f08cc2915f3c7421848ab83f62f9a454c0671d4d1e7617f879c914f01ac9ef48a1812a531a44cc301297d225e0fc94048ebb01b43ae489583ea3db2447c4a7290522362568f389113023ca33488783ea52b2442c4a5298922060478cb490fb0c14a0a48778356388a43aceef036101f6033807c80f3019c03c407f80ce01fa03dc06700f5029604780a48153023c05442b581260ad20dac091036910ce0368432886301b421840a1811e028223cc09508f110be036842e886f01b421b443580da10d20adc06902b511de04a847688f7025423d40a3811e028a053c08f014d0ae604982b8856f024c15b47338e0a1cca439c18b10511ece45087b2909b228442648079142201a3d8c8a10f611f9e45587e68a0b2264282476391321d8a438c89910e11f2e44c87ca8f3f22643cf4865914e529a3adc8a70eb520d645388809047229c41a482190462082409c82310252006411880081f7219407d484f90ca213a435c88d10f921a6446886a907f22bc41f4815915e21da304c8150c11219e40a888890bf205443a485d902a217a422c8151089209e40a882690b72174443485590ba21ca428c88510b5212644288508f8b22143e2479991521e623b3c8a90ecd1d7e454875e904b22a441247c991521f22371c8970dc5211e44a86e2907f223c371460990d218223ccc8670c11168642a85a08a0b21242824767908e141225bc83f096d03ee3cc80fa80331d9c00c47638ec600623afc75f00311d6e3ad8018883f03bc033841e836707cc0d94ebb81364e2a759c09b271d0b9604d82e49d2b04349b5462b8e0e18aa1bfc70906fd1a0e39a8682851f01cc14742cb81360b2a161c09b05850b1604d82c4858f026c1634e4b81364d22164c09b0591164e39b85928d0f1cd434345958e6e16522cbc7370b2d164639b859082c701c40b1416580e20592045c06f011502ee04b80ba82c301c40b046298e0e18a2317c7070c5d18b6383862c8d0b1cd434246898e6a1a22340c7350d0106e604c81b8837b02640de45998e6e166223ac47308e9214e04d88529c931c849d84e4580aa4db2720c073267138f60d58e4a9c6706ac7244e2f83563912713c1ab1c8138860d58e3c979706ac7194b9d835638ba56cc1ab1c4d1f660d58e208f230c74a22415f80de1284071831d255612cc94f408181024a4c96b815f2472481c3c890430a6e3ac48aa479d973a0ad229bc0f5022e05d40e1803f1d29057e95d8239240e024496b8301030645540af90db01d60b4402281c926fd057e0c5818322aa481c3c89043007e4b5c0788117257608e4048830100d6) (q (ReplayFast.packedGroup 6 0x1e3e9a9878f038644d2246c48d1d6207cc07a806b05fe024c413816f23b611743628e4f094a4742413ceb103e603d49a9879d059a02ec0e081e70f4649fc8cc87a988ba1df4a4947a381ea0dec107949308ba117c7be92532665083e07a877f0f8a083c1e1839f1e3e1c143a1448d83e603d40ff823905fe024c04b87a302ea05bc87e8071091a213c45347a38f3a0b3405d81c11dee1e3a268c081019e4f5c8f6440b857250bc09b4409810213443d4928f256a48042048197229a045c43a92350386068c9728167092a4b74229804b054204e493687a30c46209c2054409860a013c07e808b1ba60a8421c92dd24da4b7c311804d0c760fbc204941090eb3cec79e80fd07a650e40ce8f888f53134402780fd00de025c04087a9251247f418093d7246207cc07a887502ce065c0d1818f228a4b3c8d681c3022e0a84933823500923a2c96884bb01c60c7496986390602374474187ce9d17175c28d8211275a056a683c3010c721b0463bd3831ba12bde0ad93cb0f3521d60458dd3054210e49619267258a013431182350c760fbc6e884098f9e209420447a9955221d417f87a89553057c8fc44d181fa01bc04b808115524a3c90092b525c601ac182809115ee13440b3819d032e068c91a914d25ca07cc07b8e8a89a3025c03780fd15ee480404892b5060a08e4268923503e603dc63b88a689a303f4027808b08724ad4182806f012e0f4c11885cd18ee50443eb884515ee134435f880925cd2bde25084a901c60c749734aa981fa01bc04b808115524a248fe92cd00d60c0404880f915ee341c0b3819d032e068c9189145259e07cc745c1c30bbe37be43293e69a0f03e48fe8091060201ac02780fd00de025c04584390d8a4f5c91881f31c9e2bde25084a901c60c749694aa990ea47e490a823901f20a848f986c51df521d603a81b2907b00cc13f47ed83fe15142ef85ff1bde0c9c68347df95520c9c57b41b38102222c0d94693872e0efa0d9c08102be033c0d98eb100ae03d40f9823900d60bfc04987df1c4e38fc7ee811b10ea059c0cd90650fda418c349879527a251f49fe82b502b60b3428d80bb20ce079c25d935d0fa11a4e71f8e2700ae20f425082390d251fb604987ed0bbe1e54432947d0f7e0ad410882cd1d4d1a4e43e8f650c621af434948758102057c06781b30fbe38fc71393630102057c06781b30fbe3ccc152483d859a4d8c05d47ed894a41623efceb100ae07cc0cb808b054220f40f387df0fda119c43a887d059e46640b8928090eb46840b887388fdb10e407a823900d60bfc04987ed28223a2c43a87948fdb03d417f87cf0fae4feca0988450fda0ad4167927f0d8a1364105832e9d1703d417f941121d612947c092768fbf0a8407a81f3047201ac17f80930fbe1e544538875a8fa0ad41678e8a8fbf0bfc11c81f30fbe0ad416788751dda49dc259874325060f5440447df838203d43ef4eff859e3d6277dc2cf1ec920f67bd93d88367222c0d9816701ea07fc11c82ff107a3f0c0e18eff2022016457082b51ccf0b347334b9f82b651fc0da4ae183e61f7e3ef87c5173d1236250916d09523ce48b941b3911607fc11c82ff091a06cc15a82cd059e2b8480880591ccf02ec0f583af07752b8607a81ff009e3d5404593d9054244d40f5816902ee0ecc8cc928102c615941cf41b3812e03d40f9806b05fe024ca09947d28e62b840d98fc302d205dc7ee906500e2058c29990e120ce12d483441b3809e022c150846703664a040bb913495c30bfc03580f5012607cca09947315c23f0c831816902ee129c7ee906511ba419a570c2ff0fba4f1ca0882a103663a2a46ec53302c506ce17f87dd278e504411c871d0fbe1da43e580f503e601ac04982cf1e1a080c427811702d206cc02481b50742098c3b183890c06140c794448d812e07fc11c806b05fe024c73382b5059a0b3c570848d2022016405d81eb0e7e0ebc1d98ed111ba2aa41938af70da6137c79c448d9ba64f641509275038244d493b804b022e0fbc09c848d00312b8616681ff15c2404402c80bb1def07ac39f83af07663b4455483271e9d3b46343860d0c3609fa570c1ff009e022c9ec82a124fe07ac362873f092e3da423292810bfe177c5704e6781ea07cc3ef87c5107a3f0c0e18b9f973e083a41ec23901ea07fc7aa83ba819f057c11c82ff107a03c40678ef7216a0b4415a947d0f1622023cec0f104720bfc43e82b51eca1f7432c8efa8b5f08e417f82b50fba50cc73340cf8102222c77b808101260bfc0af8239107a03c42d780cf224a059c758918702e6495475891871da2025c07881ab2486079c3ce82cf243a0dec929c7431ebb0f54398839e8f3b07e411c806b05fe024c43e82b50f3a3d94a0983c328e63d74925c0dd0771490e02b80f104720bfc05d8f33059a487415a80410f49033e0b3806b022e00fc0b58179230e49540b185332496495c0fd80ce8b5f3bdc41e815f01024d849a9921d00b203c403582ff01263ac48c39365033649549b582cd2486040c929935b0b5d490e7589187017607040f381f91da206ac03580930b5e494c24a92430e86010c1ea807910121de492c88650966492a2d7c11b03f2116ca49877927960acc432815b036a12842d7536b84720ad43ee94332926112c9255365a6a648740d593648b5f16bc289857d0b96) (ReplayFast.packedGroup 6 0xc149009235038a03a40af82a124d9057e1698f148253072408b803d01ce0a22067c1b30102057c18080cf01ea0e0c8fe90a904720b4415a87dd286604a48898eb122fa10247f6803d02de01e2204c0f523fa08e418090a905a20ad415091f3008e1e92094c0f5039a0114094438388120e0c86684b702ea05bc8a28eb1235912de01e81c501ea1236766807888170d5c1d14383860208e41c1803d08150e0e29b90871d6212dc0cd90ed060203d40f9909b02360e041c1816f091a131c0e387a8896f14dc8438eb1213605bc9a990bb06f603d484d8537210e05bc9a990bb096e07043be9493089a438a25bc05d029d102607a84b7219a40bc0e282a10812011c933440986020a84933823505aa102225bc4b7047203d4180866b0f163e92335c23901ea0c04335878b85a2071415a947d0f16029a335cbd102ce03d412a8f0d04063e1225bc23901ea07fc18084b70f1a19ac0cb82a10f9a3e1443e81c50f4718ec871466b86022f8c3358bd1008a0a8489a478d81ea3e9416881c515c20ad2335c2cf1e2a012484344b7847203d4180840b1f4a2f4411c83011dfd102e07a81c502530b4476c40cf82be0c040d98081019e47f485491ed04720b4407582b528fa1e2c09488811fd904a6150943923e6070478a40cf82be0c0403581b30102024406790cd246203ac205902f0252059c25b91ad1d62058c8a28179259e14cc96892c503f6226225bc16707a602440fc8173259e50ac866803d259a12dc432877900fa111c96244b79e4e128471184a70fa24b42094c40b205e00f41e980eb1e4e3c9418080790ef61e04a0e892310aa12dc8d6818b1d621e340b191450066007c089812b0252072409b80a106ca0b3416a839f24ce1c9c391827f0e06187c313860d25861f7c22b86bd0cd512de01e80790ef6248c3bc93cb07a6024403581f90236056c43284b7259a04343ce9145032a08c471185eb259e146c968479d839204e225bc4a910124b4a205c0eb06020a84a1c9267038208d416a8047081302843c4878b0f964f1c3fa82630ed637420afd1f902be4a220d9c081081206cc9479201256a40e49eb92350b5e12dc20592e28f230da43c7c7fb10320f12205c5af01de07cc20580790ef6248c3c791b31d62453408b81c302711e3e048873982361ce2205c04308151ce6182823900d601e43bc93fb10ca1d6c3ea94108b5f05d40b7914d1d6246ca25bc0ef03e612da268c5df042112de04884d1060a01ac43284a525bd10b60ad842ba6f60062205c49525b9083e07f8cb483671024713808103664a2479291fd205e01ac180809101e212dc8a28eb1235a07e408d8be7246205bc20592cd0856499c1bd80571d6246b4078830100d63c942d787790ef64f2c432882502b610b41198017000e1ce410792c50a3a4b3c0cd8f5c8e7309fc24a861f2586115c203442da7f6374421692c48b5f522474c442b82de01ac11a949100821de43bd875f27964fec0ad8dd108564b12205ceb1235a47f40fc8091081605bc43284d18ef21174a4944b7a3fa045c01f93d72462070c0ba8cc2884703541de440b894a4b12107c2f10e8506ce205810315521024713808109a203d40d98fed109e444c02b8eb122fa05bc0fa9353084647cc166837b017607040f38495241a010c03c877f041e1f140cd82110bb6485a0d9c40b09a22aa42048e27010206cc25b8eb10b5e059c0bd816f23ba3ac402b81030e720b3416780bb2332079c1bd8f5d1d451ce639c887c884703d411c806b05fe024c15a887d0fba504ca19947300f2524c0218423092a4c522d7d3531d62015c0f980f502061e7416680bb0382079c24a85af23924664a44837b0efe083c3e2819b0422176c8ee45af8f3a015c16680bb038207cc0f3935301ea16bc1bd878f03361df4a49948908be4c7a3c7c0f5041e3c7ca448f610e8516be07a92750efa522225bc1f301ea040c11c82ff0126025c25b816702ea05ec0b7916f21fa01c40b1853322e2458c25888a70c7e1e448b944b78f1e01640ff81031cce1e72205c40b11160202246c06b0126117ca49877927964fec43288872822146c28e85170c7218d43d984b6881712340b38aa9047201ac204840b01ea16bc7f69215109e444c02b8eb1033645f490b81f508b6177c4139493059a1dfc05d87c5290116be246840b02ce2aa40d985af00ae01643c745af82ce16bc758819b0f460b3405d81c101ea1ea48ed91dd08ba1b142ef9493295213623d4c0f50f5203d4999877d11511e8e0f980f5047201ac17f8093056a21f441387dd282650cca39949308464c8a2d7c1f301ea07fc0b3823900d61e3c2d78827059a02ec0e081eb0e7e0ebc1d98ed100d608e407a816703e616bc41386d90fda1e8c29b916f032643f23d1c0f50f5116be29b916c8817059c554823905fe10240678fed23da4d4c0ca818b034247cc889917d0b5e016401f8e63022a0b343bc877b01763b8449181c10815123655484091c4e0204268848d1fda213c8898eb122fa05bc0fa935323e63ccc0e081e70f45213e11c82ff02ea00fc73193530ef21dec8f993fb1dc2248c02c9411056a0ae438e82cd285e0d6405d83a50382203c09b8807022a0e22246c4d11552102471380810366123400f805700b250fc3c7817502de43f2413c2ff01260ad47b287dd282650cca3984cb2925))) (q (ReplayFast.packedGroup 6 0x5cc87a8671220945568a3867122e94536845817320e5451608680ff21112d168ec8639233d0e362528447168a10d21c2c3850dba0e3285fc2ff060242fa3f1c8670fc543862b090e0a27b0adc3c45135807a028a050d46101414496073803d0fba0704051511381360c5407150fd822a046c83a50ed8ebe1dea580c069160143ae0308038a1c31d3c9cc50db81ae035435b50d7896618dc21850d58d860cba866c12702c942ee18a83b8a16b0ab434792c0a15302e40f847518ea21d0a84dc5070b25053e09081b88293053c00f8148a0d31a3c3a350398e0a40e2833c31705c940e63a68742a05f4e64378862aa03f20041b44f8d83fe17ea7c4c48703513d86386860d090e16447b086809f0b1d541a586d29f031d5c2fb4f7b82164dcc2fb4f6d8ea61d0a7b2c75309e217fa7b0c68b0b461d127aec35507113d6620984689eab121c2cb4f51843617e27a7c80f069e24ba33bc68f0ced3cf6058849a9e7318343404f3381225142794c4870b213c9e30880389e4b1cfc3684f1f8e0e1d0a78ec7550e853c56308860f00713c3678385fc9e1336b41e34f07843e038a16cc32705b10ea61ab83a89dff227c3954efb8c0a19e277bc06b10623cd49f293d1001e3742776c095095e2192773c09701fe038a76cd4271ed51f7608687dc9d6303cc07380f121ad3a9e1f9844d1d4710c45a2cb4500f91e1e08687869d3b07340504e99808603c422b807c9d07184c3404e67808611042188e23968a01ea65ec127197917062e08cc38a0e164265ac1270371226630986b690eb1afc9f8466b8ada17e21f4c0a10cd608420d4c5070b7616420c1c1b91d5604bc2c8415f859e08dc7b240818102057c74792ba82bf06a4040815f01ca21d407780f301ce060c7479238830732d41f181ab11320fa40c1816702e650a487643e9a89e078417783e89133059c11885f127ae226265ad3d726092f9e2f18be3897617225e8c0b903d9083e020807c82bf057c04081a9041e21d2570c6b902521ada3dac61b1d39083e747820f02ce51dc91c816f2379083e747915502ea48e20afc08102be3a3c903415f810206a410788750f6a4fa40b383e302160c1411481c103c2057a454c8a902d605e48ee48a9a1fa05cc8b74899a2aa05e498347b587c6517c18287b522aa436c0e4815f853a057a3dac3e30f69213e0f2878c8f6b042c0d58167045208c40f291551ea205e4983878d8be61d0a1ebc30f06a1057e86d815f24e1083e0408e8f252506a604083d703520394061820f1e4a3c9c3c6902f01de03cc0739231259a433442787b5053a499a3dad145007e08d4962844d0c7601fc5cd8dd0841f06a4040887501de083c3da91ec909f513c0f082ef07c23e323dad3e9240d083e0d4887501ce03bc040820f0f6a42d20c1c18321351ed69f490da841f0204747820f035221d407980ef0356020491c944f03c20bbc98283e987c60654116933926bd083e0408e8f035221d40779239035221d41eb820f01010f861f483e10e85083e079930522aa045c01f889907c608e405e806b041e016c979845700fe1de43ad83ef25f5083e7a881ab0186039410787b503ca1d0c36780b906a11ed606180e501760b3424a87cd0c464bca107cf5103560384188833306764c2c05d863903ca504410793e508721e0403f4427823e06140a341a981023a3c95d80811d1e06a490343d98bd608c2176c3dd0e8506a61eb80810352040408590db24720714182815f113106a643a83d7060a08e4040842705da436c01e80790ef21dec770941d057206a405142ed87b20c1411c82ed289e455408b803f00f21de43bd8ee112460ae40d4813888531b8c3ba8388884f02041eb8875084e10a486d803d00f21deca0e884f22aa060c91c81c5014510a604083d710ea10a421346cb8d961d0a214c30505da10a491c815106421ed48aa8057017607044548899060a08e4a48877927f63b84a0882b90e3a0e841c48aa9a74a0f12454c41f053a010493847b5822e00fc0e187b488530c1411c809300d6513c8aa8117007e01e43bc93fb10ca1d6c2149410909f07240514427a37a213c08d842711330a749384427860a08e4049806b008252443bc93cb10ca1d6c0ad842725f50bb616682ed1e3a49c243ac0811d1e21d2445c60d0c5121d63c69042909f07e48de43d983e648e21ebc08123f21e3480f83d9218a4a4c1eb80e7091b00f424648278d9e1d0a3f6c6030c491f7e073803d00f10f5e0e081c50392489c89e810b07ae3db23eec5eb045d0f6604081010f1a407c03391f901223c249448f070fba489c0f980ef0fbe4a4c18787ed0082010c01f9263253a44f47b782ed03ce1d0c24a83d9254e0d4422e86cb29264aac3bc8307095221923f6c1f3047e107a3efc0ef020207040e18f6f227a498c02b80bb059a3c74183929325560cfc40447dd81024fa494947d5861e1e823e6c237056a3b9c13147a98d721adc3d2c6130d0d1e7e35280e28f1b0a8c040478b90ce1f5a3bec11f02c91ce610880a30cd750743e045af87fa106a29bcdd1002e10c225bc4c32611102618086390d821a821c1c31d26e10a26306868683671e7c3c441298c26192a067d4350421020604081b3019e4a3c90092b521aa02449eb923503e603a414490390b5e00f4094914d1d621ce48d941298b5e04a2144d0d5251e) (q (ReplayFast.packedGroup 6 0x3fe41df91c29ff301c41c88541132627ec069839d0462234c105817324b90eae283853e87234c2c0b3839122064cc489580df0b9214c403883ab1ff205d40b591e523093fe6985839101be440c2e485312662059c895933307560e647fc912323cb11344d74ff982ce01c497192e48757059c999912b00e601bc015801b07563ecc7db8fc10c763fe4972843f1f7e106c423899b0416288a7fcc06f079a3ef21d5cff907560ebc8f24ff982ce44ac06e806f25ba0ef47fc53539fbe05a47e25333804e006c1bc814aa663037c2e387370e0a1cc43a1512b81a608c41d7822aa2070e44985816700de38f4382802700361cc4881912b2662051c9d9814aa2570e640b3802700364ccc991912aa66701c48eb918d089a4b92895c16b02de44aa998c07100de3f8c9989004a207059c069910287234c2c0b380df01a615942e483912666440e1cc82308723037c2e48167004e006c881814b07224d4a881c07100de440c7f1933182d23f22881c071266205d4881535381be17240b380dd00e2009c00d83bf26a24cc40ba932322054d460379048a66701c40379005231a4cc60b380d3004e006c0b5816f073208c48959323872a052a958d31f254a18dc958531f8c7618e4998530b873a2332984d3ab260b0f1497dc821117142a61da90a8a5e70954973c32105494b964dd88cb04162632971c16f02ea113487d50ff82de05d487f52dfa3ca233296ec9d90416263a423c0730e37182c32545278e36211c29352d38efe20bc223842f001201ea33fc67d0cfe1912968c3011ded4b3e18088a68ebb1d746e852cd83f24e9a962c12d024607aa961c235256b0c246e844d389a64d5c421404f809e03f404546898c261a22953c6ad0c26191294ec0d701aa1aea947c117039206d22c6c58d278520ee23c86a110b620ea944c06903fa1e52941c4010e054a0606980d107f2017c01c527f88fe17025cfc1f90236070c0b48b9ea4cf0ed40f681f102424f0a929c0af0935205640a87f8844f089c27685fca44f309c5a98135157d479e3a984eb0bfd479647781351289478e0388161005a038a8bcc75726f945de2838542a0cf183414490670d014436243849ca217182c314501f8d1a181c3394417876a02e417b440f881e105c01c47a5813a026c3d2486da03e21b213dc097013609ec17c5107813a025c24d50f5813a026c37886869463027404c859494370c144324a09946228242d48a1a946316942d88a3097ef027404d8289012e00c400e8bf6a1430d2c36c509f8d161d1a848c6a30da5248613b862a8b0f161c929892097ef127424d84e50835259e43487fe929f09cc17a490586aa04d41b548fd812e02640f745878b0e259a47cc3af012e026493348d98e4a14fa464c0db013a026491385c90b29161e1cc89f524e2161c1cb838f075e47cc1f183d30442232446c809701364acc16a90c891b30e5c1c783af23e60f8c1e982211192026c93282cd003a00bc13f8707075e38dc8f948c9859a027404b801d013600bc1569277217209fc144894f11be289ca3193b726a1161e1c783970b0e0f8c1e988c9005a00740a2809724c64204168914891930f4c016801d028a026c93191428b0f00b41cb801d071e05141cc89f523f2027404d8099119223ac461871306b223645fb82ad120a0a2447f825d28c61fe44008803114a0e241c3935102ae0a0447e88f7010206a42c388f897ef230c475802d003a0514068809b24c6447487a892f02de05c40ab88011f72451c47b88a517ee4d4447e48d9813a026c04c88d9051224141569179221605a48f248d991d60b3400e802f013209fc47f825d220e478c0b49176919300b41cb801d071e051416691f9013a025c04d802f0132428c156927f221a479c848909f02d2237c464828904fe236412e90a0a4ff0e5c1c7802d003a051406c8097078242c28f3c2d105a607348f3829d23c5443604b809920ea0b44169910d053a441a93bc2d3059e4342935c89d0ff6518a85cd0b905a249aa93ac09d012e13ac24d50af855a428e04d90a3215e07140e4911ca15f428c04b809b20fa070c857527181b20274936c3c10361499e11081eca4c723cc46881351291496638f8892a4a70eb404b809b24a5495e4358810a147025c04d8099214647940e6910a9d4f12ac7535253867e0bda852d0b1214947e68fc9252a4871c4c9215253805a059491389d6a3c345640e490dca163478489081c9216147a69ca88b2a14b42948f45235a46a0e22921c38924731cac91ac775114948c627c849aa3f347e42ce88f2a44f027404c921d8a0e165a8fcc02d23f250fa90bc71306b20dac90aceef0711483638493b2a40f025c04c821b03d9480627285fea3fb1c4c1ac93a6a3f3025c04c818b030e07a28f9c097013207b28f6c7b31165429688781cd214947860e181c52101476e0e490b692db169c4b6424f849e0944381475b80d608d43ad51d9895e0fcc31f8436a3a318fc21a51c982362c028dec095095a21928d9c0eb01ea3e528d7c23504c146b638a874685bf0c2c16f91a184860b0a8ccd24f25fe4b84a2f83e307a64b521d0c3a11121461e3a986d2a2fb198432e8d4c9a8b195c32d86531a8945d60388540a2e71814312517180c216ba8b6cf092679438639190e0a2ab388c21748a9915245540b5817923c219c48d75155a2aa) (ReplayFast.packedGroup 6 0x477e06e806f00520b3416191df1f2e0b3c7cd51df85a20b5480351cb8056006c383841aa0db01bc837844920bd38f6985864d00de41b42f185ef1c7a4912836d1cb2616193483691de88eb037c037802b1f1611d471351cfa6661d0a836c06f088a38bc8e7906ca3bf472c985864d00de388482f91cf83361794a0251cba61619340c091cb0882114403891cf0bc617c48eb9251033605bc46651cf80e2009c00d932b23a6066c2f3814b028e49341bd81c101de05bc0fa91df24f1472e326930b0302472c2f281ab2489472e0d591cb239e49160cd9404a39f17cc2f791cea397472c0388027003603bc22691d7033607d40a5814706f6070493e91df819e52428e5c1ab087201c401580270036059c8e5841b0296051c38393b30be617bc2f291cf02de475c22391dea39f496c2239250a39701c48e584472636471c2f393a8a397473c99091cb0bce05bc92251cf8bc617c48e7816f24914ca621f9052a61706044ec5169913a3f263fd939e943f117422f93288c9b19340378fc1143e11748b248bfa222448c0f488bf2109287e0c0864d00de3f048b480df08be459c2f183911456196c3308a23143e4e3c2e4464d889a1932246c1c5091922fe0e288c08c9b22fc32690e10721193645f806f00e63edc7e481810c9a4c2c515863b0cc2288c9c78a1ea61701c4037930b0ac60692326c44900de3f1c326806f27ce3f1a45fc06f1f9210e445f93c90722440c2bc8fc6a79301bc0388faf26163ecc9e4864d1f8d08ee11e823b107d4f260b8851d11a54c2e2f385eb1f8e110c7e248bf80de3f240388faf030222fc7d981a11f8e110c28e8fc50bd627ea45fc06f1f9201c40ff81a5279219362f1930b1f89060621c806f0b9a19341c888bf03023f1c2b8806f1f8e01cc7db8fc91f8210e4015801b0a6210fc31d8fbf0836211c4f2400d905e3cd49bd93d1001a056a9f3c4390af54f565198a4c830322fc2e683910c9a10e4037818126d641724cdc20b133522fe2e693d483030e442ee818090c71a2c03986370c92236c1058f8513350606326818110c610e41c8857b117d415e21f9050947b10fc82b48bf80de009c76b901490c71934267807300de066c835906f204610fc31d9053091e41949f389e4830319342678439072201bc45f85dd0bc2218c44f87b1030228f4a04863b11c6236c330872b11ae1c2c42354098336065480153f5832a4fca45fc2550c9a10e406f80d300e601bc9fa84f9117e1b3415250718c1618aa51ec07300de4dac81148bf88724fd406f80d309f250243678439147a0e449b588be9467196c3308a32917f01bc45f87430892391a45fc0730c9201c403783dd06f20d0ca0685530cb641c47f09023117e266c259830903ea08d410688a6a81b09540388a4d126a10943158a0528171bf4378853ea81301cc12a940780de0a92a02c0270036052c9068146a7eb133c1c8806f280a177483553f19dda1de244ac0951129193632693f527e1501621c9404a7eb10e41c8845f089a4dac06f932d0b921c941d553f18c9a133c21c8a3d01be034c226845f27ea50147b99329249e4fc427c540587224daa9fac43907224dac077845708be0e4403891d526324ca40b7849521ce00f403c877b283a028c0e093f511c6196c46d53f5804e006c1c9814ca7e74d8c8958f1ca7e306549f6d12b1e3a08c2326c44d0c994fa63fd836ea7cf0fcc25580df0c6217242e385130afa3dfc21b464d899e10e41c880df01a6459427c845f08ae459c8af848f092a458c842803d01ce12bc8b584390af60e5c4049152895f025403890fb00e644ec032868b061218e425786491f0a4d8c4cd9123040e07d4a0546498c9a1bc4324536381a64d8a9efc1a122554f561c885dca79310e49dbc3910ae14d26008843683cf079c05d51eb839a4d22853d0a723d6072485950a7839a070c85353ad8b1e124c0f453a982de49029d3c071230a4e560b59122a71f1c94423538b8e1a1d129c1c4870d01133e22e8391099e17762a989f0899f1114037905f270613242678439072241742ee8167033606847e08ffd2716144c2b8538b80de01c47ed81f5022a01cc80e80dd16020c0482093f9206d4e0e0378095012241647f5858f26c11776222806f01a617747fe823126ff0f4c82053718172127a9b6c235259d4dae0cd857aa6cb10e42b85363834208c2762c0951d893dfe7bf8476a39307e48e45361804e4f0a9adc0dd26af0f341df4a3d81be01bc39b85c71c7924d649a895704ba28f29a8d3511f2a07247f35351839a070c7c95349814606ce0d98138a6631dbc497530b80de11147e04ea3802e001c75152e580e201bc2228fdaa5c701bc2228ffca5bb1de49f7842ea4bb18ec4f2522b80de11ba3c8c3550f21399e1f78e66a3cb4d241b4439b80de41c431f905c87230e6c7fc83910757037c03885c90756171a8c6c07300e201bc81191a502de48aa881d103231a27ec2aa89b4a31b152c2a789baa2072354465854711a53fe606f87230b910e6e1cc8391073603741df931087370e441cd910307320e747fc807101a608c48c6817b1199440e1cd83911ff205cc9854ff980e201bc8378fe30a3a417a1cdc0710722150406e806f1ff241bc1cd83bf26a10e6e038806f1fc60e6c469817126a20f4c8024ff987323fe244cc64b113219327fcc07101ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1be68b1843901be034c27c807300e201bc25886f9087e3efc80d8fd903364fd40fe85250c763fec8e790350d9a192451e88631445473e31d830101ea3bdc21b8011002e4b3a8bbc3e5035645ae0378877209a113c82d514b83560f9421e806f22c6452c826916b1f8119362f7874283cf19340f3516b80de113c82d85ef033638848e7514b87ca06ac037914b087e3efa8a5d14b07ca10f40c085a30872009c00d819b02960dec31d83950aee12bc31693d522cb01cc82bc7250c9521de22290568df3168c06f807100de00ac01386f90dde1cdc3ec8f8b278a150c292887713f1458e037802700361c2470e819b0295457e21f8fd8a29706ac1f2807300de407421f901a8357115c0d540cf82de033c03c41ab889a0f940d58fc588ba4c5a0d5c3e5089a10f48af819b00e2471c7af81ab0872037c0698fc509f2452c0b793f32481452e0cd80dd1f86238c1cc83b925e13f161f2844d087a457c0cd8071238e009c00d85f1248205bc7e1932311c53f0e32d866111b6442c46b448d8b7221743d743e5887a06042d184390056009c00d83e50336106c0a5837b091a18aa7d8c07100de07dc0fe8fcc891b066c37b84af280a1cc42bb43e5a2960604246844d1f610bb61f282ec9f6301bc258807300e201947e28faf1f6e123c7e183f30c7622344158f7708ee15f42c593611f61452e222848d80de12348a5916508ba3f028a5c06f1c4210f40c085a3087200ac013801b0336106ca02814b0e620dec2bb84af0c5522fe156933a895f01c437e86f10a8512b634891ac891b01bc710843d030212b42f792450be2448c0378fc100e243ec0b780ef03fa17342d1848f092a421401e848d2222060c0e08738891b05bc24644ad887201bc710843d0302168c038848f249243ec8b181fd095a01bc71092491f821254842808f091e458c03890fb239600ac00d841b24f61d0c257872f073a15cc895917722464d840b788be895f01bc7e080e7007a023c03890fb00e644ec06f80d309f201942bd857102ce144c9c78f7522961b348b58639095e288a93dc07121f601cc89d806f1f82037c06984f900ca1cc4367857b0ae2452c0b385131ee949260cd936b0e6250128b3c5950b1627e245dc7110e551236077848c887b0f3445d844d087941b622f91d493f7117c970443d9176060421e89fb0b46117c0d591671ee64bfc8368743217f03743ab83be9eeb03c4180886516021de4002807893f7113422f843901be034c27c86bd00e601c403280270036459c97091d5254638f407881fd0602123c24a932521ce025425691bd007a4f343c2877901460b5403c81c124f6059c9bb48bb9eea10f40c085a322ea10e445d90bf22060654224807100de27ea85fc07300e201bc032903d20ba3f8481184b103fa10fc31d9053091e12548328fa9111a03ac96848bb830201bc45d905d00e23f8429280732046391c71985a31eea41b48ba863b13fe19243a186c90e9e492245dc1810b463dd48369175089210e445d91cb00e201bc7108fdb0e86146c3a78753217d496e06f80dd00563e2c73a81b0a0db1cfc83685fa9eeb01bc7ba48958eae1d0c1ef85fa887b01bc21e88951eeb3f042248fc6912b10f4226845f22cd10f60c0843d079a3dd439f85a30872037c069829d20da17ec27c86cd089a01cc0388e3d091e117c93d924f23aa4a8c9979325096a0c2444a4f758e7e168c8ba843901be034c038806f20da17ec27c86cd1eea41744fdcfdb1ffa146c2eb89fa9eeb01cc32485a322ea01c403784491fc2408c1cd852513fd10f621e83cc8beb01bc2268458887b060421e83e50e7a11d421c80df01ba034c41384f9053a0d443a785f5059a3dd422692498302168c8ba807100de11247f08525217d3dd62d1917500e201bc7ba905d1fb6146c85fca030cc628127bac0711c7a125422f927b249e475487380ef02de0104a489461014938f622b845f263110f621c8e3d239610f42268f7308aa3d7a71ec4750e850f361e68809889a287a1e6c06f08b106060c0844d07991936013801b07620ed40a243dd8472229a1e6ce3d0302287c326930b1c7a06047ba90bf035601cc03885eb24924754951924f1ee603bc0b7874307ba4b8497f83cd10121b4c324932f0c721b0452443dd87ba0a7493d804100e64a8c06e80d300f21de43bd93fb0f92496c1a886cd265e49f631c92c2a4b708d416682e104c64b2432a9251860a5042924c45f0301477e4c7832713d53dd685f81ab1eea17ec8368742a17f113450f85e908be4cb20c0ce3d00de060422c506d832a009c00d837903c6051280bc1b91fd540463e487ee830338f4037818120224ca482e41e781a6006c0f35011830222ee037844908a6413221ec06f1c8e38ec21e8e388edb391c2248e3a83034c2c3268e3d20da060421c848f092a472c3b6806f01ba0ee445d8449208d22ee03790408edb17ac3b69011202e22ea3b6c0df00e21be437787370ed9405e1bd802700364d741d7839702894046037901126ba0f7481b8449207940460378475179522ee1e1832111760eb417d48bba3be01bc8d980dd00e2019401482c3117642fc80b9251201e3f3c80a8ff1202207d492484ab27b549460239403014949260b881f50429405e039806f06020bfc80b50bf80de46cc039807100ca3e8c7ca8fa51f2242fc0fa84ab279d) (q (ReplayFast.packedGroup 6 0x45d48378525139d13261f3845587be1d0a1e6c439019e01bc0c0816702d2400c1e6806f1c8e38cc069848f20ca11542f5935f22ea41bc44a85250452076c8b38fee88ab037c06993ed09f10a0e022808f022a07d43ce80e90f121e143b1828310c9107e22680ce856f1494469413783fa14940ad40cf819e04dc0c0841f099227ec26482b7019e060409b84550a4e287c2f6848f08be05ac078807300ca4a8c97f93250602398c1e987790ef6507489285dd265917b622f90e68bbb07f48de452780e241b2264c439056e472c09b80cf00de388426680dd1cea117497e42b7819e04dc0378e2108720adc71e84cd0991133e19383ca899b037c06981a10be24fcc27c441f856e107a264c4571f89107e19081ff083e117c8cc441f883e0f8c0378e2101ba034c038802903424d8c11485f10be61d0c1da82c3053a11748e9927921ca4b1c0b582d31189107e1f1806f1c420adc20f8455943e125471e441f81a606849b1884f04510e060f28742856f10e48e583f6819f04dc0c080cf083e00fc85980e707023b0c85980e702664e9c15b438183820e04853441f88ba115c92684952481033e22a80ce87cb173426441ab82ea00fc0fa841e819f13340d58137030201c48e981f5022a05d4077803f08720f3403c80cf0ef217349e588870a260f942b944cd8356060401381c1038611540dc921088ab117409b4381804e06e2172c4c911f50b8e01381df037106ae0d581f5026e0604038817501de00fc22b91c700f212543bd9099283a1e720d5c137030205d4077803f0872037c06982e309f206ac172838108aa133215bc03f056d13360ba80ef007e01bc71080650e86209c364845700f21de43bd941d0f3a434c87490df0602123c77690e288ab01c47508e69022a47aa1c0c0df01a610e427c849509220e041fbc4571ebd0e060ba80ef007e01bc71080650e861b2422a830908ae4c549f8807885cb04dc0c0807305ca430c24a845725350b960388073233e04540ba803f036707340d9879c835704dc22b81ab026e06040ba80ef007e01cc17290c3227a1e72172c1ab026e06040ba80ef007e01e43bd941d0f3a0b9486f848f07010b9606e807300de00a416182e505c20a921c0c17501de00fc038806500f21de43bd93cb27f650743ce909921c6432c08a888708be0c143af9411070246f427f83f70a4d06ae09b818102ea03bc01f8071092a12440d580790ef6248c22b91c70997045409c445588ae4c7221ec073280d0b8e09b818102ea03bc01f82e3056e1f0a171c5cd026e06040ba80ef004e08440e082e30372429a171c1c3038205d40378e21026601c40138495092206ac17181bd035210f47af91c726ba193498d81a52632146c469443d892201bc7108455087a1bac7b985e30b2110f6099807100de193421e42e380de388475a920b0c9a115490941ab81a6070400d80bb038605d4077803f00e601c4032802705d20bc40dc920f23e247ec90591f722f60fc4a4881150ebe1dea09bc06f030206ac2ee905d0bda3ff409b82e310c6416a171c5cd00de01c47ed81f5022a05a40ad93fd0f861ebc42e8e3b1c42009c07b82110d9e07040e18feb037a15f43a185e520be129c2dc413780de01c47ed8181035617b47fe81f5022a05a40ad93fd0f861eb43fa937b0f4e10e409b905b01ee132410881c1039a0b8c7d144c98bb2133a171c0f700de01c47ed81f5022a05a40ad87ad0fea4dec039901d01a6019400d80bb099240b451182e3099a132c81b88bd06021e4a264c0f700de01c47ed81f5022a05a40ad93fd0f8601cc80e802701260c1458084c91336084209bc06f1ffa037c06984f90d7a04dc515804500963e8c24a904c9457507403780711fb60454039901d00ca1e747d18495209a12445119059205a0fc43af4a2381a6006c05d82cd00e601bc80e82e3206e0c0407a832c8f3b07343ce41379246507403780711fb63ff40b4811500e6407409980dd00ca006c01481c12152286c7d184950922413482c804b07e204dc3af809500320d948168235058a403c445827e8ebf024c11c875e943701143cec0e9014517b603785dd20ba17b49b1806f26fd17b603785dd20ba06842f880711fb6179c82f81fd1435177603780711fb605b42a28133004e17743ce8fa30bda3fac0de81d9087917b62ee85ed11de27540d789628bdb01bc0388fdb02da04540fc815b0f4e248c9fb879d1f46151409981c1027206d4025904d092641642c5905f087a01bc71d8e2101be07943a185ed0b8d1e7603780711fb604549b08feb03f22bdc3ce45dd8a8a01c44e785410b4616ec1c885dd13b11e76022879c943701bc82d85e720be129c2f98073203a38ec71080dd01a60194014874307be08a40e081e5076a3e8c161808f008a03b4051902d14361e1237cc74f0e8506ae37c806f035642fc82046cf80de1b3a4cdc1c3202d1ce60e6873890c717bc37cc06f1c7638843a186cfa6b6410221ec1a511990f961ce8570835706ac1ce806f00e23f6c1f2905d0a264d921f2c51b0a8e15341c88a2a835710e4289806f220615cc82e41818872037c069806f030210f41f281ab229645dc27c91630df23f040378e2127ea3ff40cd8073203a1b3c4cd86c920c218e4431499b80de3884922486380e619243698a2311b61d544cd46cf80de066c71086cf2809) (ReplayFast.packedGroup 6 0xfbc21946b389820c5c33e86b48d633a8c3ae45f5840e44822f7d1e1241107260e491db23dd17b655d859d14cd1636087810b0bf115e632f86590cc637f22a5c5231aa21a346ab45238d221a3c6a544599012116228fc6510cbe19746a744cd9a8e35146a0441f807a107a23cc12f0b19109e028842688eb185c01c44558eaa1b5a210c2491d75107e07380a100f10f9625f858f0b8d0f56093943e85cb1864242868085c70ed47b642b784820a3a159c6b101c21aca0dec05b017506ce048811b03f24faa0c0c54b0aa23612067c9d90a92273a051c63f2569019606780a300ca1134038806f08923f82032c07100de028c3ec80cf087201942268e1f1f9a13340de4065819e11340c080a300e201bc0d98f91039a07fc03282b3019e04cc21c80df01a607c41728fdf09f201bc03880731fa2387c3ec87430d92192431d8900836701bc0518071019e06f40378071092a457a032c0cf087e0acc9ef807100de028c067818101ba01cc0328029089a3f447e681b31fb20adc7ef8495091e3e447ee804509560fcc3ce8785104611dc23c857d0cda4d847e58837060a0b2c7e942b781464b92159c0cf089a0adc2f185f100e201bc05187d9019e060470f8fcd1fc63ec432682e30d9e0acc7c842e3896201c4037849505c63f642488fcb07de3f7408b81c30b1611dc41c81b4856701c403780a30fb20adc70f80cf0c9a17c42f18fe31f623f340c08027008a03a421f8fd907aa0b341da8e9d03721e147e582b3091e4a3c2c58fdc87ab01bc051807100e63f44067863b0962387c3ec80dd01a60f547e7823526da229c7ea830905da0d443668fe487ab01bc051807100e63f44067863b09620a747ea91cf259e148c28f835b047a10a215bc071014601bc20f81bda5ca3f7a0d9c0dd00e201bc0148093011e3f4c7c882e90585028e067844d0366028c0de8181019e01bc15b816907aa0f942f88454883b1bac372854287cb06cc8b543d587ca10e41ea857887cb108421c806f0e0a21dc266845487ab10e42bd8421087201bc382839110ee168c26384af22ca107215bc1b3014606f4067843907aa0adc2bd839107ca168c25743e5a2ca236c314865511ad0ade15b857887ab06cc05181bd019e01bc1ea88e30ac221dc46985e30a4a10fc82a43d581463f0c0d9c1b30872028c0de80cf03020f941ea816b08e913262c98f6a88eb10848e5802b0036106c20e860b108e45943978576884301bc92d8ad8883b01cc03789e50c7640842668ff2856f0adc1c843e5830205a41eac0a311990a0e3bb87448367111406740ed8f9e3742051c0cf030206f420f83d501da11140d0816700e601bc03283e501464084141900081470f9421c91cb0342059c03980a308ea1b34324925d00e6011408a806f0365028e022811500e601bc05181b383663fca051c045013e10e4037806505063fdc7ff91b3060212ac1f9841d03fa07e48028fe70bc60e442b88513014620ac26440a3804e507405181c1037110760328045013e023c08a806f004e1084a0e80a3038206e49a84283808a023c08a81f501d20a0c3ce43e58342059c08a80df00e601bc03283e5092a3e947ca8f99012a12ac1f981f5083a3e7407a83010bba108428985251eee3eac23b85e30afa170a20ec3f3095610e40378073092a3e648e580dd005211d435e86cd0c763eb4184883b0cda19c41658f9a87cb10e40d0806f20020f9420e903a899318ec21b441d909e01bc8e580dd05da0ee482243e5887207d4037906309560254039902102ce045403280f5060217742f785130a4a41149db85cd042a0f0c92540ed837a0f54247841f0342059c0c08115019e01cc0378065092617b426480ed204240040fa81cd01d2286c141c789283a4ff4210815b019a107414140ed8302011420f81bd0342059c07692e303ea0f9439c44c9883e033c03784c88bdb01bc04784c9888a3e9a1eac41f037a06840b38181022a033c039806f00ca17b42fa87af07aa13240fa8491087e406c81a8fa1060203d40e68a1b283a10821eac0cf083e01bc1ea843f207d0f5606e935707a917760fa80f516010f56067884f083e037403785dd0e860f541dc484f81ba49b23d7c7af012a01bc248843f209d1ebe047806f087e3e82367c091011e024c06e806f004e00a43678f931f360b0c1da81b88d9f024404a806f05c612447f644218f4e1084a3945f5883e45aa2f7c7c30f7e4ff443284218842056a2f6c41f037a033c0c0916b00de177423a86cd00e619241ce8343053a0e4c317806f087e28cc49a900c88eb10e40d080df01a613e42f7856f08e9177621f8e388a4f0374069839706a111d623a80dd01a601bc01382ed0e860d441da82ef03724d444868663120d13260378455887e3fea1e6c5110e0506f620f81bc839307340e190aa837b06f422480ce837b0f340378181026601c40de81a52006033c82381c9087e414c24a8fa9039a23049ad81f0839301bc0c0813300e20694801906b07ca235485f85fe837b033c2fa83cd00de391c71980cf030210e406f80d3037a13e40e4875508a9072603780dd0772411a0dec11500de009c2e685eb22ea41bc0fe84b10a4a04dc46987af0436217447a85b90afa06f47f781c90b163ea42489064879b01bc7238e33019e0604069816702d2400c1e69053087641ac26482310bd6))) (q (ReplayFast.packedGroup 6 0x502627390a09dff519477f88b2a2e715245dc486d90da45caa03c26904ea00e2a02c6150c95500e1aa87190f654fd6044846ca7e709d41bf53f1869a13d436a53ed85420dfa951d2a301c54fa6347913ca7cf1e4c42885b8a3cb0d548f25305864e4c129f0c0b503e14f7e8698bc4907b069c0f5405d80ba20f29edd3b727c21d2a9eac7230aca4ec2312c4050c4936a62d385a91b514f269d593a321952b2e2d385a9159533be2d38ceea5df1a3c19392ee916b22d49dbc6050ce9300e2cd8c02a767061c0c581ea87ff13041ff8f6a89d3136c27453a98db24e9e14f846aa71f07ac0f6937f80ae052a9bbc0d70b914d0e9a1872aa6d7155469953658256058213ec14304fa0dfa9b1c05b03dd4d863478fb0a6b7166c6bd53578de6165a9a8c32506461e4a997d34127154cb6145864a8ed31da400c532b80aa0a92994c2790c5d4c962a98d7ea647104c31453218b36349a98ecd870aa634d298dc28126330d543898386a6174c2c6705315985e30942a98c10a617154c6664db18c7e4b3a69ecd3d1bee37c46d88deb084a1a5c99752e5897e1722918c097013a034406d92309d7730942cd8c22919701944654547a5ca3aec2a353018b3635da972cd611b0a153469449d58b3627522a3cd6b0a8e34ca971c6070d1a19d2970c6630cb23172969c64b0c8a0a3435b4c339866311c2d28c3a986716a42d38c32a5a3171c25751f381a208c48f952c983d607bc07f8230a01b403424e52c7864e0f1249cc1391272084295ac70d27714a8e10e83ea99df16a4677529ba60a1d1a947c68f0ce61b6c3a34e019c023602941d3d908d538062cf8b569aa736042cd8d749a87354c32e86631a85354e70086611aa549ee19391e0a4f3015c05d5277a87e150a936c8a52679496e34586d29eef04d41018f76a4970a6432452498b62169c6d84b6da49237242ce8b6ca493166c2cf8b66966f0d549dc4b35966a166c59b52458c2209ac31552418516185c129521389821b52908c0f526d9482e90585cf8bb6173c907c3c725f64eaa905d33d22da226c2e991fba6824eaa8f8c59d184542ae34b90ab27c246b2850c755214147be5dd859b177947ae8f5859b0b3a2d428f5cd6f0b3e2d3a8f0c25d0f21476e36a8649053211ba7eccfd90a713f7e7ef8cdea3a335e42cd8d84a39f35c42cd8d7c8e8b42ac9f08744a397018420d47458d2e1c543a251c78a8a11ba8d9c6e50dd21912827d14b209d46be42a8830a3330a7436c517d869a1b628bdcc570caa31728bbc59f1b093c9e317862b08323c9a8b5c1351579259e4b3836ea2d3167c61251678a0e3eaa8afc59f1b0d452ea3886d8a27b4c147d8512da8f61b622b4c5690e464e62892c7232761445e12e9035a06a4cf2881c35528aa1caa22ac34b08a943a627585fca1cf13ac2fb50e589d61b4219bc34d066d438e27386d0a1bf15ac9d850d586421b52869c25d21970d541b443ff87fe4a0a85fc74d0da142e612a9070a16709741b750ab8c0e1a5c33950a7852e1b4a84cc68b1f0941be3e58260a0db0c84179440188021872835d117225a07148475063834e426a82fc4b909821b5a82ec7250c894156234805508dd413e26086baa06f3c1445c49bb80ca26ea81ac35528a9406e25c84f8a02f1c84327500f840e080c56e4e4b875a392a75cceb90e5540367b584b9093d28ce5198b38a00b080c8b64fff8cba197c6aa4ffb901e3bfe3868efe9fdf0eb47454fed80ca271a7f5c06513193f9e0198035059603847b54fe5806a008c0a54fe380664f0a7efc59b19c13f761aa836c89d313a407146f98e0a1be27ecc6fd0c893f2e28480389f8b51b43954fc38ea617da7dfc34305f53ec638c87469f5b04cc0d381ee9f571c9429c4fa5a742102a7d1c40107f218a27d0c251048618aa7ccc50b00713e569d187469f27104c8854f91821a13e27bbc76f273d3bb63058eda9d873b0c6cd4edb8e421912761c6911b25353634786971a993af634786971b29357e2d385a91abd3aee2a485531a493ae69f4889c9d6f142c3814eb58a8614e40ae857a9d5f37847098d5d1b8210942d2932c9bb737c42d38dda9d5b169c9804ea38ea617f2750c6e50e853a761a282fa9d171c143a843a987524e84a314e638d1a3662725c33f05f5148e2918d529c7b13942b585f69c6713a420a849e9a9f45a499e46778cee1a3c45ac86b116a1d1a6a3c20722d93516273841308d5350632d8de295ef203499d494180ca250256cc2730c5d28f6139862a946708145524a2b80ca26ba511c0890349287e12483130595286e1038d2093f70e742b9499b8a922ae2483c34105f52406a2888fba8021d1a46dc3170d6d134e07984d2915b1c6445643e981d20fa246ac1f71d15231607992d2918349dc85c48bd81f243521c6c0f3071921d62598874912b011ca12475f80d61d7a447c041235d223625991d09113194c8be488181ee223a43bc06d1119218e01e888890bb039c44047d98122025475c8eb701263abca378ead29763af437b86ef0fb100ae39a80dd00561cdc06f8f6b24d909ee1d8827a909f0c4c7254847906e25d241dc2a30da920e631f86b0906f024404983a89013130c18b80e28fb318fc32789e68f5f13949cb479d8ace15023c2cedb000600448aa4777803e00d420d475d8dfe192a39cc60d0c551b3e07886b08d6b) (q (ReplayFast.packedGroup 6 0xffc19086d5294a150a1ffc3ff26b633ac8f786c907890ffe389872b113a22944068821078a53221e5c127027610444dd8797248a1c1c2498fa326f230541ff83210676150c0f8857103fe0a3c4a483cb102e4d04a818eaf0e3236ac69e49498ae233b467782a308b102164dd87970c56021404c8097013a126ca7092d10e7e0954a7d91990266252498a931d296a275c1b7942f0ff24d04985c583277925264a48eb90e1a4d6a8ccc097013209540f481ff23320954308870d275e226c9a0829d213e1b4a968c099013a538404b802d294206540f65199a62a35bca5a83570edd357e6af93108d570cec35586d48d93206440b880d2682325c9d583a7055a376a042d4c5248a104401c862b13761e5c38386c90e7e466428781b70b2e124c247847f229602128ccc73f233217142a3857104aa0a741dd86d90da6137c277868b01c61aac98892d12686357a968c5470ae218447575199982a1cfc12a92d1261612548cc530b82760574957850b03d2068429f52d18a161cec39f81a703be04b424d870309be13bc38580e306764b44369930b0d164d0ca5d4c15891e3dac2608f248d9353149228411007204ec364850f036e503c2cb46c9a98a491420880390c5626ec16487970e0e527c2b8854729fe04ec1dd81b10e861b240f781eb092a062c95783bb0b8a095414e829305421b54988868b08b2192c60a931f1d5d305660a8d5ea55f1bcc37a81308d9304ec093829d05260a8495786c8a93f531492284110c5626ec3cb87072a0200e4164949ea9935144a6455038e263f12a4fc3bb03621d0c09d8255053a0a4c15086c9092a1b54345949f02ba142c09d81d9034204c437a853ea93f057409d81eb034a069c2a2930b2686527ca178c2e8d93126c0f884df0d920c7ca465501937653fe14e8fa2a617184498554c588324ca24ddc7970c1a18a43158255298a124c247848129fa26ec042c09d01c652341a68084a9fb0cec35386d48f2f1c1c1d7875506963e149c887430db218a424a848f28821e5c0d854fb92b224dc4c38c8114ad3f560ba81691fa94c2ea58930a8c87190c38154f9875e08840f854f78b4617ea968d315263a4f24a5e85a302a24b422e0c5c101c526ee4a08feb1fda01944e589bb27920d5481a85d70edd021604281108c2340d4618426d8c2209b431552498d461aac1654ed383e207b40908ed29b93017c0a54d5fa492357c6e454f5a53a1b5aa74c3b303e207b409e94e89f2b3e54a3154f3855a0e9a16bc2ad05ad53c62dd909a902b205433a54ef859e0f12a76c6a30d0553ae167840a9d6f1c9475b54e9813200e2a73c84f0c91539609f80629fc73f8c16154e3a53a1b52932c8c12566432416a9264a9af0274a6b4eb58dfa1bc4308854323f23ad295bc73f0da53e8e7d18f6b2427137c9095269a4d24adc86c82d324dd49a693482cf05aa433a934d0bd05a249a2a70d21d17c61652677ccef19a5318e1d9813d036e07ba33ccbfd18be318c5cb8607055a19e2a42c1b72909537e18582c6a9bb0c2c1888682a9b70c2c16154d980c218a2a20c1ed288207c2a6bc3f9007152d6a5a8c8ca9ab53448948fc702de4402a69c11502b55346a678fe102ea462aa67c16902d6400a630cc61172953367c581b09b571d24a3292491b551dbe3b783688b13203444885890749532e1d59174a5cb4b942cb54c998ea196c63554b1a9622fb2a5dd4bb178d531e38c8f5ca39314948e452d18a8a15042a34eb58de21bf475a92d0a98b183479c8687048652baa61c483092d4b4612392d1007152fe08d85dca97b432c7778f5c9d5f171475752358e1a48d49d754bb992e36746178c81855a522a60ac283275e30549358c80a63f40d460f52af83b20692677ccef19ae4c7c95754b58aa631fa9add35b1b0d31865fd82ad18c152c670b82ad199552be34386a7058552b631586ff0c1e18441bf94ab827a00e2a52d4a5098606dc2e354a986be0d8401c54a7955a155c69453438e1a4d0a60acc331829529626187d085071c341414f7580d63dd26afc5a91b552b5e6af8ad6a6d72b1c9b58d84a94706dc2cb4a2f8e9250041d34a19945e28642d28a06a9434f0c0f7531da63a3692757ceaf1bed527e658859b194d527664c946318614c2e66583a918d1320e05c849a91f723ec1d34c81990616c46404d6fa61633aa56bcd610b6235ba565cacb15ae16c4566478580da1e12a4dc3a328021d2aa4cc8071165048e09181250e05523e06b8230a91b085c071548b9f4a518aa44c60d1479521e05681eca90b143c2c954838aa22b12a13d427093552065438559182151fe5d8855914e951f62ac8ab8a89f00b4a27547b9772154453a5475999a153466e54718e4a191aa37cd6b158e153c699546da87e14fa54fcccf02ae2a7aa35c6530cba316aa34c6050ce5519e32a8e0ea8b713c4237545785420692a2ac56d1ec948062af9200a89f00740a588fca89b22cc7d8544b97d2097463254498e3250d2371c25d0e32434c9e48355100215fc371544789ca50de044856d08e150d63479429864e4a6aa13c4bf1db1509697d8746a06f40dc7d854218e42507e3a7856b273150663a7856b2401505e06b85ca89db139441644dd89da137407154158aae2afaa08c5491ac5503e24981eea81b1c9438184758c2a11d2996c617265922de9d588b70a51) (ReplayFast.packedGroup 6 0x22da49cc11503ea24e2aa0d4cd07f206c2a9fc4c32a6153b630994ecaa7b12a4026553b8d463a0aa9cc09b062e33baa9bc74103d5100e2418402aa6b18ec5b753278e4a4cb4a028038907312cc41c52ab81ce01f294fc317059521365eb933a8a57201c42683890dc214aa891c5f7021a17ea88ad115253e18dc95551158c7618e49935109a21242124e4c9c920f544468459115038a44a2884d123038a44424e4d109038a446a457c239096622ba4e2ca3f126e09744ac49bf938a26fc32b89c8aa67010403d5531863a1adaa97c11b02b554b624785feaa57046c0da5529875e07b2a4bd4970655549e31d86b0aa4b0fcc2558430a1ef00f403d412b825605927ead0f71faa3eeaa91c037006a0d8c1fe552185fe0cbaa8fc0551ba6022c23285feaa3b0ed437c551b8e9e17fa268c0f709a154660938160aa2f01440a55515820a08c2a89c63925861f5c42f866696df3bdc2188a718022005c453420594e2342c5558205168129c65388b6f04062b92538c20b040e29c23afc06900d60e2a076c75f01d954469fe876309fe534aa87c31b056d543607184f589ea021c237550b80c209fa77fc5491dfd54260448e9caa0f168c98451eda3da1d22a82c7372071540e53a8557177951eea3d8bc690af16e40da93f710ad52be314848f295d54062458590a9ff0d2c3aa90710db21b4c315862f097a183435d929d06360a941cb805508c6022aa39c25b28c547a69bc85389f070184a6b46e78e3252f2367c3010d9d11de38c91e92755029e1f984ab00da02540fc94b728e61b9ca09941d08ee51740d780a6809b03e47c1401987e2013400c54b380ce52caa7dc0f9065a1354a64c8450fed4bce0fe851b29a54ad604d831301c544b625583f3085d0f6e08b81f30369094616382c304a21a021e7c3db079e1d0a46dc67d11b543de0ba816f21ed440e30686829ff3532440c49a58e26527c881499381e201f24b1c711277516a64fb89d9139e16a41c8912d0b5222b44f8453186ae4ad2067c0cf0e460e444fc86f31ff2164c0d389d9134a175c29887271326258c973c80b28a138de0a681a4819f26944f88531019e263c4d2854522ea168c4fb894500e601bc98492f3279126a69d1892e934b4b9c4d2839113e1269629892e701ba01cc4d289f10e421c8c1df89ff0e5e4bfc31d9294934b269497389f0934b14c49738993073a276428980d300e208c471b820b02ae1cbc8c5499393b226941c88723135216a44c9549f84aa0a92973c9450e16527c395889d0ff6432c12a88a5104201cc03792e70789527e298898ea2571c9c1cf4531a25614c4067949ea9932034a52549fa93e44ac45689f6a977167c47754a586ae0e92a4fc531139e27642d489f6a8af1a2c141512b873227c250cc1a728a127e64ec8a190b52169c4fc4e3791ce16a446949d5936a16a44e549af80e601c48e2919d0c7e46ea4bfc80d074514c62988397119914c64ec897f0a621b94015807100de009c00d81670aae052ca6a912b1c6d25fe39189f08a631c8c4f889450e1615144ec872b113a20343fd872513ca195c4d789d5075e14c4372802b2136069ca288f1d12fd26be032939f25be159c4d7540f80de139c23753e382d20f1a9d9c60d26454c8602084d2a63f144c2ba52d1894a134a876d0ed00f94b361ac8386a3331d541a386d2a2ab01cc324512d8a26033c4f84feb849e0b2a45ec303117923160b488c49f7f02e424e427d876609f27d1c75727c53ad63a68f68912b03ac44a4eaf83e64b32455c09111550036034800c915f18fc45780a2918b07d4a69488782de2314223937b110e005400291549d3b159c2374345868a0cd40714dab80a2022a6afc629248a103a69ec3b10e8533be0869444982b0d5c565c135277128261888f40937744b436849218c1624824a4c5a7275520ee0568e9c8f2f213c32740858e0e02141d982770c560e3c1c986f70dfe3db413e91f3145652b2042c0850d930ed405c82731f7d0216042875309d61e5c36c86d106421a2c3648feb1fda01944e5870d25351b2604284eb24ea1e5c1cf87530db20d3410d93731d45189e04b809d09390ffe04c809d0b2d0f2e565935a86774c84694431fa62a4f2498e40858f2e0e7c51594c5248a021431486fd0dee1bfc307831f0c4e00e41238099013a1f44518431f810a18a430786ff0dfa49144dd8797298a403404b80af007204ec1ff83cb026205742b8935b0b8a0eec314860f201a025c31792450592357c38993af11364d04364849709be038c19d909f05260c7a364d4ff0c5d0f2e09d86290c1e403431794c5024e07641e5857128ad0f2e30786f10dfa1b2424b84df0b8e3ad2042d4c5248a104404286fd0dfe0f2c31394d7007202642cb4627827652140db81310b2e057423f85c8879702142088797298a0f2c06c80db077a171c75a85710a8e036c2e393111412274a1e5c0850c4e104479383ff07951b269bc854287ff1bc437e85450a8e057429f43cb810a189c208924513760b24a6283cb092a137c27780e30b8e0cec75a857124d247ba1e5c0850c4e1044793813b0dfe1bf43cb83cb026205749d98f250d164d6c2e2857107761b221e5c0850c4e1044793860b0de21bfc37b86fd13761e5c0d381270796126c0ec83bb02760ffc2b885c5034a20ec345935b0ae21b269a18d5e87ff)))) (q (q (ReplayFast.packedGroup 6 0x55dc06d80d9013a025c04d802f01321cfc3a7874d05ee1f4435b85951dda0a3c0768a5f1276296419388e881db03b448b8927125a3ab449240ed8136401c52580ed14a9245e04d8327216a4b6c51385a7142923de1e692712aee036c06c809d012e026c04c897d11d61cfc3a7874d05ee1f444b9898b0d6e260c48b859512da4bba1e6c58712be161c1e688f692330a6c32548f7923255dc4cf80db01b2027404d88eb0e9a26ac4d187a9216923ae068801d073a0a84045902f08ca18ba474c2ad25650f3604b809b129d020604083cd054620ac3aec09701360a843ae487781b20ee23aec2f524ca24da371c6f50eb90f361ce8395079a00b415183990dc6545c00e80d10116025c04c81e91cb25452371c09b0546025c15082f507320a6c1e6801d01a2022c9ea84390d7a08a4931801d005a0514a1f86e311fe23ac47488c311ee0974396c15721e11b8e04b809921462724884863b24a219a442f87d68beb41e431190828b33027404c9356879b027404c83cd0de616642cb88768b330f3404d80d1012e007415182a10e5a0e742c3839505ea022c71e809d0de602642cc90f501b20f0439082b3012e00b4a8a951703d2498c3718a25133a17d448146e38dc629143288a5e8dc7256451d8a1712aa24cc30186e292b3025c04c81e90ca21a4483588fe879b0f34068801d0346022c2338465013a025c24c43cd81b21c1493880db013a00c4016809b005e02649cc8395053647e43a7895915c21f4434285950a820d8c30e83cc81db1a5c960408181da5614805863b0102406452380d90782271280cc09d01361a12040ca530e320364017828f01b6027404b808d0136026434586bb0cda020425583c10b0e2674a128f9f1fd240ac0f980e9060a0f72805c0d9005e0a3c1e090189eff027404d8686938b036406d809b0cda1aec4e2902b0ce2412a4e2c09d2085256606d80d9113123060e2821081db03b4415c0d9078103b6ac280ed23f220aa43bc0db0b8e43842e5482b8c62027404c90431fd221dc7eb882b209121de04e80970e4200c400e88770e9e50849cc841b0bc6126243bc09d01b600c4a6680990fa120ae1f984ab0b163dfc43b40ed94c618c4ac28719013a025c046809b0132161c4d38f9f20863fa481584ab105625641cf835502ce03b412a876f0f224f24a5e80e905fe4722076c82b013640ac04b900b138a0bd48fc829701d920ae04e904307e612ac04d902b012e3e7c1b2839323f223947eb8157086e20ac41887c927ca494480c8293052e402c4608047046e0982076c09d012e02647cf90431fd23f5c80c900b07e6046c1828239008e03b2803c93314aa0ab44c14f9b9f36401c16a9028ab0b03641e09040a0b3418431c901ca05b55dc04d902d013a4164830867114ae3bb45235583806e00d41b15581963e167c646557f8372165aabecce10b3e2ccaabdc59f16a50d161da8344aaf3322c2ce8b1e993b55e464e859f164555e62ce859b164933de59a859f0b3a33daabbc09b013a0a22a30c3b104de0bcaa12d425078d3fe67fc83c690bb518442e55758e0a3682ab9c73d0db155c6a358c530cae3152951c0f301e23cfa764cec90c8d0d161a292a2aadf0d0c7b4556d844217eaab1c2352aa30c046e8554f912a39b2773c4a709a53326236849508dd03f6aa780fd19921c2438293150a8a1b94375931d0a7e14e40a885a32ac513ce39e95530dca1bac2794cc9aa9e03f4aa885452aa61cf427585f7229617fcab685bf1dce3322ab6d5530e7a17dc8a585ff0db216fc7a05551aaa2138e383870509c5554638395512abf1984aabc6631b195546383855b9a56197469844e39b1e368432f8d3281fb1514aa795530ab6555c271955b2aa2557c07e556b8cae2baaaadc5450e0e556c7bd9569aace194ca0ad4151af9559e6bf8557158103f607e84e382661d0438488fd24c503f62a295572aa603f404380e309c65556aad95518e0e1c14a86cd8f1b4204363288d9681fb1514aab955302661c1c384955508de038ca86810d01fa489caad9550aacb50fcab0c033051d555eaa986e90dca1bac322864b0a7e14e418d84c323f2038c04384e908dd156e37486e52aae156c146864a8ab7555c382855b2ac2365aaafc73d2abd156eaab95610112555cab286512ace156c71586391c9a0c7471a455b82ce10e401f807f0efe21242ad55678e7a1c1418d830d0da63682ab2c7070e0a363aab1c35508ed558639e955b2abf139c8a55557aaae553aaadc7072ab6557632b865d1b11556e38395599b1a194c6ca55578a8a0224aa986e50dd614fc23791f909d1555637286eb0a7212ec23755538dca1bac038853eaaa31c14aa886511b4155463828d9681fb1d0447e81f101fa038aaa7c7051ad61c1c39e87091ac6308432e86610ca635a46928d6509ce1b4436c86a30686359c5dc825d190232227bdc73d1ef5553650486d09ef713c472c8f7b1ec9138e372873d0dd6035c27184f3a6e614e207ec10301fa11ba111c73d09e6088c2ff554b8c261a0a57bcaf71031552699d83c5054e41b2aa3c14f0b2d28262618a08aa430a94044839e9a2f130c25f8e82974f2e9c68b82ad18e94046033806900da3f6a195c0f105fe08dc02082cf06564044130549781e21b14a905491a92e5242aa2c65d16e1550e39b8742a717169c9c548b78e2e) (q (ReplayFast.packedGroup 6 0x5ec87748ff81de50c2476c8ed05a60b3c84b48eda1260b448ca48ebaa062f1a472ca75160604d45c44861894a177c22184d69057015c0a645e18bc218e431d8f788bc33c5c31b8f028723111422e8e3a84971c143a687350e860e4426385a30e9a20ac9cc85450bc6092c1cc839d072a239447588ed11fe218455f8ce30416178247fcabd19c230949d5835508ee22c445c87fb104225e41e3486190c2339432a8ccc90c317841058207150e299c9e483b504ba29d22f0c5e123f62182476cd351b3219546c848eb8e9a0e4439c860d248a09cc14e94af0da5239635185c78c26405a296c5c71192038a125c74d1056429c1c8874d2732178c39a86a70d46092c29689fa84971c14125828e918704246d5482b872213ac41548a9840640da43bd4dd0d4e1b4a415c72317c51d761059330872300943a686d907220d349b94499804200dc20d439180ca1d3439a849907221b644e583210e0a0bb4984898c872313ac1c84499872213ac1c890e10e9a01944da89cb0e2e168c39a87050db21b442fe82ed0d1607fca12898c872312641c885a313b201c403289cb13aa169c2a18507136d12661c885a30de61c8c79489f8877b1c4c8f2408184365152012c02501021d72068c25d190102062cd8876804b00941c780d0804b009441589d6804b03440408097006200941de8a172aee198c80684131371009604c809d0b2a1cdc38480810e4e025c24d80250e864d743ac4025812e027424d809b0132165c37e86870b2a1cfc1d987dd004a23a445440d18102036c06c80d1013a025c016801d013600bc04c8499118605344eb81ed2a5248742cb873f076a1bf4343882b06a2126c313802511d623a427c827f11ca11849344025813202742cb86fd0de60094040872701b6036427686b70c8a26fc32d86631495126624c88c39186275a475c9d30a92276a461c82b1186189c20988a89187026404e8595012e3a5424d4499812e02640f488eb0eb9009601288c311da02044c186630cae25847c98976804b0094476849884570c9c4264025804a230c115827b010223b4abb89170cae248404b809903d2240c52390af125900961158024918723b41158081012e026401281e90b0e230c484865d122223fa484c097013200940f489111211245e04b809903d2242480390a291db08ac47649118786009406c809701322492479d33d27364cea0e4c1c9222123b604b8099004a07a4475c8f30b3e21de93a89da893308ac04089ef0cc6195c4548499012e00b400e809910ed1266475859f1366276c272849891d723b47c98902915323ac040422b84561d764f780810cba198c4f1875d13650ef60408a170cba283a115c3bd01a249d411888a90455230e4618080877b03442c38229076608c438480db01b2027404b803109360ef4a66935e91d7278c32e89ee91cb0204499865d1255230e4cc865d134520ae93a88c8804b009404b8031005a0074017814729d2052a24cc09d012e104c24c46898e7e47ca157c2d305a244c20d9c3430da50206157858701020e544d3408183660364017828f055e47e4040809907860ee434483950e3a230c1c988e5105623ac48b8a6290570abc1c980d1012e026413b837b147e194452d9275046207a485889108d130abc0d98395149d06ce15783950c620abc04080970136261c0d98649127624dc415868914ae0ab44a790c88d13027404d8688929f00f4073809d01364aec75392b89277025c04d826f052e0bd2155c6f50dfe19120d9c081055e025c04d81b3076209bc17c41b3a3f2261c03380d901a2027404b809b0132161c49b882b134e24ec52d8351064e47fc95992d521a24b5c8d882ab055212ac1f980e7007a06ca49dc68b013653b452b8a63055a4cec493d4011f612346156884c855f020415789f491530ebca2742af805a0e74454858701b200741dc82af028a498c04c910e855f00b41ce8097003a026415748c3a40a18ec8fa48a9873a025c016801d0132230c157c2af10ef052c0f445998e3e162e0ab9214855f161c06d80d901a200b4017823121c21d3c0b08877124e4e64385872121ea166414785cb055e0074016814b11a2036406d86bb013a026c4548a59148e162c4cf4927a856441a461c58701a208a493188c2924b0efc85248c3803a00b40a2839901b200b4a1f83b9012e42c489090f902de230a48bc6390c7650940b791ba91d7019c04e8097011a026c04c928523ea4304949919d2522497c11b80e7007a046c22683f321d9162e31c863b284a46ec0b892fe855f1c8439190f5252e036406d86bb055e294c50985b114010abe04e809b055e445494c80990c6e19c48fb858b142923a6918875d8826189a157c2af0c7218dc94342afa59618ec946422f8c764182053d45b045d020604080a7055e0ac614e9070855f20ac04080a7054655dc06d80d90d761d74474902c814f20ac05340ed9f3603b47cb82cf1f3903b616882d32011029e0409577013a025c04d809901da23ac52b91f9130e41047f4902b1f3e410c8198fd7055e0ab415880eb014d23ae04080ed2aee036c06c83cd0d761d7447588f78e9a1b4a3aec0d9010255dc06d86bb005e0a3c3ae905891d7036406d86bb1496294c523868f209523a60409577138a291c3aec63b20150f3630587210c960a4c83840ed8eba0f3447b88eb24e2) (ReplayFast.packedGroup 6 0x4222430c4b3210920d609b815b211a144c28e85c92116179c2f182970221190e8449145021241dc7c7816f0c831134a4945f585fa110e1e09080832319043214015860241fc84082fd27f1003683d8235210a028c3e987d727ca4dec4198015001a423428c8525130d00360b3800d2112256407b907b210a08d405187d7108a014c83b86bf10c1005625983090c7e059c035805320ee10dc21a8011002a0644846800d211203dc2218795131a422a0c8c167026e41cc0c8892c852b0c44a22426181260b3c9e6400d92ee4214130908f0c6e12cc03784bb0212009407182fd0bea422c2f1805320ee263419080f5052a10fc84185c9091e144c299908720e60fcc006843684c301bc25d8109004a038c17e85f52116178c0299077131a421418d831720f641f42e4863b24a2144c299826120e517d625d908508920a8c14a883521010a56842908f0c6e41fc0378109004a038c17e85f5256a0a54146907d05ea41e41678bb28beb421484786370966014c83b907f01ea41ec3248b6f156607d40c7907281ef03cc07b85f4930718ec83d496185be41f23f0c6130cfa191a35ad0870cfa0b2a332c0f501e217d683b80531f1d10be35a9082856f149421a4107889a033406182fd00e600941f985f50c62390414782b720fa00cc83c82ff008241fc03e877927de10bc289816520e614940838383211917d60618ea7008226ca2ead08307de25820c4c29910ea41fa029c29b210a41ec31d818921163914841843f07de1f8484684b1086220c49f2925120fa014c15082a320f2260c83f418980a60624844802500de33bc0cfc31d2101014e029819d1c8a422c6e99089031306248424053a0f6423c84189c500a6422c22982a11331014e84789c5210641ec31c819f00a641e42fa8999258610e422787d72112217c2f886650e4e15ea029c05326ea42242ea9084938b1b044bb4999a0f217d4a894983862e026c082806f2a7242244c180e287db1b0c07c82fd06320c5483d907d07da41e492893810b55221e5cd807c820f043c8448999210a042c83b81071f1e05bc0fa809300ce043c84480e501ae111c44385252a66144c84687790f06219442283072102423c25b86bd1e5617224dfce8f210108fe17f82cf047e5242026c1fd03f607dc839907520ee32f40268f8e937305eca4949b782e217724d9c29320f1098603787cf0fa6504c3e4937b02b6001408d90fd21020264150911320f2038c83e830f04c241fa4d5c2a120f1269e00a801702b61eac6e8492ba3b224ac4d1c2c7210d267e417883126f64f944cec15b002637424ccc4a521090ff61fe90ea8fc301bc7298105033e39142f387e1210654541d78999210a42241f784a5087600942ea84c301c60bf418b831b20fa4aa483d499988ce4da481c857a931b07d40f9907320ea064429995189317422c0c89478930708d418084a501f2130c260908d210e02544c1907703ee18ec9674987a0e606448454983812a1294036893313063cd49e881fd03f641cc65e907493070fcc31d8430809b24cc036907f01f2010403e877927de013483d830112aa423c26184c1211a421c8de912d03fa07ec2899073219a41d2026c93320fe03e4020807d0f0621143bc93ef009a18c449b908f098613048469087225a149428c907321160634ab2404d894203e4a6090870982423c361804d09ad25f6020896d81e601f22eac1892116391484183ef211e21d435f907f053e25820c4c025020a01bc0c483f3210e25b42ea84c112fa18ec83d831b01c525f6082893300de129421a8519211a0e0c8404189831225b6847887512ed06260828933094a1754218842f0c76144c28e851920f641cc846831b0312130c8f145d5804a0414037883127ca25b479a884312661294261908d0baa25cc4bbc2a320fd25ce07c86c509ad25b607182fd062e0c6c83e907b047218ec6e84933888e110c21d8f8f2116391484145ab859e0cb2026c44709662214a6084351266421c2d5804d2119258631b90830bea10fc86b91af0ccd1f8e18382b50fc61a821eec09307b9257e85d907c87db25541f649598346422a4aac0f90612111c41c494f859e21f241ac06f021200941c142c7891e420a119c6c10c720c041198093001e41f46838dd1062a0b343eb82c710ce19b43504233860201ac45393cd046608e41668eb320f90fb61508f8e809b129441a83030d861294350866d009a394c72883ed26f2163c83a81f3210241dc18c83cf879e0efa49dc6a10f171e2c6e8493380220c0c36180f9094a01b472748758c6e11142528875009b10c479a804c90eb11142528875009b210c0264875802e0024361830301f224cc19682cd0c6e11142529433278e01f46e88f8f20f60a5483c82cf20fa10843368875106b20d4420804c9267111425289330fed24de83f830301f2111c41c907b052641fc22384a501f241e4020807d0f0624ce422804c925b112484548af831e064c7c7844b21151a4e3499077111b4f5c840469383e641d484083d5111a41ec18c8692911b433478c907d210a0f540c78f8f0326422c225851302ce2234a1e908e911b22bc44680091c4524ae31f83ef096610da130c237059e0984a2e8f4f294902b61da80ad03e124969b58917a94e15642a98abc922334042ce8b409213155c6be4903868651820bcc17302f2))) (q (ReplayFast.packedGroup 6 0x199422384a52a4d01360028321001a3e3c026831b211e0424844893721090426026831320fa0c6c84780050cca00347c786c1052641e40af812f0ce21fc48439433091e2662026c073009a42249ff9087210a013484480730212423425d802501c50426026908900e60014332800d1f1e009407184bd211e18dc1818109114101360398005004a038c09b908510ea01341474137a10a18c4250800d1f1e117400286c50cca21d484784c309821ab48469087298220c479a88330fea210c3c189731102524c2e6907702ce08c41e19497066241f41668420825f0bfc2d541098d2607f48394005800a41fa07bc44712d900164c680050c764212029c041110d0016002908101ba4fe2002c98d00a6423c012800d1f1e0c2400280e303124214259807e800b0c240068f8f09420014842807f889a1ac2002c00d1f1e01fc0024053804a00347c7812f0622422407180f70982421484394c110624f94753804120f20a4483d925112c100364bb805321120424012806f001a423c25e819f01c50036842805321121b0415090790baa374c231829b0019014e4e2805320e604dc8428301094a111431d897310863cd49e3853680a70c04332805320ee07d484284a5088a54d209bc05320ee028c2ec85df13164232036c1f720ed0136190908f0986423403680f709420904124907920fa0bfc02686c504c10136070804c818b420406a829320f20394720823f20f9030e306862c818318c4247842e80ff03bc83b818b014650fa002d08501de41dc83982df000a14740d0908a800b0a5483980250cca41fc07b908900ea0624842844d018a03040618005211a1e84039907b0c76269c4cf8430800b0a5483980750312421422680c5000a08cc15b807313050016226882f10664dec3c18137000a01fa16fc29520e6009407b908900ea0624842844d01de41dc07282df07b208c4a15908d0a8214944699345155d0b7e332907f01de0f8c83b429581de41dc332907f01ee42240b3914d07c650aa0c4cf8f0cca41fc07b908906220c34185908f20f641f431c92510fae20cc842818907e60fbc4d1423381ca03dc84480250cca41fc14a908f01c6421425c818907e6421a0c4c44d21ad04be0878294824f067c22140a3805a009c84280a320ea049c25984b109561294847908d210e42241f2819f09b9049e0519075024e41cc2fa8113004e00b43b2908d03120b7c119908f0d6a130c071812f21124514508810920ee41fc7c7816f0bb904be16f8765211a24b40c4812f20f6421409390730bea0c3c83b81f50c850c3e842812f20f624cc01680270466423c3b2908d141241fc0298f8f0c761b3a119c2df0eca423401380a320ea0c3c83f8a1121124214097907b0c7e24b40c4812720e617d411981f520ee014c4ac430fa10a04bc83d863f0eca423416f892d0312049c83985f5004e00b411981f520ee014c3c38f8f12aa422216fc189025e41ec842819f211e18fc840830f062a41fc83e83ed24a242243eb8833125506263b2908d031203dc33290890faa41fa0c4c12720e60564097907b210a42040c4830f062a0c7483f907d211e024c11c8db08313144c0c4812f20f64204842863b025e41ec093907300d217d401983dd114e41f411a8eb3217641e416f82cd07864f3c83f41898eca42340519075004e00b404a9087097e163ca0b80e2825f21840519075025e04b40198e531ca21e142e181891f1e421414b89368f0b423c0c8828e8313062484245c38eca423449680a320ea4214093907300d217d4013802d21121e1c25d907701c607d40848f8f02de1e14289851d2116178c2e1857d0b1e3b148434785a10a049c83985f502262c043c280950882268a496c027005a039407b80e3097642223b2c76520f6049c83981fd210a14942fa829720fe199414d8293125a3e3c83c804100fa1e0c4d594b3106618c49a4492d853611347c747658eca26fc83f46b58066024c04a86b520f920d631f82328ecb1994093907303fa421429285f50c8718ec119cef714e210da051d0810782261c321907b024e41cc0fc90850bea18fc25980a313924202051c0a30cca41fc9fc908081474214259864320f618fc093907303f2024403485f50f2a52dc9f288330eca41fc11980a31f1e005c003843702ae3d2a3b2c12720e6190c83d9085096607e42fa809100d21e549f2863f053a4b0c83c46438066190c3b2866520fe0c3414747658c8624b4093907303f2024484285f5106a423c14d8f8f0c6e1d9241ac643006620d2496d085006612cc847883586360a3a321c1a7024e274c4ea9089034e420418c892d024e41cc0fc90850226009c01684bd19de038c83b864302121de47c793cb02de20d24eac29720fe069c8408319125a049c83981f90122421403485f5094a1e543fa86c5283524b6093892d13a74abc15586450dfa04c24e4c30f062a41fc83e866507b9271614d907a8fab009c01687d5210126ae2fa8e4120fa024ca5949999d32420a4c6c29720f5049e2218127130f067c84741278886049c83f830f2101049e221812720f6218618c90808467199431f936d1355049e43081272102199411941278886035409390750bea009c01680c103f607cc846907721020e0c0298319211e3e3c83d9085089a20e24acc93310723e3a496c027005a039407b80e3097a) (q (ReplayFast.packedGroup 6 0x7cc0744933841624ca217c725085d03c6078949290770ebc41d497d88ba25f24ccc7572ad90c36392830c8023043c008498d8e6a54724c5c0e721ed261e01e92aa844715b411149838e4a501246dc4c111b525de0b692f287b7070c1ed4973876652b24b6c73b288125860b694ce8fab1f54a3748c18e9a438a113c757044d02ae0558e32891b1234a6940e981d223024afc1f92a5d230e0cb88c28b1f163c9bc48d582e223524acc4e512ab104c24b49378ea6439a499c3c71b5a190a0efc1df093524b640383869257069c2cb48ff876a40e2476c35924b122be38b83c525f61d22450c4e5092d223626186b6907b04cc41e488988262b62443c691206d1e26837878890eb0c847e24873a59a21f499d48658ea643a2430c41b00b6126a421cde1035e2e0a41cc8391c1e1a5c70a48398d1e1a44706468d9c2638643468e168307060c2ca45c18b8212240714835a53e0bd2419c60d26460212418c4872a8e143c0a3805f00ae4432417c6870d0220a618b86b88fab1f542a6947c8fab2ab42a88d248f77553436c47a180be106a29bc53711da42523cfc10b046114fe29f811f28d91e160ab838a8ecb0a049c3436d86ae0db218cc319051d1ad69d283868d63167c581469386b2224233ac6010db6427c3414665815a1bf47aa46438aae4eba320c70d0c7e1d2445688b90bb63c122efc477116222e43fd880d1042177c497463f8b46174c84d85f5834e3fe22efc3c7173e0e922ead26b275d170e19e8755002916ae0fa821083671d340d945a5882618ba2bcc05f1fca106a29bc09f11da464c16a91a88a3f008401981468a3b035411444cd806600dc793841a8973017c2d744b396aa2b0409a8c288943016c2d7445b9f723eec1678fb481ef03dc25292dc889707b402b81ea88870ab49714125824a3f2a21bc67524ae0e8a21ac6291116183c80644338ea60f92218c70929525334381442f8ace14fa207c68709260be2006c00d0af2103c330865b1bf5103e2bc8e070c3e15e4a3343f3806e0b0c164831705c90fb62b393f487cb1cd43a143dd9abe491478a840f26510f3e86593a31f610c3e353879e861b185432242df868652e2163cb59026a30b2130cb4f026a308a0c0c18104c2155c6b042b7813a12fc071429589ca127a130c1811ad5092635f86c125d509062d28dbe847f371c6d48dde84672b1c4cd8abc835b1cd4a9f81ac842b0c141ee419f834e165c23990aa83130d5456541378e6e04be3848d3c824f03d49e641118712146c9d54109a676514415a87bb0369041e972859281cb0d640ab8551246903169d788a52686208434590d50789030639286f31e52345c2e440ad890e1a1a051d17716b501fe08180ba80f309cc838406d819e532a01dc3af1e3900561d783ea80230c443668350801b1334444851f1ab1001615986b909821a1a001d081002a41ec14b801520f60044839800d1f1e223483b816f0006033400280e520fe044418182ff211e41f48428e41020e18c48438e67058d005600a8003800642142598126800742040089073000a03540068f8f000605bc73a907680070044839803b00fe001401d801120e607e483a9081000641ec03c80c120fe039406a800d1f1e028c036907d047e26ca036c1b9043a42ea01dd081000641ec03c80c120fe0014072800d1f1e019c7a5803b00860104036908280f3001406a80a31ca63944049809120fa41d412481b91d660f3c0564003a10200347c7801120e6000c0b7907707a604ba001d081002241cc00280e5001a3e3c09b83c300061dfc1e987c520ee07d447f859f0429000e00280e5001a3e3c03c81090006031209bd081025f108c0024109800a004483981f520ee4514072800d1f1e524c4999084818b031483f801120e60014072800d1f1e019c43293d11e963dd43bc93c7000e524c6e884252109031684083d10182024c4af40c1802241cc002810b20ee07d4087908901ca00347c7806710ca1de4a498447210901b683c8241000a0354069800d1f1e028c147863129ae421c4509084802300444c6908500da4fbc0028011021e42240848513001a3e3c22384a51e9901b6008898d0ef20014008810b20ee043c84481090a2603940068f8f00da422c2999085211a12940fb8015018101b622d89b88023421483f806d20f60c040848513018a1de49f793fb002218ec6e8801708650046062877920fe01b483d83010212144c0068f8f0896422c31d853300224232062c00d1f1e001407280a3287e059c457949281830014072864280db028c414908502ce0014072800d1f1e01b43bc864080db04240b3907f0a2600140068f8f01464fbc43988af022244b484380c10189004625893ef000a03940068f8f00ce10d421b84470022451403688648213028c0b240cb8a923372002c005210901fe0fa9076809b18e4928400581460014065812f0212144c0b24005809a41ec31d800d1f1e0014180866500fd04260978071026e12ac0849086826f0014026907b060219943214109821242240068f8f27fe04dc22082c6826f0014026907b060200347c786651072423c18b863b20fa49443eb93fb10661de42198009132504be0978127824e423a097c00d1f1e0014026907b20e6042484483010cca20e425988350896144c292908b17ce4232084c005009a41ec180800d1f1e) (ReplayFast.packedGroup 6 0x206c40688070f560e1a507cc5900f2317a4f7c359116222cc4068807070e1eac1c449d7859a144c00c80e900ce1efc29d83b5076220d6585859d182520ae1d8873f0ca6196c60d8c170fbb09cc1a1862f0da609b439c86d9092a20d23dfc71306b2485c1b587f90ff6200ca168819263251441e383c506023abc08d817101ea056c3d587ad0f6f195c7724641901a51440d78d7a8bdf03a400c83b507620eb439f83bb0c8227dc013801b029a15148ba85a300e201bc90781ff034a4b7c39985ef11951d6e0ff920e8c8300642a283ad00e201bc013801b076a0ec41cf8e37075a00642a291750b4601bc07483b503fe1f742378065241e272a2f7cfbd02e643e22b4c1711f5d158e39f86d88a6306bc6bc442b941e2d7220fd331078e205c9a093bd07d10fc65648b5d026a30c21f4cc450b3a2c62178c9ef1635075e153954a839332a42ce8b2e838b17ec0c589d682271abc74140e9875a14ec66f83b5075a1674599407b8b3a337a033c53b076a55e200cc531003214ec1da83ad21c21cfc1dd85630bfe07fc2fb85a31d56019c03d8c7b115a31f203dd20f22da332a033c1ff0ac6019c8b69209241e210a033cced115a33aa00cc5310ac614ec1da8eab00320eb41dd9208808b099c1388038803314c439f8563003217ec0c58540803314c42b1804500320eb41dd90dc803317ac298801900ea158c02285cd00f603a40d281670a260ed41d883ad09220ba4178882b092a044c1dd80670122470498392bf24e64bdc4af83f1046e010421540e9875a061c1dd915880f7059c1d6803f077648f407780e90f8650cc03d90dd25fe125422092f681d307cc0e180ef0421006602285eb0a62158c0b385cd0a2607140e4801926f6257c07441c98b9a14c42b185eb008a071408b809102ce144c1d687c30f7e4ff44af81c9031e0eec82341c99fc2427424882f1092a47748cd91cd07e201243ad829b234900662e685310ac617ac02281c502ce0064074c1c903e6070c10880f501d2063c84e82ef236d0726801818f2315006608b8133008a17ac04885310ac6059c2e683ad00d207e40eb81c909220bc417784950776284c1f49255243e006492343e9842203d496c41c9834e0eb485b81c9042203d486c945f21b9075e0fc8133034e059c2e681d7216e072410880f521b20b8417590cf046e42f20ebc13302a206940fc81670b9a0eb417482f105de0a6c1dd8a1303ae487c2b4926e83af08dc11a928a838b059c289841f12be4ff49bd87c3038a075c0cb8fa905d20bc481882372029075e00182e905e2451c11b9136838b071420f81f9023601a4048816707d2065c89481d70ad303d410843e99f521244178849520ca405400c905283af02440d381c909220bc424a916f226e00648b041c581d2065c00182ef229d03a67d482ef20790116298856302ce173428982cd03ae07140f980e907d21f0c022803d27fa257c20fc41f030e065c7f0441fa202063c7e341d78bd6144c2e68563013e069c0b381d712be462c0c781872006072420f41d7813e069c0b387a70ad250740cb82a30542072491b81d7243d15a69fe937b0f861dfc07487df200514c61d683bb0a760ed42b48eab0762052432085310e821cec39f8a150bfe1edc07f85ee942b14ec1da8eab076205249aa91592412284e0e1923c8ad30ed4298856893df16746234641876a0ec43208b0c93af448c11485fa8c8314ec1da83b116ba299c32090e116b524460ff94f68a6314ec1da83b10ac224442988b0d16b6299c320d5790e1a1cac44e87fb125e27bc456858304c114c648886410ac20ec429d83b50a622a1c101859d13c63112298c531040604d499895788a6314c450489d713de06bc55d4531958e14c454c49118a762444507c59d1af526fe2ce8d7892230ed45ae46418ac214ec1da83ad12220eb41d883b516662a846008c6d137e33aa2b4c7410e761cfc89187b70bf514ee2b486410a76158c1d883ad073d28265638b5b026a30ba29dc641076a14ea320c569075a0ed41d88a091402284c2cf80a3163e19045994a09941215a439286f11b0a35fc51e86531af928261da8a0114120eb41da957d0762283c6128a0f076a0ec4509c59f1619283e1da8a0f0b3e190458f4a0f8a0e283c2c985a3076a284c9de8357142e22c445c87fb10420dac1e381c316a1284e1da9580941f069c50785a31412284c1d683b5076228542cf8a190762309250cca172b01285650a8b11164a285e9de940129492856abe8b0d0c825602509c3b51401283e28383b5196a150a504c569076a028a4fdc59f1659177e9cd933c8ad30ed41d883ad0e7e15a487095810bbe1d768b48b0c8bbf177c3ae463f840e0f1a2efc5df0b3e45aa2efd57d0afa144c5ae8b510c7e177a3aed57d13f62d443ae8a6693f7167c4fd8abc9403457c5ae49fb84064cc24fccce50d2e339a4fac207284927be7fd94a4891b12d424649e39e124eba4edd09b101a28624ebcb1f026a2a622efc3590bbe4eaa29dc5bb0a7527562dd893693a71a2c4e4c3210da5271668889331c1126fe3868c14937337cc50d8b7e93672994598820b168d14ee283909b196a14ea4d4c9a9277926ae12a942e9347070c1e3499f837253c2299c533196a426a3d5d4510746257c3d5925093371bfc37a86fb0e02093c50f929f0c8d12a625484d281d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8a44c780df00e601c410189e5139e055c8bf863b2309037e03980df0c921a2c28c8fed072a2504032898f014e232c4e5852986aa1c647d888b1116640dc3fd880712f20e2228cc07301be192434580cf014e14644e088e3140a29847d888b3100e49641ac89848a33037c06784af8aca27c206fc0df019e151403986490d1614648b284af0b460a0c4fb451980e619243459343140d0f662d18282873721d415240df80e6192434580cf0a8a263c45d88a51042226c42588030e2218c4053806501ba01c4037934311ce0efc0ab92591fae0e148dd86e10a5212c436783c4819f033c1cd80730c92029c03280df01ba034c038806f15c2226439283bf11a6271c4718a0508de055c8e08fd70a3205ec8e183d92305234e053889901ba01cc32480df15c20e7c39286b711a629744708a030aa2235a469c725014e25444d78a7111a526be05385511199254646b865d148212ae13b873887370e6c4f240cf8736029c032806f019e25444e58a5111ce11b423789eb22aa1b3424784aa92a325444f58a2a91af01cc46b49518736029c032807313b2503c7f688cb137a155c46bc6490b8f1a2c9a144ab814e034c11889d9073601944c7820b0956155c4f844ab80de4634801924f24aa48dc25586ce819f019472489bd13d6033a1cdc0dd13be0e6c3a69399077e1c8c053806500e601c406789eb119626d40ab919d0c7646ea1cdc5c70c62029c4c780df01ba1ae44a888d7148228dc1df8887073626ba4a8c9c313be0e5406e83bf0c62037c35c898f0ca229744a8871506aa0bc431c8a4c9387037431880df0d7201cc038806f15760e6c4e18b4502f618ec7e84abb814e1944470439b82e205bc1cd49df93be27c248fc07100de05e47e6816d1f65171e037891f0b8d270e0398071234a18ec8ea40cfa7620e5406745c793be029c03280dd1fda232c1ca89cb12820efc2e389c30e9a449481789b504aa295a2e3c9cb0c62037c06e80730d7a171c35c9299149b18ec98149df8ca6293432b89de949b029c46680a7131e034c51589eb13b208c42ab820b231a18ec92749eb80de516a4efc06500de270c51b891f882611b221ed4ef26750e6e039806f0736408a1d5c7532971029e51580a7073a10f41d589df13e219744f5452786aa21b21d5c393014e0a7472c83aa887b0e4c12a806f04e635144c78945123e1e420a6c65d0ca22932053c52715760e744f8814d03420654053414d931e23bc389945513b2081c4c7802700360e4c21e814d0642029c2a28fc49577149c04083930755149e1ce89f10a4e27ac32e865713be01e44f245278a4e10f248fd1df123d2ace1908aaf876a02e417d479d833642a21d5c0cf00e216a42b383ab0f39029e069807100de029c0d24a878ea604ba538c551139d27062b2856b0b51171e039868b0d221a3c4de85c71381226606f80dd00e61c8444c4a69a7061bf47944a63843a521a52fc05f26c5296e26f84ef0a59296612a85a494af055c3734a55a2e62ef2529c73d0da1293e35f86c525d9292e50f82f2948f331c32f8c86948b350c7018fff1c2928fe04c80e2905730cc4158c3c94771cf42fb4a278eaa1b4a512c803259908ce0c0823294371cdc3818a198a1e2862217c42f0a123e6250cc50d0071285e2ce8d7689a307d426841c5838a14f250ac60d1427044c41741ad835a06c2507c4f70dad0ad699f8da0847308e418282b493df1afc360903a92bf186c15f8682918b390434148438a1e04c241cd36f28e1202604d8808905731442d88c348f6f141c29e42af855e000a3d6d3350d824ba23cdce131c321944705475b97be2fa43288bd88d6b16f42ca468d881a530a320c8390d1917be3a984eb0db2126c08085308a33146428d91ba8aab12fc9e280351f1514ee37a86ff0c8d14c624d81bd092d0fa615f825285fb121c74142f18d6a0f1a130c59d1885070e10381af25cd04e65438c250aaa3042074c6a321c5019e2cd8a688033006429d83b523d5006629d8513076a0ec41d685cd0032151407490e100ce0bc417e826107d2275c406945103862d3c2a289d7101a514408b87fb219601241ac81390b06483a09cc5450e7e07fc0bb85fb0272168c3cd847727962312246c73f083f17dc2ff85a30eb50fa617e8b5d0a261cfc2a2813304c20eec3208d7b100a20641e381af26320f1475581ff285e0a0419085ff214a0954a9084951a6a114c9014261986215142e689d7101a514458681c386b21c4c75781af03860984a12920f091a47f217ec73f0a8a144c1f48da51412059c17e8ff9241e14c42c18b6685fb0d642e681ff0bf6168c9d5930908ee22c407a81f5118a20349fe94510f8614c410842f181d2019c1ac801921c214ec28983b507620bc41f4836b0ff21fec9a08803285a206499d9451106e210c9988fb12756531c1e284b5060e05c4a5f42f181d2019c29d873f0032151487085ef0a260ed41d882cd0f7e20ac17889d7101a514417e81ff083e47f42d181510a810bf6012871306b2151428985fb0bfe168c9a293bd083e4c2423b82fd01ea05c44af87ad0f6e27ba4ebc73f103222c41e38911277920ae1668513003203a403387bf076220ac33186570cba306403c8c1690570b34289801901d2019c3df882b0e260d6439f85450762275c2ac866113de283c9de85a30bf607fc1e391fd1032) (ReplayFast.packedGroup 6 0x208425a933b070e0f1407a821492a322c4834494ba7a607aa4a2c68b1071250635686af01c524d612782c8923f071c4d9490d86660d0407148f581ae08a2477c04501a5239e81a871304aa2acc7e248e39a76166c69c40d3876a034a470c51f06fd1d861a4876091af13ac469c9370f7617fa404c4fb08e624aa00dc01b1011233600d8a3e9197006c52d48c78036286a45dc01b143110be00d842e808b006c02245c1803617023ddc01b0f750cde00d8336856f006c15b44cd80361332092c01b0249228e00d8f0c88eb006c23a489980365032218c01b0861170e00d85c2861f006c18743fd80360ff243ac01b1f050d1600d83449097006c78a452d803614b23b0c01b0ec1209e00d9326904b006ca9c47b580363dea3c3c01b2ab51dce00d8cee87bb006c1ee472d80365232388c01b12e51c3e00d94d68d9f006ca5444dd80361372274c01b09d116a600d94068acb006c793452580363d1a28cc01b1e81134e00d8f068963006c3c3438380360e0a257c01b14210cf600d833c894f006c9b940e38036038a252c01b268900e600d8038880f167c69443ef8e120ecc1f242ed85da34a21dcc203026a4cc21cdc2ad086d0e361e282a70642105a176c59f168506ae11287d482fb0e5c49240f79686167469340d381720be2067c0b903dd01cea6e810106a101c6243818280df006c50c9501007101b600d87b480cb121c7948595269a143c0dc402b83c20522014c01b028652aa013c7532781006e032839900ca00a41f183d100360e34013838f029601bc036802b05da01c40e083c31d963a040d58e3480e301c474d406d80ca0e3c036838d119901b601480650036009c1c6814500e601c403792df01a601b41f180ce81a752ec4ec855f145501ce039838d01ee1c4c0be80d3118e0d5496f93b882fb01cc032871300520f8c00d8027071a03dc0a2807100de05f447a894b031204d4067417d91de15440c4894480e7006c013838d01ee05140148065067e01c4471890d140a255c09a80731fda169449a872c80e70a74014406d80ca01c403783e329a900a64f8806f00e60a9451580f702fa00a42a28255206a2512014c06f00e60a9423684e50b52554c014841300da542a1c6c39700c905f607b817c84631d5436c417d82fa2512036c065005645e403685a882fb28ac0be89f083cf0954557417d80e601bc9158545134903de1c7806481bf055492140dd82de05a470e40d394e22332067c1790ad2247a053c2550e71019605388cd1456033c069855f01be079c4ff806501ee05f40b780dd00de0ee431d904083cf055c0be414da7f61de44c940d380ca05f44c780df014e034c01389d90462082c0a68ed7095e037c0678545131e01cc03789e50e1e0e6a0a6d25d00de4e547fe40f7895e033c2a2916d131d01960be84af0e4e033c0538065131e034c039806f094a2764118820b244a3fcc0b5911b029a48a40f3922300860fbc98f80f683cf029c069823100e601bc7f99225095e1c9c0678065004e37242ba8ed706ca144c90c804112fa0e3407b877b0ca6005c3e48264829b029c069823100e601bc7f99225095e28ac06f80cf00ca1184911804307de079c3bd882509ce1c9c2038653029a29220f3c0a701a608c40398a2b019e1184911806f1fe63b0428c8065005603744c38e99215a48840f3882709223efc1a844a582fa12bc51580df019e029c039855f094a50ac2f184f1094e05bc91284d32459129e039806f203a409429284b0894b033c0be8a2b0abe12bc06f807300de12940ff816f203a129c2d185251d4612c64ff86571405129e037807302fa12940b780a7019e05a47db933322c601cc037802b019e40942f28742894b033c0be84a50a321734053806500e6009c25884d30aca05ac253922922363b5c9909218894f173403985e7255a44fc0f084a7218d1596039806f1fe6179c81244d3819e05f4515855f095e037c2a2852513fe1c3c395889b10064b344b444b18b9a01cc03792a1203a48940b5913b03c2430c253c03d09a51296039806f0aca12c425284a7203a4a940b785e7244912c6039806f20424a840b784b12452179c9564565814e01cca1585e30aca05bc91284b124591596039806f204a12c480e417d819e263c03980710aca467c0be820b13b21b3c25884a5234e178c8d146cf80e601c403785651fa201944c7817d0412029c0138a2b041627640ba90f31dae4644020807d0f06211425786cf09ca468c32b84d682fb12bc06785450d9e1c3c39588a30ee601cc038806f0aca3f448cf80a700ca034c8bf817d046250ac01f85cd25a2468a367c07300e201bc2b28fd1233e033c2a280a700ca034c38886cf22fe228c118942b0ee617348d1817d094a00fc269471181be15944c784af1456033c2a2820b13b2157c4ff88bb1136200c1c246cf895e033c2a2933c8acb159406f89e48acb01c403785650c763f6a2b2c98f0aca08240538071004e05d436780410c7643ec76b91968d9f019403e877b0f9212bc0538071004e006c329863b21f6052c1b28ed7232e08d41324565895e033c2a2870f0e56228c3b980a700ca034c038817d02fe00fc31d9185046250ac2f385cd23a63b9c8eb44af9456033c25789d90ad627c2257ca2b019e173425785a88a3328ac06785190abe52ec4ec451991de029c46680d3014e)) (q (ReplayFast.packedGroup 6 0x360c30590350a8a15342ac859d1ad22b146bb872503520fbc314815d0e1d304e1e292fb20d12f9e0a48002973f42e481a4b9ba72e1254a7c4b6f84aa40d256cd07113690c7e4da8079063d1ede3fc8803270d0c7e4da907104ee2dbc2a2872715b22dbc2a289b520e20954393808513be1c942a28727063e4c7498a86e70b4605443db91ea96df26d48388277136a41c412a87130e562274406903518562e2445f8bf085230a443244b518ff250b445f8c7e96970c845a3c68b256d26d639389b51663557c19d49bda6862cc445649b5937a1c9c4da854515b3277c2a349b595962b644de89b51ac60d0c9a18eff0d16461c6be4b41a6862c7e34589d895b32b2c5a08ad90c622c7a5a0cacb137a0e5c4da8abf1ac603946474b318d362c82592ca1f05492c8699e88a510424d0c25a916d078a07dc09349bd937a26d256ccbdb1c0a2c8c65d49bd96422b644de8631071e2c7a591d33d273622fa590c39313792c7e39380df0cc2323c10a89d4937b26f44da4ad995962c746954acb8e4e272e330833a937b1c9c19d89cb0c62198458e8ad9137a144c1aa93af1136200c44e87fb268622b49218acb12f245b44ea4b1d8ab22afa56cc6610cc636342e38f8493971c9c4e58ad906752c0639380de95c30d5412e90d3079e4f2437387f90d16168c0a888030eca20e256cc5450cc2198c2a98d8d13be35f24e5c7270676144c4e54abd81ea4f9a4e5c66102ce18c49d7889d11361fec4018397268622b45658abd13952b2e81a931906aa4e7c96192430fa607f49bd94d2957b085460344118c1e104255dc0d706a12ade5d8865b1781104620886289567048c0a34ab1aace195c5304a9f8eae3a9254bc413288d210e09d884294e31394150846a94cb1d5c9a54a619b06155c5624a5da0e2296e9228279007129469d3862e949b0ecc7b64a498abe11ba520c3e10bf915266448549191928fe6c385491ad9032e0658ce0946f02ec7b794e29457168ca2b4565804a18bc208856489df13bc26f80e285bf1d4c16f45d5a75e2294410889d101a1754a7583c49437196c60b497392e6358a50ccd650aa22b02508c56d2739281e2a289de940b343432d8cd494071d4c4ec84eb209e17ba4ffc6611a8127de2cd8d7293671c349a1872b0d16229441089b3078927c62cf8b5493d7196c6ff425184a21a12368c6a30da12796a088d7c93c72c842d88b228943125c250849a93bf00943a988d693b73e341e349d98ea643924eacccd0cc2338a4e7c0612655272e5f7866117e5271e1a18e589387134c7b249c1810e038a4decc110cc2309a4dacd350cc236424d9c32109ce1b524d8c7f1065926b632e89a99b06167c5ac49998622038a4c9c6571b1125ce2a88abe923f1cfc2fe478f8f1e518a421c1b7108522669d788a510424d0c33ac6c10789170e23a88c68b1355ec6be45098a1222622adc121028d13de0b48938880f09541e7420d9292169c458920f26124f24406820d02be4cea19dc0df1a6506ae3518f8481bf156c19d80df09ee2d0c203854501ee27540d591e689ef34d406f8c7f275e2274406933b054e51440d383591136200c3898387050222b42d193411a5603dc2c984fb0de61bf4349864b0c06181433a8d4a87df16ec3db433b81be156c19d8d3509ee52d449285471ade34ac0b3851307de2d0c1038d2889ef31fc5a18d2b199a17342a284f706b21c4c1e3920f284a47f497382f11032194c25a851b112e06bc40685b9267621649e3925089ef07fc8f343ef86b21c4c1e391fd05e22064329880d0f550cee06f871306761cac44e880d09ee059c2c485c328a20fbcabe45c398d62c746a38c848b132d2c66d8d471a7d13de06f871306761cac44e880d077615ec11684f7247a247ca28433b8676059c69a93af113a203463f9451199a0fbe8b681c707dd0cee389833b275e227444d880d100613dc1ac94510712170c8b68589038e29922e1c1a716622a7c0d794f119a116268b68203168513de6358b1d200a2a5a19dcb4b19b6401455b417d85021a2ca3840df89ee037c0be80df09ee34d463f8397115a168c9d7889b2682170c2c4833a8b87170ca328d248b872ac40728d368b1326cc84d44f781be156c2c38d35072e08843aa85890a8a1f544cc85ff0b7e13dc2e1833d07061b4a2c4c2211325037e3898d3518fe037c2c48d6f19a622b43958eff0b46169c44e8ccf13b633422c4c1c11a5224cc77f83ef1a4a16242ed920e8b13168c2eb85a725ce418c69340df98fe156c69a8d2b199a037c3a985cd06b20704608839f02ce086c1f785450bf6168c23b9309241e26a49e480f504be24e21f7c359267a22b49a189e32486227445284b5101a208499d83a5078a0bfc4b941418ff6434a06fc75307de050466685cd06b226c44d68d2f155a181406f85450b1211dc0b8920e8b13168c49b40df81ca0d64389933d115a4d0c4f180df113a12d434d82090b124f9a0a0c3b30281264e4c988ac8283086c0a081eb034e51444078813113e22e49d793bd0a8a53da4d9c57b07aa15024d7d16d115a07fc4c949a5876a2f424c9c5a310c9263e15688b48c4316c427e8620930b055c2d884768c4347b431093c883af075c205497381ea22aa4b4c757044200522adc55b1a65255e30980ac842b0d643869343267a45b444e889b114a22b40fb880d1006) (q (ReplayFast.packedGroup 6 0x195c614461181be3e4c0c4842f0cba309a217c189019630b2214c6790cae55120c4c61101be10a40c486570cba362420985a51112127c12a93d9127240d20c4c42f0c22032c06f871316b236543298d8d08262224a1b849f03124f6449c442988523e4c06f45bf8eae3cba214c4290cba1c449138d4f085219743889227085e184406f80250a8a25cc2348a490e4a103402a8087265a00e42858fab0b4616fc071828d0c921a2c9cf8d91265e1fe2388c42f0c22284406f451799c636441aa868f18263ec41e783211166095415288070ec910a621786110196037c389842916b216740c48d770a8a1aac28385158b763eaa0c4c189158910a6389950909da1c446c68d9b1ad20d543028da30a2e146c28a84288a2f47b428b84768e2327a46cd89ed1b1a33a488b86c9937a368a276c757044a13b2355d4831ad119e65bb865316e5184606f84e5085f032c06f861113523e4c21746119352195c4f845db8abe13843ab85c71f5617ac1f595310fe619221f6c72507d910be32e858887db00941f6932d081a105401c815d085d171e37986fd25a50f6699f865d13c9032e06580df0b8e0f642738c830686105c36a92131c210f6606f85c70196139c05c83b506860f6436a45d98ca631622e7cc070ca630222e3c0cb0686037c2e384e70daa55bc39f85cf120609bc470929e8b9f037ca04912b0b8f032c06f808907260d0cab784e70e7e1b54345854904aa11bc2a293430c21152652582a487b30d0c17d82f704ce49221e4c4e71d39060601283d88197037c1e481810196139c2d2841312aa095423982770a92151423445498e261cac44e8879206a19e20c0c3c90196037c0c084f10ea6009c4dd84c112b10f6613b871083030f240c080df09ce104c2a484692646183c37884e712aa104c39385450aea294490986d51ed61a2c1ec8c328a93022423543c9819615241e48a0716820f262e380cb01be55a460d83bb0b9e139c9d788a51042227440693430d161b5419083c9078a26d21e4d3430d161b5419093af114a208445680cb01be194c2ed85d903fe0f2467245d9a9be176435545db936634122ecc5d90bb51aaea6f8321245e0f245d345dba57a48ec1058ba68b9f2b043298abe8b8f037c1cb808909ce471c06593af2686229434588210daa0c841e289f88303032c5018180877b4a0c24f41818196037c0c083bd0a9336643298d90877b037c0658181077a151460d957d2416152436443bd8196037c1de81811b32194cabd8de88a93194c6bf43bd81be139c60d83bc8303139c2d284130302127a1dec0c52af9060602c8a3680771c1c01d40cb877a037c01285c70a8a032c27889c28197171c1de80df0e4e032c273839316a1032e06f83bd0b8e1ca40e0872709ce50240658c35147d032e3938c350196060452a85cf0a9236042ed8c248d5333d463e88ed1555171e06f85c70ea600944ec8ab71ed1171e1de80df0e4e171c4e0935b09ce0e4c3558ad70aea1aa4393857523b52b5e012872524fe4cb407193bf015e02ac2068c63007127062e383bd01be1c9c1c993430d162d5c2ba8ad68d531aa427386ab004a27042374ad789ce476a2e3c7271836037c389872b113a226c45287fb100620842e38ced078a0c845ae82812a420954a4e45c78b8e037c1de8c1b187a139c36a88ad0b462b5c01294850c92492c145846b081a105401c4c3d89ce1c9c61ad509073d30ce283948524ed306ea0480de93871aac4e186a923b530561d98393173e0dfc0a181250a7d2e7e380836128d92d76966931917f92d5e392932d0c920a4c1d98025061a0aac014837e96a30ecc0128545046611a4237872500aa103499686cf00524fb21dec0df004a0ef44ec8e59156f1aa419b43bd94022adcabe91eb01be139c3558727004a03142a283bd046611bc93f89c0877b0e4c1de4ab7871e0ef2470c35f11c10ef606f8f93077a30c4586859f184a26de4ec89df0d1615149a143bd81be502455b88f116ba2d4c5ab8b0316660d54302825d222e4f243b78791077a0f3c37383230a2a1a6408e89b6956f037ca04859f0e260d5455b90cb206a1fe42a288030d92277c6c08bbd1b0e4f243028ae1298e20fc2908d60956f167c55b8b510a8a1b244ef825d17792d463898b37039e45b255bcba304ba338a49cc54508e11b264ef8588883318bc20c871084f30ec4481826f0686390417d82a50726013a06fc2790d92305436480df12720b7c17686c984f2198c32d8d9512720b7c49c8279156e196c33086c91b112c8e1398aae956f09e432d89f193e235fa49ccb5112722adc13c8a0718292ade49c8bb118fe2c8c697493996a209e4331865b156e15144ef8d948bb70ab41aa933b109a203c4068325069e201c40c892f28e60e241e385db12712d465a88b9f04f2037c60acd2d0cae34c206fc727010a037a5cfc2ed16a309e432d9325156f196c13c8d93156e2c8c6484ad9a4724c624dacba51a1e22fc639497f92fe22c21f7c5531a8d0c7e386874684f326d403c89b5124209e45d88c1115b209548658b511a5d09e64da8921063e198c6cd8bc513da27a44da8c2d182a33a45cf85cd15b209541358279219640d41f787fb0ab220646d1879127920f3c1e38325064607dc34c8dee973f360c2a98b9e982b0c7c3318c2d136a41c412a90350ab20e5c56243ef8b3e) (ReplayFast.packedGroup 6 0x91a5abc31106a124b638c8747125a22ca5a8cd511aba194c6a44b419b46398c6cf4b399b421a3c6d24b378d46009a599d5591b412c3606586411f62384a161c68705861a02555cda51b421c648348d9c8f372aac3cd44c58902131256dc65115f92b5e3ac83e495a70f940654a4b9496198c3308aea95874c34823844725fd2aee0708aba95631b3c1f98ab0956f53b435194e68b8b2a9457680c515dd110697b904708824bfa1e5c5c507964c42361d233247e1b0c91d4ab38eb21d0a558c6ff152e1b3a555cdd90cae19746ff4a9f92821922245c48b2afd091e30c8a19048e1ae254bc4850d0d209e09288270e4a1424186c0df06192a1e274846e94db032c0514a6b97b2197c5f44a47948e32e2531d541093d29664b48bcb287a50ea228cb750b3a373a21dca590876110422892fc94b34bd481f844725e12956533855916b5142639a86130a1104a639281288a133adc284803880cf019c5354a518b7617f2527c0af09f1293665b8e0915d603946da443ba08210ec8224a4b95fa197c576452395a62b6c2d88afe848309042914a4996022ad251fc57708b108be117901d0c6e409a51bc70f0d0d28ce3aa83e4800b001434142c3862e0b0a50cc6830d0a02740364a1180be2aca117c639045d152e0658d9c8483152c508423f848208fa508cd4d1ab5283e1568bc6937f26fc5ad423f9b5e37d42d8823e848336a4120823e806b017c3d08035028d148e2918d56940f35dc2ce8b5893f347c4586407b80f62cca4f6caaf01a60c2c7f549e5890606dc01c49c3955e105c9b88c83048621d4a428fe693832a842ab8ce0934752944d1892e937b30442a68c20936b31fc2a68c889367167c6b0426184c22c5a0acc1590711266e19b86d692b31d4c3ee49558e6e2a1a49cc1cf273d241e9b8870f190509e64448278858f0b1c56248e792f2531a20cc6f5173d09ee13d841891a71c2452648cd839e133a3f9c7f3201e28cc68148998ea6283a376c3ad14c51336376899a805f00bc266485789d6127a429c73b05f6214c17c41118e2e0442421c11d2a2114ae38f852a83f707ec42b44cd804213323c3c0250f0d1eb63d68bc68fe72ce4536820b16d11eb65d8855317791ca605889068e23080c1e342cb85f60b2c17c46c981a62abc165c3330595184694f86488c1f287c2edc2970fb5145e275927511a5145605a80628a171c2425c93f30b5d10c62068415086112962ac8ac488d334d42a68d6c886b15142ff8232885f47bc6a982ad07bb322c2cd8c8c87b3359c0ab8ac283cf24642354189949e1eb20aed49920d1037e146888d24ed032e1ec815d0cae197406580df07ba062421a8d88831310bc1ec871302ba197406f8c271b16062404483970a2d06261ec815d0cba362c32b8d89085e309c065818907ba1c4c06f8973094a338c6c88c130d1e0c8419383cf03ce2efa1eec3d902ba19741ee8d8a885f0f640ae865d0196037c21784690bb610d621a941488071854206850d080511a621785db072615141ec871302ba197406f802512e61c942348d8b1b224cb41c78c1519c609bc6098327177d11a64b987250a8a0094272846920aa2d4c206932d0b3a00e46b8850b0a29176e0ae83d90cba0e3c2ed8d0f113238122edc65d07bb0f746c8442f87b255740ae43dd8d1e4d0a1ecc0df1f26037c1ec808902ba195c36483dd0826151423643d98d92037c065815d0cae0f6455883dd8b4a095481a8c2887b3037c7c980df152e037c3648189004a104c44489590c520f7437e86f10c1e0f642af893923d10f6636481890e0e037c20986290dee29942d282550e26057432b8a19206a30ac5c88c09286a317a0ecc3d907da55620aec0df019610bc394815d2ab210d406585db0c221c440ae87130e56076444e81ff0ff630b46748d8d11ce4f7a308c42f0e22086406f80cb0e520574aac81d9086b0fb41ec41d981961c440ae85db0e261cac44e87fb185a363459b90d3026642a45e2415d81be10bc3888729019600943088545267e104c31483dd0dfa1bfc09d815d1446210c09881d90869184606f871301961cac44e8889101a1842388c711085d1ca6394842e8bb70e4c217c42f01961fcc4aa8a611b1a360c3298d952602176c6168d4f206a445c0998255178a2abc1da80b901a642a419f830b068207bca4788cc8bb729842ed872516ae30cc34585a30506368a2edca61158a4cf444d88030bb635a24aac7f3085e032c06f87131b1a194c6ca89b30abe1c946d189b5185a2b845e2895509ca02e464194271db213047ec49b58e4a4cb46d18d9b004a2d5c60a868b04de22d45e282ad192926ce0658d69158a368c0728c948bb723b464a44a5804a157c3ab83af272e176c19c84a492ab16ec61947f381961fcc53080df0d9230b452c9034927306dca7847f38d921c9c1cf842f153e037a3b2c157298d10be21781890d93037c33cc2770b4917de6da86531b6d10be33c80cb01be26a42728757085e26a42a286ab0bee2d642dd8a16885f032c4d486790eae06246cd8b590b3a4cf46bb889d026e2034217467981961c4c3b287f30e562274406867901960b346cd89ed13d21b223f9c5450d562d645628d8d1b46080c2ce8653241e35dc6ca85a322cd1d960658ce88e53037c2b684e5273919e606586119b3610be5e288bf192906260c48611085e)))) (q (q (ReplayFast.packedGroup 6 0xd841af83f311fa10ec01c808381061452031c063006a09bc01683b106fe1bd49538701071e0eec3d286130e6a0e541c98709029a053c2ba864d02520a6c218846a829f0534031803507620e3c1ca87090abe2b5a0a6c06304de00d40948297053633240dc412980c609bc01683b106e102ae30987970d05018e094854505821abc34583950c26018c8d080ad137e4d0c2154063806a04a41ca8393005a018c2ba814d0f4a184c2a282c10d5a1abc345838f01560a94140884f015a26fc38993430e560724512889a829b4f642328294815713945ab936700e602ac24d8ab1090e0dfc2e5891e80c7184c392932d0c960b0c149829b029a1054235849100c505363d2870915621422094c2c10d5e0e3c1dd802d0c261cd4318803508720e4c1ca83f30f4a0c34123812905420a748d080ad029e4a548ac92d9208e4afc01f814d24a1091e309828b05360b0c236848f08dd04a601a802d05821abc1c7812909ca2be49ec8463143104a639a861307e61e94186838f072a0e4c82a86cf06fe1cfc12380870251091e152936700e610d424d8487048d0c361c987090e4a2e7c75b932d0c9616a401c829b082a332403142c18c26539c3414247854a53749b381630bfe535412342498492094c291404ba5f2412c989930f00963b9a129c6c302ea27ba0a3cfbd22ae45748a88043095100b6016837906ea0dec3098035072a0e3c38483e50f4a1d64272848500520a2c12982c107d204a405793930936121c7f14129804a2a7a016c393006a04a40418147005a0a6c0438a9e829f1aac4df4129872a053c1c78379006a1c2439a812885f3213464e414f86f20dec3098735006a0e541c9870905f2017c50881470e4a00b40a78729081e0af42378575025e179407189410989053e1c988310e121cd43098a110e4a1c2c379851f072a0de41ba837b071e0b0c0a78481054a0f9419094db17961d642e586830b1a1a2c2a289bf0e56226c452880310424d0c1e286a885f311ac01a412989ca2aca01ac395001a26e41c9803505420a6c09483b305f20c341b8c6e306fd0be61d9804f05f207c41bf88fd043e250429d42f9809e0144461813d01164efc0178c1a825300d4150838f072a0e4c151829b0252032c5b482f8861b014404590db0c9104a6027812903730ec417d4129809e04a419d83bb14c61f5496c90dd24e6293416a8a6a806b1c2401a83b3061a09bc0dc837f0e021bec37a89ed061a09bc01a83b303720dfc37a88fd254e2434557430d83720dc401a83b313720e4c1ca838f0e120eec19d8caf08820c34228850a861b1c244dc803507660dc40dc848b071e0e541dd8caf08820cec47e83930e021bd41b085330aee1524367830d130515263c693e08a67106454e448b86e206e401a83b30c260fcc21d93f3083511463928a3e83730dc401a8393072a0e3c384837b06ea050c09e87a1005e209c2bb87d5077606e419d4441892a4d7c0f8443b86c20d7c37f83b311fa0b0c2438c3c87d3184c14583e886e30e3c1ca83bb18660cea17cca491ab22d2466c8d5d1aaa1a3c45441918a6e05ac076414f8c261cd442781910d0500d659889b907260e541c7814f05f200d46998a4b0882123c1dd81b9133e15da0dcd047089a4bfa01ac14f006a06e413783b106fe152414b86e28373053c01a838f07760e541c98b311a6632bc38483710aee1c9421d8a45148e29ac15689bf0a0e14cc0dc8935228510ee4e28aff0e3229fa1b8c38f072a0e4c69983bb1586110452541b9995e24d453582ad1889053e01a838f07760e545988caf13721c24309814f05f212542478687054e0dc413783b105f60dfc9af832106c206e48528b2d109a2cfa1b8c6130586044c01742f9871e0eec1ca8b31186634ca0a7c613071e0e545988d33077610ec38086f506be0d841b8837314aa1e9461982f90d9e122c0a7845085f3008c02d886105f20bec14b87e094ab0b0c24389be88771c241ca8393071e2cc469989b908b210ec2bb444194aa36946758d9d0e32080c59c9424829f197c6d04035872a2cc41c78393137234cc1dd80350882053ca7889be949b198c3308a4c96630e5459844418aee1f542204af9854a00443244a63825215da4cfc1a9137d10ee1dd833b195e1c9421d85af003e267c4df49c595f22bf43478afe93730e4c1ca838f186a26e402789c5076654540f849c58776013c02888c30116035c5318759241926e61c78395072608b419d83bb124a15ec91e87f3138a26e2622d1ab02d640aa4e2ca4b0cc619844e28de4987b0ecc558805b294126e632f89b8986b0e541c7875907261c2419d8c3507660f945b4c0cb16d130d6492857b0676292c1dd822d0882411c91e803502ea45624cdc30f133530ce619903f089a4bc2619c457087e4102612c0551ba645f40454c1ba502126a60ac2290bfd026e30d809a9827032c5f680cb1c2e22fc6654bcba9ba0d425d3c70f09352a763ea8ac28227184c08991a10d0d286688691ea8797406c24e424787760f2a04dc06d048e026c50c48a1810e2502242c40d090a228253fcaf9153a2bb457f898f14fd1aae355865d12e5209e018882696ef4c0c226904a941f36745078c9696832d0475e8ec28d9309bc3644b699b42197c6c74b5d8c7218dc9484b59a5fe11149864a978c320fce1f98a96848f0acc036867b01b2) (q (ReplayFast.packedGroup 6 0xec41a1890305f60a9c05c80cb02f9049e07280d7072a019c0658393024e04a410583c7102e4d04a32881b100e206440681c10e320d64973920f26764b344a48fb10712069c75785a302a606d43dc93c724a21a5c6ed909b1b7504a61ca839300ce032c56341278196167c5be8a6f1612082c40588be81cb0e5403380cb192d035e1c783950456019e01680d712060a9c1668395071e1af41c9806701ca37dc6588a291a122b8c516871926760d64426880f1026203440388b910324b341c493ab1f620f1c1848155096a049a072c067005a035c48182a7071e0e4c072812919662b9438981b911e504a61c78393005a035c48182a700ce039416686bd0e1a04a4646813703734cec1ac880f101a201c40c838902e20f1a09bc5450e1a2b7499d8359101e204c40388b90ca64b341c493bd1f62044456f828102a2168c3458839159904a64569343275e229441083c5060623cc4b78971164103966818d0b18e22a8c38680e506b24cec678880f1026227c40388b90e56194c1c48387277a1d1c2a2813702a20a042d1894480cf0e54033802d01ae240c153834304de06e41c7839303f604a20e4cccb03922bfa0fdc0b913f605f60be81c984162bdc1e3417d94de2bdc31f41299a4631ec38c933b102622e44a487490e8e012c67f406781ae00b4481834304de06e41ca838f07260a9c1a180b900ce155c2a9833b09ce1b5434587131382299c4fa8ac880cf04a4033820522d9019e4569343275e168c34588a514d220841e3820b040e019a094c17d025231f42ef83a282fb22b49a193af0b46169c345889d14d2203499d8c6e828f1a8c09ec61320b9046e08d81fa81af035c0168735072a0e3c1c9920d0d1204f40a389250466139ca7e814f23a1051e1c78395072604f401683bb01ae1cd49068689028e474427394fd087219b435e857d090e05f49869307094611ec411884109aa03cc07c904705464b620bec4e7090e126c2ba80af0b81053e24392530b81051e016838f072a04f455b83930676051c32a8af31a32384c6f5820b0e32166c9079425009637520a3cdfd15da382c6898de719721c741058359284a18e4178413d805a0e4c55b9569027a00b41c78ab70726051c27387130e5622944108653029e0f141e383210daa1a2c9a18af5041637b20a7c7130e5622744068d0518ea166c99d945119f6053615381a70cc9051e09e8395139504f6016838f0e260e4c1ca813d09ce505439585c511364d040a3916d018a082c6f441479a06345445693431292168c3458a6919f104f6016838f156e0e4c1ca833b13fe196c5028dff12662b9a09bcd05154e190c68d40d7872a028c1c78137072600b409e84e70e6a1c4c8f584870a62035c9f881830d161f440d395690e564d0c44e88a5040a203441083c728a231f209ec39501460e4c1ca8925071e0e5419d83930cc208b41dd87f30af648f209bcab70059018e94e8898805b0e4c1ca838f005a09dc09b80cb00c6385457e8d211c321c64663813d0c823ec4a1288b11172080c406882116fe22fc1d9954917d104f666387190c1601e45f488bf101e204c40388b911da4b347d8817d1b79018e01682770b4a0e3c1ca8137005a09dc0a6813d04f6018a09ec38f005a09dc1ca8137027a053413d80cb028e072425688b910420f141938659176905361ca8137019636941c78395026e032c09e83930456053425688b9104219640a7422b819633aa0a3c0cb1a3e051c34789268393032c586930517bd05360658b0d25f605320a7cab50e222d220a6caf30e222de209ec921005904de255802c81bf49fc243882e805b00b41c78395026e09bc06f8d971b4a0ec46d084ad116222e44068821029a552409e414d8ca2344a09ec651197104de1ca802d071e037c3cd8d971b4212b445c88210ca22f649638d1281bf0e5401680de82530d6463e40df81be197459940df93262cca025c5a3006b1a2c534402d806a00b409e80df009609bc36480d309ca320c14588db0c91012e1ca838f01be04f41c983bb00961c243ac857504663d5c9a740df827a09bc01680df099a176c37140df872604f413783b106fe0e5401a802d14da238402f839507260ec413788e1019613943ed82cb05460a5c199805708d619242ad84930d6e1ad44df405f943e1842025c13d076209bc0168725265a017c1bf804b004a04a202fc72507261c041b086e301be0aaa025c035005a04f413783b10096157c3078395071e1d6439283930c96192437e94770a8604dca21404b8e4a4cb41c9804b083247e41bf842700bd051e0658d1f175a22fc63d41438526192209ec395005a032c55588b1101a36745e388bf192d04a61c9870906ea050c09e88270051018e0658bed1996386469194b10455017e392853f08da017c092404b91b21504a05905d0986171a016c035071e00b403183b311fa012c137837f07761c0437a92a704de184c55780d3017210c414b87e10939012e031839507261c24094826906e600b41d988fd04ea14240a685750b9a151414e82a10c261cd401a8439071e0fcc16184e507ca16a424385f30bca07c40f59347015e124c0d3870312821c2c34182a70776051c025814f049236820a7c72b113a20341d38a9904a632520a6c7090252018c1d982a1071e00d41ca83e51caa1d62094c03500c600b430983b306fe) (ReplayFast.packedGroup 6 0x1d5c11092010d5619744568392843b0e5c06580250162187c20c80b91c960ebc10e8ed288330e5c20c80cb0cc2194ca0481ab122e2ecc88b8c1888330e5c32e8a61068f1974616865d222e2f12198c0e10902094424084bd092d0b960908dc8843b087405c833f1c96105c15e80e309023efc64184db0ee60b948e5431d80420b2a18ace4710c639c217cc75527210bbe3778ea0827f04fc9f0427b890e4e0c4a0882e84c3047c9c7422b817208841d783971da6392a10ac3c1062a0c74341420d89d60d2c22a943d12d1070e497883d294904f6133822a81d31d541d68450816300b405840d781d2346a058c0b10cba032c09e80d70386197450b41c38c2632540a38da281af02c4062c6530cba3652058c6610c3e2c0413d80cb09ce02c4351861329da2cdc36a9383054e0c8417c8cf6816309ec330861f1602032c09e80d70ca606bc05880c5041a08546eb81c31bd90856329859d24163712106cca10b3632b2062c4e713be15142b68d4f018a0fc2058c65313e202c422041af8ca6339209ec0d706aa1c4c330861f1602197413d80cb027a10a45c08b2b167a184c0a38b65035e18845af41af8ca608542a2865d0a260fb457082c70f7d051e0728347270504f6329865d0cda139c09e81af041a1a8ca7681470daa0a9c1908b35109a2cbc4f19308841b2dec5b18b29167608345b541af8ca62cdc5aa413d8ca6121ca9d8b5481af09ec32e86610ca6187c58082ef019606bc13080cb0cc2187c58081af0ca6139c06b833108321a8ca76813d0daa0a9c4158321109a4c245fe44198b3a3102198cc031809035e330861f1602194c06589df01ae2cdc2a2868b2686317a0d7c6530cba121c198946b035e319c741834790261a2c20c4331890e54ec61442ef81962c5c58a8147166e2c6c5878eff162106be5fc80e5035e5142025cfb100964eaa058d27509d61d4c2438451093602c4177830f0dad09ee016865d0cc2032c13d861f068e2c044d683ad059a1cd41e185cd0eae13b4272874302920b1c744833f1cfe03e419894c909b10d1e3aa83471ed22c0213dc27b0cba26a4a04866105d910ae8658b8684f7198430f8b0109da09ec21580cb0cba187c2208f8918ce1aac1c9427b8cc2187c58084ed0ca6197413d9409140d09ee06584411f12121c16386ab04f6060c5158e8288a3121caa186e927061a9c18784ef1e79110624385ee816f02dc20a910c85231d4c84886a3052110ee1a58e5888634d044018110884f30dc77f8c48883322e47d843f38d16552a1f4c02d18bd0e56329865d2ae2445c5ee4393a22e2faa1bfc72716a219844f5437986b21eaa1bbc75714810dce016952086e301a44214361805a4d621afc4eb11950c363ab8b9a80df28c4037430581c22852160c80d0815046e25a811a855702cca72427d8982134a13dcdb7197e258c62d427982661ff213bc4bd09863e020d7c1af188509d62439383105e130c0c1426f90ba1f7a134c3050f99094e2528d3084931d4caa1424789e21232115c2bf081d081e42588c6840b121c83341fb9116032a0e4c6c105ad06e620d8626836b30941524181a1fe4d4a092c039024a047c29e417d9faa447c7fb816b2301053639c80ca826f0abc8974129898620ba093cb030b3a2eea072d451029a4cea06bc7270cc2035a033c9f71afd01369808d82805b019c026802d124209e2033c02d009a09dc39c862b0dfe24840728a0300cd039613e818080cf0e3c1ca804d04ee1ce4065862f07760e4c33c89251a6615ec97f8b59089a374c823404d80ce0e3c1dd802d072a04a40268955024e26fa026c12901ca00b4033838f07760e540268e0b024e0e541c98aff1706080c09b880b182504de1c9839515fe2e0c665802d156e384c38e860304060f1c9738819034e06bc3498de109f63d52026c067071e0eec016804d024f1d4c4698caf09d60a8c36c404d826e03941ca8129005a019c2e6838f077601340be81b516fa242c4878b09024e2dd20dac203078e20644068a0f267505f65968203163e40da026c3950e1205f40268b0908660ddc1bc8359036a07fc43285a3275611dc45888b902d22034410843d226506d638c92e7241e50942c185a30d1629a45b3404d86b21c642e68203078e4b9c907942505e2206440d8eaf035e12d44068807267623b42dc8859278e01320becb2d0406483c81b85a30d1616745348ca6826f0e4c1ca8ac7025300b4033875301961cd4097802d00ce032c39a88d301ca0e4c55b8129026e05f46c881b50ca62dea0dac20322da4b9c3298551034e06bc6dc94f11bad05f6577865315e904de6608653197504a6016806701ca032c39a87091eda13ac2468545135d0396072838f072a33aa072c38f19da0e3c1c9802d00ce032c39a8c6d072a234c55080e528a2069c99d82a70cca01ea072c70d101e204c44f88b90e561d1c2ac868b01af009c19d4067872a019c065802d0726035c0728df703920a9c48194b081cb035c1ca8067019600b41c980e51be232c45148de715c628b438c8359024e2f4c48182a72676213445a880f1022204c406869b0d32201c43588b9103249641c48efb27560f1c0aa85811579049e1ac8719117e0ab440788111026213445a880710d622e419283230d3249641c48efb275605542c093e681cb035c1ca8067005a0e4c072812704de))) (q (ReplayFast.packedGroup 6 0x62632f865918a5054662a81511a6104e6149862f005a0a4c39c8c2b073a0a5c14d802f051e0c6406a80e1063606443a6874f0e6213e409c8189042d0646149802f051e0c6c14b86d3005a064210bcc6718b634c434b8b76832330a46168659182105ae14985a482a3197c32a8c5a826f085c62b4081805a020462f8293029a1762040c02d0e4e005414b829b05260534ab8839f0b9e04dc629866101623064040920b189504de016814d2ae2194c32d8c171cb20f24213407fa59a2fca00ac293002a0e4c0a6853c802b0a4c14d8297072e0e640168541049a00541f3807f0b4a3da429f40ed83220abc09b407f805a30749708532802b2e545498e41078601fc0a8816b02de03b402b8015042e315c39c82b30a4505ae9198e41245e2e54167921a82a305440be823102de05ac88c832b223908c60a8817d08b605a47fa82cf1fe101fe5ca8a931c82150c29b807f051e151c2a4817d1f9e0b3c7e9407f972a317438e828100422fec1ac838b100a21e400a8c65042e110c62b8739185500563aa8231002a01fa2a4ca930636151c0be85490d82289c6324549a31e05d4882454781aa0f54a1f801f1ea602ea29bce410a6e0f540f490a51631150e5ca8e410a8651dc29b454398ba150c00a875518ca085c32c8c570b4a30722a1c05724f2051406a95608a83390414b82931bf114fe10b853c849b0c6412682930c5600b41cc8c5d0e3a0a5c140853d042e14fc1c387751172289c345874718d114fe016821d06b22fea29ec399005a315c016839318a60a5cab8865b0eaa3da460b453b86b22fca299c02d0a660e4c0a68a1b18a514ce0168c6518ba3074a7f865518ad14b63938393073d148e825813b81961902089c88b00f2104452d813b03e2124c089451f855a14567d2892e8a17055c92c8477100e168c40d89da8a131c641c39499275513b61598e7289ab0ab440a892e899b184c76d415d8e3205741c344c59042200440989a289572d845c188af167d09163818245025a21d2121c1f103da0484a8b422b848600b413f412f825e08aa254c41301090c161448305234112961dd81b0892f09743f641798eae3c7a0bbd4d502f2125c4b081771f99125e0bc85691f65123622e84452081122e1018886890b449c800816b231111ee25e86b888db0cfc59144638986193a22ac8570019114624794e086db4e841b64441897a20ba214c13d26e110664bf8746877b139420983bc882b1cd453243eda48a5314208803887d3183400243958c1a52ba18ac48306290cc63069382862b1434a618be30b210b963588bbc855f000c15782d5228104fe309813e8307105c05c8aaf1f7e090c0f7827113c9037e2de847f0305026e06f809b0385094620a80b5221908fe54b83af090e008405a82c3221a126c37e82f9018a3a5479440df81be026e7aa81b70135085e632865118b907668868331149e4e220e1cf29270602b49bb801a83734e0c79486a50d4e4ddc29641a59e52121c094413f9282191a018c2bf00dd007600e8031037101ce10d882c8023004430f807309ce2b2a039c073002202c40658343082e320c33e86d480e7004403984e7062901ce00880cb016201cc3a992750ca6277c4ec94fd0da2151434586a51146168c1418be1222e0fa204ec21f0139035e036938280e70e4c393802d00e60e7a062c41b0f424f82039c0730a8a00b400880cb01621c9c01286610ca653f406287ad0a8e4c5498e814f15c2238a062c089238e01ca057c7fb101a070a039c011019602c40578217004a53f4039409d8e7e079424d809d0902266a039c72d090201ca057c61f15964e741c9801101961c4c39588a5104202bc39f8f250ac61a2c190865326860f1406b40af8022032ca7e80b10112066c0f880af004a11ac2498073861e0942008c0b100e60044065861f018a0fb45fb802d26e2320c2408395027b02e41da90a905ca07b2062c0110726032c5fb80b100e602e41da82cd005a08fc30f821b027e42a4099813b00da04f42728b010a9a03147c49266818b51d44de87bf136901ce008831509ca0c5400880cb17ee01cc11f85450c3e1aac062861320ba228423740738c3e00441f6861f159602c40658011047e151410d85ff0e7e481c7a8813f03b200b430f8089034a01cc1a3943709261062039c23f0a8a00441c980cb0162086c2ff873f027e12149038f5103b202240d2803900da50dc0398419a78607b2039c07309260a941458128834b04ec4a581a4847f00b4008839301961c9c5fb839f016208fc05c83b50022032c30f821b027e42a40f6812100da04f41f6c4e5159504f61da9371027a241a1cac4d3121a0af420b434784fe090c76843158c3e2b2a0ecc4870b7a126c05780e314261bf403681b71ea904a609486808023187c3308b010cba00440ec8a6080231c9c1c9802d073e187c39380b10726032c39a8661160202240b3801101720b340e08419062a10a2008c65d0022298411fc02d068d004630f8661160219740ec861f0e4e0e4c065802d0cc22c041ca8613047e121c9c180ad0226213c1b980730022126a11fc02d0c3e1984580839507da197411f88ad26b510a63ac934e883306843ce4393805a0872037d48500dd04be05c8757025e08844b6421d8162087411580b1043a083432e8c2d043a02c4330861f160213947d185a3072e) (q (ReplayFast.packedGroup 6 0x39402fcbc326c22f22022c7210e6e1c14474907107da182c8858255036e143ca4281230ede165c0ff93ac806306dc2878f54803f00d400e88c90062007c00c83b50e6e1c1413680b900be01bc3468c8308fe24345578267008a270c30e81b70b9207bc391812280df006446484db09d2243420b8aaf057601bc228840d036e0112037caaf04e222ec13683b50e6e1c147df81830906100402281b702461c8c083405f803202e4464801f076a1c1402f806f17c6521404d83cb062a0114394409b817209b41da8737091e1644379870122e20c742d7406f84da0ed49b88c830eee0fe423f804501a62abc394852480bf006413688c9003e1cdc382850724fe1c8c4868417155e093c7f5827101aa13e49b88777120d00c6390801f0062287c325861700bd00c6464801f005a0064018948500de560c477406f8032007c018948511921c84382809b00de09c42e1406f81a60062018c03100de026e133924080df2324390870500de185404d81b70072011405982f50666223405bc2970c91026e37e8597055e105a037c3b50e6e1c0c4638479016609c452f8f4508960bd4155879e80631c8401683b50e6e1c1437f803106c606dc09180ce80631c84996401f80321c14a4488c901361c8430992a7006202b401683b50e6e0af415f806f118e09c400f406f86c604b496281230e5a4b2200fc3b5003e02cc1b182fb0e06146423c81ec8063026c30988c9003201bc018834104f5026e00c809b016e00c4037c27104ce01ba018c3b505f60bcc0598030816f232400c8341016e1bf42438a6904f612f464140b78b221224486409b80320ed405c8487221a320c09484bb0dfa026c05b8f910c32031201ad1ef1fbe0f741c682310031007638280190e9a007401a88ff0e6e0f7400c88ff0e6e0b941c6c02d1d750b9600c88ff0e6e08c47ef4035aa8647ba00ec01d0d1600d400c83b507662e241728bbf17920cde8f78fb105da22c44598bc3101a21e4302946928a22024a0142e5803a1a2c00c83b507662e248f78ba30e9a1c1492282e506421b641038255079e2f22103d4c50c5e18ac24786fd0dfe1bc42cb83ff036e081a172c3c5102e4d04051cfb11791007601a8019076a0ecc5c491ef174600745df90bf256e0c843c883c504aa2064317862b101a123c37e892b28a100d600c83b517310076460861f003a3c9495b84df066d006601a85890162028c00c868b074a26a41c681b305c90e3601a85890162028c1d289a923d61cdc81c80190d1628041d8957d071a012c70092b706420f1440c880d117e56021d8c3a51352426400c43a580321a2c50091eb0d221a3c4f882fd1c0100668f58737006a162405880a3003255f450084151c023fbc172958107171c644c74019806a162420a8e010c0a28047d888b111660e3440682e5084e0ec400c875d2b020e2c1aa9403074a069c1dc442794023ec41c682e50e3200d42c484151c0222d4153802d0eba0f3c94d825520d9105650091eb05da56021c6c8b10ff600d42c490d307190bb638c8747040b22c440680e4806b280438c91eb0e6e0bb401a80a31fde0b94ac082050e8e22c4406933b28a222fc15381a70cca3802102c2ed23d6280434583311c021a3c7c289a8806b0bb48f58737006a26a43aa8f1f029a0814065403594021c648f58415275641a43a385a3006a380220ac8b10ff600b43ae83dba1960cae12a814c85db28048f582ed0146032c30681472b010bb6abe82ed0e7e00b419583b685db00b43ae8a0123d61cdc81c89a907b627c434883cf04aa169432c82ec87b701e483882e504aa0f26193879087731c7c8f584fb0dbe13fc2808f550b2e3804239867310f621fc1a788071042204c1aa91eb0afa0eb4abe9581219651449cf88370ebe0f1c12f82590ed20f6a1c6c02d0eb90e2e4d98b4c859747bc8e78fdf23c23aea163caad168604d46084241859609b4383802d00f21f7413988890e7218bc9be838b02920acc1dd82411a620b1c8a9844d088a3ef46e9915684830eec0168149071a45748a986c1048211348a482a31f790e362598659199a304463f8aad07722d0a1c5c7dd073a09cc39c888900f2032c6cb8d330cb23682195c27311120c6400c8a3d0de21ce4136832b073a29b2195c7390ae64e6453641bf890206fc79c43198e0e1d0c165c6f714790abe23f890c851f320c257859084db522405c83b504e609b41654231846204cc49787f90ff650b440c838d081508c605c83b5215207bc0ff85f4842f52141f6420b8172082c40c87fb101a24bc7d694a484170f1c1e281ff06422f4455781a7135505ae1ac88bf101e201c92c41518e0e105209cd22700222822098c7a512810206159831b1c82001203fc6fd0dfe04c200ac015053600b403f813901020e740b58151042e30a4118820b049a0a3a105c20b110e30b2147cc4d0ca23122126c56b1ca908c66038651181505ae0b5807e842f2a3454781898ca22a420a8cc5f18ce194462c413980fe0a5c75a8081805a0204617407f8102005414b8293005a01fc6068c5d183a31a4970917b0e2a319439c808518562c6434b83ab13ea313a03fc297005a04e4614802d0312054410b874d0caa1b4c0168c590e320a043458fb11166201c03f4217850200b460f871911ee1a2c7d888b3100e06469668bee8313062460c8651182d) (ReplayFast.packedGroup 6 0xfb4a4285a327924c2412a8321040e158a041c8bf055a203c426834f0642518c12a82d50b4a18bc8648085092a1d3436c403980ca32540418c8f0062032c00c8c9708220f74a8283b317e2324c64c88c907da4914a6294850072168c2398745279242e464840838032007401883dd00ca325401480cb192e54141d98bf118da434c3fc87fb2682206464c93ab078e174c646406580ca020c00e802900ca31b41938355014602d41b4825520e2324401d8c98816b00c40328c930ff24d049b08c9881470074014806518da49ec6474065803a0b3401880a3064e2134156842f00ca367a051c359003a00c40148ced00da019a022c02d008900c600e82cd014602d424380310166364430682891f420b0a018c0b51192006401880a307da323a05ac0a326b60f748e7838d0e3200a47ef801d016a0a9c881868b079e0b3c94d40b5814e522a051c029003a0b3400c81c10c3e028c7ef935b07ba1c641ac80b52676514404982a91d5e00b475d82cb21a609743b783250ff24f2437383cf0ba6200c25a858300d222ac47693e6816b0074407834f21a60e32051c01d014602cc072880f069e434c0168c308167121c176868b14d21a142d182a72756500499d40a3803a3264025802d116205045f8409b890e4e0c0d28129105e1bac2ca84bd03be0f92032c01d064e00b41e28819103a205c43c8771268212b4051809b18560ab483486dd00c9028e649868f251e41a4363874b08e61c5c2d185d11986326a04dc3c51032203400e878f0816095412e82ad1b1641c46c94099806a1ce2033c02919cd01160148c0080771c74348929a806b121c18240298052232401d8019003a0b340228a9700622974014803b008a0bf434580350726019c6c84045819600d201dc0190052011401a88c90075011602280290032007416680350196121c01883050ac901b61568064808b00d41c985871b22019c00c8029003a0b340224067805200746478035063e0bb44588d8b101a22fa022c68b168200c404c80d680771d549a68067019500d601a839900bd00d6014873700320ebc01a870700761d4464b403b803200a439b8035007601b46d28da1013601146ce409b803a0ab401a806d1b4a0d5c032406d803200a439b8707075e1d4201ac0350732363a032c68f074610dc40986db117241a201ac0290e6e00641d78e8b00ca01b464b8035003901b6012801900520ebc39b8e8b003a0b34018809900da4e0c3458c9705da369204cc251047d019e17c875510ee070c277814e80cb00a400c8755269a0ffc17c80670372019443b835f029d019e00c83af00521cdc7458da51f0a007464b8d9d0d160e2a01acd9d0c0a0ab41ab825d081610dc40887eb05ae1b046d04029805a00a41cc91d10132019c838803481330e648e880290ca6473ca7f86570099025e33680ca805300a41cc91d0805300b40148035843a473a014c72704aa00b475d8019075e009406588331116013420990350cc6195c49288e30432044a00ec097003200741d780350052121c64188c901d2026425e809b0e7a1ba450982150689026e2438c83075e232404c84bd01d202e488680310e6e026c056882f057e030405183fd071e0d8a051c0e9107609ea04dc6ff0de2186c33d83fd01a5026605c910d0062121c39b938312be1a1437e86ff0dd21bc415e8f55051e0ff417d4035803a006404b846d006a47441c991ce8053007400c809708da00d40148d9107263692014c097006a007404d83930e32367464b8029034e514440988b90e8e41a434591991b4100a601a88c90e6e006404b80b9003a0ebc5e886ed03de04cc04c80a301c20cd43e8841705762abc24182a704aa00a464b8c2f06da4cea051c2b70962320a04dc01d0032025c23680350196363a04cc01d0032164c1f3934c812f00d400e91ef178e2e641c98bbf1792032c022c3310d160bb201ac399003b00740228034810700b45f8406f805a309a022c04519d600b400c83b5185e082c64b405f805a30ba01cc8bb294600e2022c019019601147ef826d0172121c671849b0cba198467484e70675011600c804504da00448e740458196006413680111b22482c0258205195500d600e8bc723de2e645e480350b46032c79486fd028d00d600e8bc70e1a47bc5cc87491162203407280ca803f0d5c38a86970c0e46b4458880d1122529427d819e803b007401a801f008a2f0402f8b99178a039440988b9095a2f2202fc01f003a00d40228bc100322f0c02f8bbf11d20fb40db850f290a165c2d184730e8a2f2202fc01f17862e6400e802d171201bc5e24045803e006401a8b99005a2e241ab801d178a2e8c0228bbf00be025c2438bc300df2f24347833680bf00d400f801d178a00640168b89173201bc0d39451101e204c1a788b9273e04cc04d805f0106026202fc01f003a2f1400c803503b2017a04cc099003200d40db8475003e2e640d39451102622e4390840300720a2c323868b0145026e00c8035005a06dc04c87210e6e1c14a9180b3003e2e8c5cc802d1712069ca28880d10320f14190880f100e0d5c4e78281270e2f2204bc035003e2e8c2ca85a3012e07fc9078bc8812f165c287850d003200b45c4872101361fe49cf813303d2025c05a80b3a65a00e204dc5950b464d049d58bc880df00b45c48b9904aa432c3fc9341285a))))) (q (q (q (ReplayFast.packedGroup 6 0x254069802d101a07541c9808c837720344b28837128d034e069802d113a203441b810b1859034e0858980812b04d444e808d0726203404a8f3312e902560dd809501a600620ddc08d072622744068091037608a449494f312e908a643c809325c6279c1c790b90ff61f9c13a808f01260b6a0ddc89d037600b44068228837702440dd889d101a08fc0168913106e245213ad0cb122508fe13f808d072622744068837049225ac44e87e70126023c16d8255101a20dc046839312ea1af43069071047d09262ce89e10e0e23c45328018847f006404dc757013508a6615883712f5025639a8095047d0756423894c826b09241b2808d026a265c0dc880f04e904d6008808d845227cc046839d119d023613f808d0122023c101813503aa1ef41a7890484ff00b44a3427b9cde432a046c08d11e108a6114899084eb24fc41b895c84e300b44ad426784aa0ea2046c9f3011a0062128c3270075093e20486390f150926016893e811b1c143a7808d131a4d3c04ac095011e024c39b87d90172397c1248e6a811b08a4016874f04ce093c49f8913127a02341288952811b023446b424f873a438412742678ade1584127894684a30244047809305b21f94a1683a6849f233c4e88965106e203c40388ec84933f9c9e2423f9dea1f62114c39913e5087604a808f0f46431210cc1810909085e05c8148842b1c6438f8dc0840f23b40578804840b194432a8d3083d32c9417a41e3805a30820efc1e30cba077a0f1c1e302ae36ca0f1c65703bf055c2fb41d996665574a86403180622bc457381d78cba365a075ceb101f203ac7d341d3876a0f920e8c9c70031070e016839e83730d3c1ed41b78cbe2ab20d2c2df21c229dc540871707562764190868b07324a6c539419f92ce125a0ccc7131eb9013601e804c83130fec20d418583f254aa0c1c777146d05664848d8e829f1c7c0ac414b878e4e9447641478fce440c1539336828b0cac3c8414191da349209fc80d03ad04de390871a825b04b412e832705ba04dc0e9836e826f1fec40c81d1099d04b612e87e90fd60d3c40e88cd06dd04a63aa87dc819f195c32d8d308177438400c4037806e2a4405d8037152200640678a850252197c54641298252006204dc09b04e904a60678a85079a2a3c01b86591521033ea1084e50ad62a3c0678f591519033e01b8188817702ec54940378252006401b80cf152504ae35184cc82532a34085c063003103660ff951a806f032c32e8653152200dc54740bb8cc6195c32e8a85151e3e4c546409d9ffa05a47ed407fa9b218aa031c06310ca13ac04e875300fe42fc8a584c3079a1aea03fc4eb0ea601fc04284a92752169203fc07f20e213ac04e875301b204a44ac94c50175036603f80630ea613ac432809d20e2126c25f89ba80ff018c43285a309d649d404e87530216036424d8857284e0fe42c784bf14a20eac253832100fe0cf421183b701960df485284aa81b313ac3a980d88217018c43284eb013a1c1c3a98249284e03667b786d880ff0bac18c40638ea601fc2f886d9053a018a03fc753126e17ac93a87ba80c70274383875320e2018c817862b0ade17c42f386f70db20ddc03f88f5137501fe031862b0dee1d4c817903921c217c42b78163217e41c404e81e303b601fc06c83ec81af0eec06b8d2481b71c5494d406381b613ac03181a11f85036e2759071013a1d4c4ec80d90f75018e031862f01b6042c254822881b70d2c031c063013a1c1c3a983d307be09242758f1f0dee06c4316849320be3b6206cc0d901b61aea031d0711cb202740428063045102763a984eb0db20d0c09587350e0e0f843a984eb07ca00b404e83b68257183499187070ea60f9443283ab005a0d0c1a5824b10660eda094c10129e9044e2758018820f1d4c00c40e994122f9a073c3110d9604fc35b40e5809e090a06bc48d25fa113482240d38e0e45e202bc057024207740a240cf952a4384544871f07560c844ec868b25360d2c54140c5a8420062060c5cd003100de30980370c5600445464037952a184c351829115163bfc82e8a88804700dc011827e816b55c409b40a39dde518a041c5350255019e06a83111d9101962728018809b262c0738ecc803f047c0288185003d01160cc8daa80730d543db939e806300c4ab58aec8063194c56d402994c2368200fc02d02950076173822a8033019400f805f0072011400e8029117e203440c83c703fe007c156884d0062204c45c804d06420d6400c874d0da61b643458fb107361804314849512da48346184045803e0112026c01f00ca00c4026805f805a30b2018c0310196017a026c02d0e9a00e400e8029055a213419088bf102221ac00f8c2724b64eda014c01f00ca00c406580191aa6366c6158d9d0e6e1d34906401f803e00e40188029003a013403380d119c50136026801f0062032c00e80831aa636746cf8d8b2a0a09743c88b4b079d020e026801f007200c4065801d117e0ab44078813109a0d3c45c832121a6473c6c88d8f2a0a2d1c7d8404d803e00e40328031003a366c0688d8c803f00e40328031003a020c0268da31b36320400f825520e23652041c03900320074018802901063f7c6768067119222fc40988b92756168c10b40838052006400e82cd00620eec38380390196491416480831aa636746cf95051192) (q (ReplayFast.packedGroup 6 0x1c140618d970e3a294c3458109022e159c27941178caa00d2084c7070e0a344c94d8e0a8187294c37480cb1efe0c3a01ac02d018600d205dc717112500d663f8141017600d43908c1100321d3c66690e1273234942b78aad022e34ac0848d3124f634d46088019006a2d0c5d88151131a34ba084c019006a34d48708d250e2e30443a7810904ba0a441a18bb08283304401a8019038231fc1ab90e1073a0b1c6928aad0b320daa05dc0bb1a59045e1e6803482131e3c4e98f9481ef201440c88b1270e49640a783c527563ec418480f50b6a0a2205dcd3518fe03dc0a080bb021634c434884ad011e22c445c802d101a20845c382ab078e09ccaa481c7076a2c2a05dc35901ee050438a80351a56081405d8d25005a0e745c38aad0366055c3458389293246b205dc0bb006903de0a0803518fe03dc0858d2b073a2ab415b860306aa1c54476898502ae20143ba84770ff6203434988b90b6e432c482840b0a0246b412c83070d2e042207bcc7f06aa050438a86311a621a44256808f116222cc3fd880d10f2201c865892f08161d7c1c383890092072c08b8237050e07e400c80f70afa061408487b90c0e407c0e483f50d2503de07b8bb1076a00d4382874f03a613b437c414182820ab4695802d059a00d41ce8aad073209ac5ff4141855a34ac0168035073a2ab40c88fb1116222cc3fd880721a60064870814117dd06460168035055a34ac3288d310e9a1c5434586390da60c841e2881910361fec40390d303210ab638a810b1a621a44a14810b1a620ab43ba88b909590ab601a82ab055a2ab415782b781763492157c35524b10ab61ce8034855700d4016839917fd09de25684c5117109ae01a8bb10032097487086e702ae34920a8c15726c25264a6340c3873200d669980350195026e0278dab03e100d619d810b006901fe306862b04d63e141ca90a0806b00d4698807f064e34cc016814d04aa1e44608407f9a6600b401a8d31029a09541398b87176e0f3c3608790806b34cc01680c3059a0aac44e889b0ff64d0400c8d3100fe00d45ff90cb04aa41c466b84ad19b500d63068151006a41c404d80f6806b095401a9035106901fe2a2860d00fe0abc7c49383015a0ab4a3a8277105209ac83842ab8c1a34cc03f802d0e261cac0fd814d248a006415581b911660ab4157c0f702a23332156d5771f1222ec7b084688557151439a8bff290205e42df848f20cd030e69987130c1a030c3958a3d1742183451e839728fd030e016889d0ff6030c12a82730855030e6998d3120e2030c32b8bb28187030c062860d113a20341d6840f054e4cec63f42a98e3202bc4a8429187560062134c4dd114617f426083810935093e479843d04d24b320d7c43d192905667d893ab096a0d5441088010eea0f141e390cb270e03d40fb824e818b056467481af19ca031432c8ccc835f06bc675815919d203143318ccc835f056467480c5199a0f3432f8ce2818b06bc67580c50032507c3789322835f0434062c0c519d6004467140c5835e031467241af82b233a43288ce282b3006416f806319c62e8c0168c01035e33ac0ac8ce521c20e741aa90d30e3a33742c58aa0835f338c0d7815982b233ac00c8291166e032a148c15919d6006403189d482b30064390812b005a339c600835521be33340318ce305be0eac2758ba3053a0a8c12e8158826f0a6c09b428f887a432a145cd750d1e35da007c00f08590a260078dee84ff003c908427b801e4f9a13ac00f06e109c600793ea84cf003c9a8424f801e4db2124c00f0bb908fe00792888453003ca5b421d801e1e4a0eac00f0f2907260078762837f003c45341bb801e4f320c9d54b1b2d05664368457089e404a09acaa92631043620981fa81a7522406540c9892a123c0df882e818f14bc9b240bd817a0b4c16a8f1a817b3b7c1688ee2812b1cf43a083eb2671017676b837b00b9024e0c983d4805300c40149569021a0562048c6e1116d023e38c8900811b072426a400f812226241388093011e4cec407834f011a21340698713100a4b3405e800f018e0254329865d21a631da04ac093011a4cec40781b9148502464b280910126023c046870d11f6034c40280950cda003c06480c7259a093c42640d3805a06ea04ac0cb0119023e0478135011a0e4c521813501a6023c04a802d037622c40468393141a032c0d589e70cb634ac7c2843b0d164e2c51040d381a6023409a808f072628e2047c0d303aa00b44a9808d029a0954139808f1261075609a808d21423e140ea80cb03f606ac247849513ce543c10e41d5829a0232069c08d026a0e4c04a80cb01a6283439a8248811f023c049827a81a704d435e808d0726198c32b89e7005a0754065808f01261ce412a807901a608fc48d40d3811a195c7c989e6812b023409a839301a600b404a81d5929a0234616866303f6104c4a14095805a034c0468135072602540468091012607544f380cb0cae28e44c082670e71075604682290e1a4ebc065861304ea07544ba880f10260d6440388b90e8e0444345905d13f909d60468091011e024c03c907104aa0ea448a823f83721fa416d42298122024c521898904ce41c2069c13501a63e14850808d019605340fd81ab2a1e12544f384870439034e04681350726034c69580cb0cb606ac4f340d3a81204d204ac135113a) (ReplayFast.packedGroup 6 0x3ce01180f32a6d038e040877b283a008c0718e7f02ea3b1c079d3d71e61038e0b380230e1205240e080e3226a3982071c1670e120524011937f03c2047c763816f1d2d020601187070e120204107898700fa524c7718e61007e059c73f821700b9020601184471e6d014e03280250046390c7858f3f1de24a8c029956280cb038c14980f300ca0202079c0e31c820a4c01180e30e820bcc383870500ca1d6a040ce4100461ba438280810d060542071c29301e6008c0718e31004a3cfc22e80350c623b8c4be878110aa05ea079c02301c638c40128f3f08ba00d407986310e821afc7a48f3708d60a4c771897d00821dec753941d1e76124c73082fb021202f405241098cfa1082071c63101c6042436280251ee2113401a846b00464a8c0878041041e3a9c3bd8f7d283a124caa7410981c618c4012810908720a4c0bd8023254618c4437885f27de1e0c03e820f0012043c4428eea81e310e401192a30e0a03c40bdc6690cce048639e870901620064039852c81e321c442f87f10f060cbc07883c302ce070a087c2931de1042601a8103889a11747b840e3804a390c07180350203111471d40e38e12009472186c5185a18c414080e302021c4c56c41018872009472186c500461c1c3a087050e1219a4703886f27de0a4c714818d28960bec71d84932a4a38fa071c025238d019637480cb01022312017c65103ad00960328101024200bc0718025150d00be37486e506361914017410181c6019401a810302ce043c0848495020206443b6410f88a6115c72341099c72117c7b341038e0a1c1c99c80351496038c37287090dd6040c25e81090eee15e4a36817b0faa058c09c94d1061a3e42081c7070e0a46cc00640e381c600d408480650046038c0878035092a040c04a8167020238d40c8c023089a09bc79b82d51dd5040e071806500460a94a11810282f73a1c2268e1c82071c1c382800d051a009426e857a81c7009403280230e8204840bd84bd0636040c07182fa831b38a43118e38820704840bd818d063612f423086e50322108433f849d004a038e08180e2832304840bd831b097a1a2c2a280650f52064424880bc83231c1c0c8934317b619745f541918e0a0a043848bed172a0d5449640bd804602f47308e57059e39720c6c31b08f505ee090806500461ba437287410c8a05ec72082f282f7019409086e50dd2191446280230e0e1c1406584210eb605463208150805f1c1438380230dd21d0418982f30d06032c3ad802f02a33d2477982cf1e5904860328066821f1c142f8810f031a15ea087c7051d2a17c420e85708057065401540ef96723672033c0230549019637486e50e0a019424782930c96019c6cb85e1097a20bc14987050dca1ba432580671b2e0acc2f0406780ca0a4c37286e90c96123c06586e908821a02032c06500cd030e31d8d9680eb3a1c31d8e7c80cf042401a402f8dd21c1472086830c81008e14b802f0dd21b943258023054638ea011c02300ce1c1c382800d0d9a00bc01a84450546390a011c2972366008c03380350e0e1c1400685e10686365c3308bd4805f019c01a802f00ce008c01a80c30e0a117422f844d1ee63dc42bb849502ce09bc734402f80ea0422011c067006a1c1c38482cd005e008c14f91cb021100be01780ef0546019c01a8101092a042608483f71c75042621f844d1c710406734844d1c3503be15180ef00ce00d4721844d1ee103be033803505460e4206ec445006901162278034805f037404f82cd005e019c01a80c30e0e1ba4372870501de3d7c22b84531c763dcc14c85710c961152017c067006a113404f8067006a1c1c21f8445008a3d8c7218777005e01545d3404580ce00d4224843f013e030c38386e90dca1d043828709021e03bc71c8ee91ece0a642b880450be2192c7808e8503e23b3c31d81cd160d03be033802f29b5037604f8067006a1c1c37486e50e0a03743bb80ef089a00bc080829900aa192c0c1870f001a032c24d8d970d9a1782080ce2d05a638a206ec067006a037421f80ef9dd60b4c79140dd9dd20b4c7904067804a030c38387050e12019c0a882a3032203740a481391cf238740b781630211037603381510546064406187050e1203bc71281012a32387c0b880dd1c8e04840ee81f90ae90406151829701de38ac0a88e2500ce064406186e90dca1d0439e87052a6e07b40e481011c3e05c4723857502f617f40ef864708c626620efce3b0c76055c6b2417b9c561c1c37486e50e0a13c40ef8e3a81df019c0a880ef02f5077e325863b03be365a0bdc7051d960f440e140ef80ce05440c880c30e8205bc0ba80ef03d6546473b40ef80ce05440c8817b02de03bc14e843901861c1438481c91d523a4c2ba820f0b9a1dfc3e281f3024207740fccdc9052907ce07781c10e0a3a440f982130786070a0e4c7410e12546413041918e0a2b1c14b87070dd21b94065933906960d2401881310c8d0546033870507c6070a0a7cccb198e1a3c66240678112019c00c84e10ada11ba033c3970dd20064111856d0f6a019c4868bcb0195019e00c856d0f6a088c1cb890d0dd21b94382835107ae2d5c5e580670c823d6a0a0cb1f0031030e06186e90dca0a5c32541098e0e1c1438481391ced030eaaa870501860d2c0e140c38696030c36689d90031030e190834d004a))) (q (ReplayFast.packedGroup 6 0x940ec401d80461c1c37486e50e7a1c1436c801d0c96076200ec29b000d006e020800700360a6c00e801f9e1e1ba437287051ee6192c061401d80360074003802108ce119400f8709029200fc0f0849e803f001c14d802100821ba437287051d1a119c23281e700ea365a00ec007034600f200dc5450042001c01187410e0a1c2400e801f05f600a40a48243010e00ac119947b017a209400d8a3a8057008400387410e12021ca8b80330292513c7f2805100460bec2a286e50e0a04941c1801b017a4ce44b488ea8053008c3a0801f05f600740108041000e1c1c3748705008623aca3d829b1cb2415c3ad401f8e0a010400e8ac70e0e00a400f802b1cf6188c6c7402b8e1200ac01f401f800e1c24742802b003e3b3c0b88e9e8053001c14d85450082008c38386e90dca1cf438287091ba61b6432580291b2e17fc0158074803b0074010c021000e00c40d180410032479c2714043804639ec73f82d5000500c601080350082001c01187070e821cf438287090542013c07282fb141200c40748e7b1cfe0b5414d8043036a29aa010c041000e008c3a08705020a0674150808b009e008402a82fb178e02f418b82c50cfa1272021c0230e820bec38387051cf639fc74280030c460b545ec4041800e01040ce804d0085014e0f381d8809b1a2c9a1804d000e01040ce85450e0e1b9438486eb0a5a14e44b9404d800e01040ce81050d16008c383873d0e0a168c02682830032032c2f586d902621e1c006404d800e01040ce80438e0e1c242968d908083010401a87070cc6032c330865b1b1a1a8c6c440418082001c01f818f032e288a020c007034600fe011943d012900f60cb8e8c8063001c3848197029100760448007800e044c00e40258e0a08cc27887d4803b001c0119572800f006401f8031007a06840ff804d006a0094383873d00e628ec2d180070162483c6c84007803a001c012804d00b200c40b3803d0342173436280232546524c3bf88490aba3e1a01fc031072e031201ec025009a00d401880190e7a20b2018c007004a01640268035003a019401e80310d8a1c1c374873d0e0a3b540ba86c103b22b1c82b8121086a4d0c5774031807a001c012801d0e0e1c2401886c51d120524214805c807b55540128065007e016402686e90e0a18c482b805300823a2401e857504663e1a020c02325461c1c384814900ba07040f082cd010239b201fc0070d8a007201ec7070e0a1c240e182210271001e0338709185a008c01280592546013400e80650e0e00f4180804107860e5c19787f106aa50cc9e3820f00fa001c01f80432aa23f7438e87f910060e24a4a8ebf1cf23b3c0a4813d00b9010699c801d004a0194026805900ce00f418087050e1230b401192a3006a1c1c0b394930f021fd419682cd0082168c335801880830104703944b27923862020c023004a016400e8065009a019c01e8301006a527c3848c2d0e0e4f24704865301e100f601192a31e1600f41dd8efc807b3b0401186e90e821cf41e1839707d6161c01e807d0f021e0c3fa8845065e22f444080cd1e2e3c4c26b8383096e173482b9376807b1c1c384803f007a010473e8e5b1dba052402b89a500b9019e011802500b24a8c026801d00ca019c1e1839707a63bf4180832f0fe250cc4c3807d007e3a04384814903c23992033c02300ca0a940339339004a0194785802300b24a8c026870502ce06540d094931cfa3c3c3c180fd108a144c15a85cd09b1020601e80a1130d019e3838705004a0074026803500b207fc0338e070e1230b418082552196070c07887ff034218d4434862508e1019e180870701e2048431c8d11206e382202cc06700b21514aba8da32686019438386e90dca1c14345864703b1016602c804d006a00942384067803a00943628e4280b30094721801d0d8a1d040118059009a0094721801d01f200c470d806100ce01947158301065a1fbca0e87f7108a2f1417b94fb014a54f425193851c9a38fc31886b280cf1c1c16682d1045638b202cc059004a390c2498e3f094600740328e2b0602013436294fa80b3124c01880610e0e1c2416683470062095420280251c86007438387050e121b140658c2d1c2a149c703404d809a00940808e42809b0094081403180ca019a00ec02500463cfc718845d004a008c79f8e31254602043bf87c500ca038c00e8133009a070402c82a50e0a2b1c38480370e0e1ba412a80310a5a415c38989731d710166011819b030e06547a18e9709a23b1a026c01d004a1c240a4873d033606542ff8018803b00940118f3f1c624a8c07187070e0a1c2473f801d009a016409c404d804639840e0804c80b3009401a873d00b2008c00e8e611cfe009479f8e31254602043bc93cb0e0e03cc0588d9116a6073476381a103160e5c7a18e97018a25dc90740f38046009479f8e312546038c040877f10921c14087401d8046009479f8e312546038c040877f10921c14079801d0212043e5ad859f006a008c00c855d0ada3d0a084c025006a1cf402c401d804a00d439e801d00b301cc00c401d804638c40128f3f254602043bc93fb00ca3be438380b1054a0164084865724a2007478d41098e0e3632079c0231cfe038c38387050e1204e40118e7f007e02043bd8923038203cc2658e9681e7008c73f80f32a32024c28980fd1e85) (q (ReplayFast.packedGroup 6 0x1c532404b871e012c1c980350cc63152025c38f072600d406581ab0cb6314a012c0070095007e00f80250189007e1cc801e804b00b40128c2280b30d6403640538d1e30aa01ec6590069009601e8025021635c2012c025007a007c1e68d70804b00946bd8d7704a235ca01ec019007a009412e83c91aed00f6012825d003e00f40958c8b190235d201ec01f007a15ac01a86551ae500f66bd8025003e1d3c01e90d280a30d543b7402580322eec003801f0e9e00940e983b51af60d941e1934f04160bbc37b84a5077601cc2398caf21560a6c23e4031876a082c54c402b81ea09ea00fcd7b00a601446bc8025019601644198cf90056372c32d8035005a30fc018801f1b8601961908e58805735e4065802b059a2adc0294031804a014c6bc8051019620cc02c920b19f100ae02c802b193e019c018402b8062016403a802b00ce019203ac05900a200941368cf8806301646bc80cb00a600944198bcc8057014401880751af2196c01a835700b2032c02986bd2912282c015407580b200945e7826d1b9500c61ab8d790196014c31894ed054e0e8ca458813101a22e440c93bd063e0f141e384b503ee09fc0184073804a0ed4651820b1855019e136802480cb00b461f405d805a015e04b8c2a80a735e4065805700a6373402cc0111af1015e6bc8053005a014432e865719f230fc6bd8dcb0e260d543098057179a0c9c96381352536206c40b82810d16227c403934128e21cac0888da680af35e4029865d005a30fc0288d7b06aa0b340108c9e80a701446bc805319fa015633193b30069014e6bd8d79005a014c62181b9101e22cc7d8868b22060a9c99d8ca480a735e4389802504da00b432b8053028a2e3462092c7253641c440c868b04aa051a029cd79004a09b40168327171a06e445986c11f61014600c8007004a35e41d7804d8eae2b4a025c3af1465010e38c93ab017651443a3811b071100fe32f803480671a2c3488192804b009401989be807b1fe43fd934110324eac48883c680670e7401f85ec804b00cc03d8019007a018c0128a07028a0c9c32b812700f235ca01fcb4f007e00cc7bb807a807f00b4611403380660e644df4033807a35ec01986bd005a27e40dc880f116655e499d8fb1054e1a2c881828a80670e644df8033007b02c46b84033873200cc6ee806316d900ce6bb80cb025201fa012c02d13f100360588ce3001a02c46c8401d805a3162007c0f500850036058802d007e032c3368727001e0074190803300960094140803d0d161a8c1e78255001a0dcc01a403d820e1b4a012c35506421af4389803d125a0bc434580f50da600943a98a1c8097032c058803f005a003c00e832118a6041c848403386060c0449683550a75007635e866d01621c4c984929b078a206c44f8807267a00741849319184d007625a87130d42220c9fe93c710e2199c2ac854d003a07f40ad801306ba37449c3401d870a0e241ad8dd0801f02c4016803f01961c4c019930925360f1440c881b102e1fec44f880726824cf400e8695009606640fe800e80972c4c2ce804b187d003e38983550f224e7c98c81990ebe10c411a816d00920454007401d816200b400e400f934e003a021c0410d4100ce058802d0e26010c02680330d820c9c18f8b05171e22e49cf8821039e0f1a026c0b11b19010e01680b1003a032c16680b1005a00fc336871300661b0418f88b1116622e44068807104221cc1e38b2712722fca020c86710b608a411f806b070900fe00c86310e261c9c016803f25360f14345881b100e196c31c80352632009c05a403f807e196c01a403f864200b432b80b11cb22dcc61683550e2600fc31c8039039e0bc201fc65b006a195c38991ad26864a6c45888b31172151419087fb100e20841e381ff040600b472c8c2d15d64e7c0cc808904f100f61aa871305e2142498c85d70eea49b2006c14d01621c9c21c865b06fe00345b88d0d07de26dc6f140338ff21fec9a088190cea1d1a010c6570e1a19b40108d0d0c2600c4140887d20ae102c679880f1026227c40388b902221caa018d319125a2014345813e8043195c010887d263224b4011c8070d824ed2010c40b109a204c36088b9063d00766168cb706aa00846168d110e1a008c94d801d0269008e6888c2d196e0d540118a350e1a032c3368323064a009400e831f1f2a22c416782c0803b0a040658d11185a32dc0118dfb0c2617543459471003a36d43fc854d2a26432a012c92d05e2142425a86a103ee216c0ea40238e1a032c3368727019e007c1908325004600940af80a32631008651a8d1101960084067802b8056007e06d83c50c72007a015c70d0e4e0c8401182ff004a24b41788509096a00a607a81f703750096140863906e609547ca40238e4e102ca45880f04aa201c98d837280431c343368dfb0c260084011840b0a2a23cc4078813101a201c45c8819263206643a393bd02220f1c180816d022a12d412440238cda0a9c341868b1f2a253c49640218e1a4a6c3c7884d261212d411b87e2803f206c4039318803b30b46da83550861006e32c86631b2d001e00380230e7a1b4c00391b32aa9001e00382a10042001c00d80230e7a119c36c84650e0e1ba4372870500a5006e020800700360a6c00f401b800e1ba43728919003a006c0108007011203f428987070e0a) (ReplayFast.packedGroup 6 0x1c6243801e80df16ec00f40638a0e007a02cc737003d012e19080ea808701bc2a58c2d00b2012a017c81901ee0f1a00dc083004a006c079802f0146010c2a58055009a01fc1ab82fd12ae1a2c153949b0b4601c2021c01b0086013200dc083004a018c03c801a8087015404180250d1e0064051873700c6020403f80f3018a010c262887f117251a43a384730e2e06a4047408380320b7c031c0630a96015405180b30099018e02e806301e601fc068804c80ff00b403640638032028c0318025003641c430580990c52030c057805500fe11cc2a580a50ced01fe051801900c6009400d92450c1641c404c80df25a61bcc1648629005a1cdc04185912a8e03e406a853100fe17a42f585e3076e0e5c065951f02ed03e63d481428133018c04c4083835243342cb80830b29030e2dd80c28037006400d85a504e60ef200dc01b0069030e39b850721361c94061859081df116401a4009801203ba079c0091b1d01ce00480728067002401940f18012053a069c0090eb5032e0048ac6815f002410a40ad8012365a054c00918c102960048a0e814700244df409780122822047c0091ad501be0048bfa80db0024617405d80122f1a02bc00917d101560048da480a70024663404d8012325a025c00918d1010e0048b5a804b00246d0402180122fa45f2868f17d900460048c6900a630b2007c593003d0036a42801e8013002406980111b2200640128009059a003c0088c8f06ae012c06589c700423632004c019001a00240318da300aa032a006c00900c6003c00680c50196053412a90cb100222940fd93af0a8a0c143ab804300da0894a964043821a0022006c0cb001a00240078b6f029900360048545001e06e440d88b3078e3ec49d581ff0d16168c79c85f9091e07ea004c00f00222efc6c889dd004a338c02580cb001a0d540e080190b9a01349d785450086363419392c70cae4c24004881a8087091c04b4025803200446478d910e1a003c01293bb275e2274406945103962d4c1d78221015d0096025801100321d5c64785450f5e00446c88b530b3a03cc00f400f805a004461380d301961834007802d13f20cc49d980ad062e4684037400f805a015c0168025185a015400c8011003a00b45f98043001e301a021c05d0eae004a012c0110032018c00e802d01960094603800f17e501060518018802f029400c4013875e02ea004c713113e4ebc403834f001e482c065866d270e0e240fe851b00260f1c40c8817103e1f9c9a0831f096a01040b6817302a64e7c0048017047615fc28288590b71002625a8309037e37443e787d30fae504ca0e87c910a2219c15c85b90d4210242ce857f0cba1afc3d980fb0c1200240548265266d010625a83090a3607f40474013913e4ebc38988070712146c0fe875f270e482c065866d02e2010494d80f50602010c4d385b3002655443e787d326f6056c008811d0f321eca009c1710a3607f4009823d02b61ecc3b387a68083227c9d78713100e0e240b8851b03fa4e1c90580cb0cda0c2425a8041078a205c047c08f0b7221649fe93c71339023e25a83090a3607f42bf87b3047624ec32e89a71ba218243eb404384f616741444041896a0c2407a80410811003e065866d0e260d6407c80fd100e4b341c48897008603c4047945125ce0c24409880d117220649de83c5096a003a021c71301fa201c9668281113e0d641c493af01f2482c0d38101003e040c2d1851b0b26426c37986fd1aca191c021868b038e5092081d20f038e010a080c807071216742c185852612483c3d980f502e208f42d593dd2aa103f640788b301e651449de8583003d03e6079801f01f2203c459930b28a103e6079801f06b21c4c40392cd0c6a18e43d98585011d03ce05980ca80870d64966838900860f141e380f5060205c42d587c30f824f1c9fb8dd124a2061400988d5145d010e1ac8819102e20349a0843100860de2078c08f28a2203440c867481d32aa492c407d8eaa01f2073cbd7294902263d08dc90c1a0222058c9cf054a0624058406180c21ddc5d340e594f206dc53e40e384ba067a06dd4211ac9001e0038268819f001c0e940cd800e039a061c007048902f600384a08177001c1f240b1800e0d82052c00705c5028e0038f6c8143001c25c4097800e10ca04ac0072a450236003934e8117001c1c04089800e048a043c0070c990206003917880ff001c9ae407d800e1d0a03dc0070e0501d638f878480e738646658c691c162fb470b8605125e1ffc3f5825d011901b6036803500e6198c129407380de0954036802d006a198c81a8c2c80df0534025406d8216012e008804a809b0d5444e889b114a1fec9a08803104205647d893ab03320f141e3869d0d3e25e40fe83250511012e0258035009a00b400680c5184e001c03681c102ce032c0378545003236445df8c8f043601cc40c89d7258e10cc6c640738ff6203405790cb26761cfc16795070bf501be065866d267a227444d88a50ff62034401882121964e7c0248367078e0f1407a871303324c643af81f50602093c65d920b268622b425a828880db032c39a800700320b8caab404d809600d458e806f1b222afc99e88a51042226c401889d0ff60314a6383c702d24e7a025c035071e012c1cb800707262c7499e889d0ff601b41d7804d003101b6913939e80cf)))) (q (q (ReplayFast.packedGroup 6 0x6409d81250eee4f14020810d0be2441c722821f0342043c0b181ff003e0a5c03e80cd0c91007e3bb93c5005a1264a85857901620a040d3802d013e03b404b83c71032205c4069341014a30ac5cb93611725001e08180190276049424c82c501e204342f8910709a600b4a858777034215e4722810f0bce024c0ff836301d61cec0f28007017a2764322801f01ae04d430084fd005a03141e3926510362f24a018b8881d704740f780ad892603aa052d4a51731025e052809b015a025c1aa815c813f017401b8a9924ca3fe404f408b81fe022c0de40338c0600cc12c825f01ea053412e83550e32053c035875f125a20143488891065a1fd42e9857f0b41053e07a803303ee0d540dd821d095a1f142e988b1116608443fd880711cd05360fb83550e3212d42d68fb1116222cc3fd8891100e4e7ca63816904ea1f0c2d540338c060d5438c93c92756142423b91ed241e096412e825f11620a1c0fa80f50ff64e7c4bc82750fe21daa00dc01b0065051e083956f14ed05166d186511b21050e08485fa821b040c086813f82120062095c1030219032e081932c806700cc82880af262d02862bc83750141004600880ca801304ac004413d80222a6a09dc3cd001104e60d2800881af004406b4137802223d209ac01126cd04c63998008825f06cc004412d80221472094c24b0011049e4c68008824b507c0044123a8320022090d4210011047e4608008823b1be4004411b9c92002208ac011076d044e2b58008822315bc004410f8ac20022086d399001104263a78008820b1cbc00441038e420022080c0111a1d03f60088cdc818b004406240fb8022265207cc011134103de0088d1081e7004468140f180220efa071c0110459036e0088aa481b3004460440d38022302a063c011180d030e0088c0e816f004468e40b580222a9a056c011170902a60088ba4814b00445d7409f802229ca04dc0111755025e0088ba881271cc40044091802231e2042c00921c2036a03fc0110776455a03ec011157501de00480d9110d01ce09b800880e30e7400440498092299a02ac02d00aa0062037c0090e9e107a036d0e10011015600490e100a90196004874f00ca17f2009c009073a024c46e801280cb4bf405180af25ea3914822405d80220eea02ac00900220e7401b8c2102ae058c1dd91be80a71334004404d972209046294049803200240268049005a30c41ce8ac906aa1664482404980120e740088009005a0314029942100ba012402a8037091630a202ac009002200b4029805d009250840628f7700a9018e126800880ab0154560405d801200442b5874f09ea13c460a40538022002402680c500ba042c0318053157e069412e83cf00ee1e42031c011005a1c5c062803702ae080c0478067078e16d42db881b102e1ec4403852b268205fc1c483850106018a02ec011005a013438b80c50092017401b81570406023c03383c7110e16d42db881b102e1ec4403934102fe0e241c280639f6200d41ad8309037d01760088009005a0124062805300aa2b0402e812d079a2afa02eca7500f206dc55f40558022031413b8a9880a700447bb80c48093004406280491859013600c859d009a004406280531eee078a029c009073a2ae2026c00900221584391874f00c601bc0e240499eee2b12019c0990146416a00dc0b3008a0374826401180220062004c0190022002400d40258b4a104c5388018804301c424d400980fe07040298355009a009402a80c50e3200642e68021076a019402e83210652012415380330a96002415481ff284901261d1948b101e203402488071032531c27b83c680670bcc019840680bb4fa4426803b227a152c15383f30159008602e83c9064e49ec01040658e320ed4166892f26621fe40ff9341100650b415484ad10e5008607982550076008202bc0710c263a0c343868b054e1062029c0c5005a006c026806d04620174029808501e60974a4580a5156e030a029c04d021603cc12e878f00ca0062008c3970021010e1aa871905e1008683880ac8027031c007401180ae014c0088fa3075e08841cc8757041a009411384e50136296478f803f01e500462d18053005a0e64021875700ae0ebc097801312d2152ca29807d1e3e03cc03980910042004428f80f08123152c9ed874b01523f24458405386720e6404b84dd0122014c1cc80970ec2130c05b409791f2006a02bc3990035014e1cc8097015a1d5c029803d0b4a104c14a8ea51edd014e1a5833f00ae00b461680ad0672010c922805329b60fa42a5813b0c0e135204bc399067e0d2c190802d01e602b402180c301a602d412e90b301c61ffc20287eb05ba027c14a40919f46006a021c02d00860e641cb809680cf024423b4043826653e43ab822100ce17f4021849101d7514c0d84067841a04cc11083af03d604bc3ab80f707d60e6415180eb00cd03dea29804382660e643ab802d025e01741068221075e07ac0d3801302f203cc021825d285e0132075c73528b215540d68b9d1c4e19c42a540df81be4934057900081bf03740598ffc813b02cc06e809c81ab388406e8e2e81a314ac45940cb805a3022061c0ad022e03ca03bc68b0642461a01ac077006902ce22e8034815f113401a40a3887e00d204cc4570069023e2a780348107109401a40818afa144200fc47f003d) (q (ReplayFast.packedGroup 6 0x4400c806d02ce0f1c40d8817100e4d049b0803f00a2531c3b2825507b21ce46b1401180320014062810900da04840898355004212b42858d64800b000c002801103fe016c00c81250e16005461880c5003a1a2ca12401d986205b40b38163000e30a4000805d2389005602e80050032044c0b3801100b6058c0ff91c102ae00a461d8c39110e0212008c019024600160b38003003204240368011000a00540ab801d004a319a00ec015003201b4008800502ce000c01981630186055c5fe805d06b203a4362801d237d00ce00a8157003201b400880050212059c001802580ce168c0b185fd003b059c02e9183237605d40518fd71ba646e200ac01900da00440028167000604cc61c803d02c6359407e803f186e01cc03c82b102fa0c9c5c54011811e3082002c01900da001c0028011007a317a008c01900da001c00281ff002a00040088d6502962fd200ac00703fe00f481b8010800b319c62d8c390002020c0ab80d12359000e00c806d005a00540018c2b18621c646168c2120d222cc40388ed17e1000e00c802d00ba00740b381270292000c14d80048007007402e802d02ce049c0a48033004a0a9400182bd025a0bd4091804e80670a84002cfbd00c602bc8a94003805a00540b3801d024e052402e9139004a45241669133054a08d4019803500060ba40278121024a1bc40024035808e1e2444a40338e6a0472012c02d002a017400e87350cda0b340b382a306660a5c14e80190212049c0a491331f7a44e444787c70f923b849fd877b047249f44be914322ba01fc1708087025611ea00ec01500be00b400e8025002a00d40638b8f18b20c9c00c803b006500d632880190067044c0908c5f01b200ae272806e803b00940168015007e00740638b8f0e325124193929b185600ec345805318a500a60ab80fc804b00b40128167002a00a4015801900da00d45cb8c3b064e055c01c8c2b0e7200cc021829d00fe1df48da4039864e23445fe4035802a00a40158167006a010c01c8c2a8087131c39a888b0e720a840778061020a3f940444035802a00a40158019021201540198035185500e6a248b88806b187c09d9449007a0132019c88b0c1a04ec064402b802a00a401e813b01b100a602f8015802a0312013c8ed193100569cf87f91006006403682af003217349cf87fb10321fe440193411ada35a44e694c700721c649d58fb1271a12b400a81550b6615fc184823b037d00569cf87fb10321fe44019341298e00e49d58fb102aa12d418483c500560f1a006c5a3001a0fb2009c01300c20862009c0df013a0602007c73915a1002e2d18719101a529499d81a70b0619bc00784fb07410006016800b00021a4406981070d161b4c14b80448017016c000802d00e200dc00586910c621a2c0a08c390032055c047808300ce14ac2d185b110360f1c0ff8143002600545a2400b800200b4348868b023e30b2000c63900020d5434f80c5270e00e40218805100e1fec40d90cb078a073c01940018c72012c014868b00021a4407b8697020201c406d81070da60a5c151829d00161a7434f86370c66498412d8257004e04a401a80fd00b701b400c403586aa1c5403a8805045e4ac444880350b6e13fc2808270804f03dc01380c101e5012e01486910d2e042c05b868b22060a9c02587f9285a4cec048404b814e432a014c6310052016c1aa87f9069e200c025938680b7042c86582550e722d02025c7150d3e1a74000806b0c7a0a1402594c7103622cc1e383c527560c940fb83550ba6016c9cf87f9107e14842bf827a80b705a40e7828880970d544028775100e1fec44888b91036432c9cf811927560f1c1e2825b03ee0c94133827110a213fc28185d30b7100a600083550d221a2c0259387100e00a440d8cb7078a041c4e4404b8502011602e8b5c8053201440387fb101a206c14740018d2e1a443458001005203dc09780a88053042c05b94890135002e07c810b01f500061aa86910d3e1c5401480690002002c05f875f0dce201c131881b0f9626c41e240298d220d5434e869f0e2a00a431c938680531dd440388b910361d241e38029078900861aa88b1116622e43fd880710420dac9f194c6803711ac00d4007827604340d08093020600b400380e3027a0494087814901960114722877701aa012c30980bb0c8a192c345828100b6008424d83f9010201ec1a98065125a0fc2032c07f00c303740598fc080b7022c02d82e90305012e08681a1000e04b407183c1027a040c092813b008a441c3bb8e45026e043c2f380cb02c601941d592d30096016c23a404b80c2012a032c10d0342001c788404b805a0eac35b81e920220b140a4926511ca45748ad914900fe43e425a86bf060607f402581ba808b040c08681a1000e038c092813d003650e4032804501464bf2032d2f501ba4bc200fc01f008a0264822401fa5ea02cc81f400780320174003810d0be2179c0818125003e0114032401f80ba007c06e8064803f017497840078032087c08685f10206049409d8093220e007c00389410155007e24c808d017201844294007821a024c00380ad0115001e08180190276049408681a1005a15e42f885e7003e001c0f7849b01c20a3439d80950c961bf4264401f82060064092813b0eee12640868e45278a007c21082c5061602c200fc1db0206) (ReplayFast.packedGroup 4 0x3c55f80c51b2200560008528801f0064038800f029201b401b8003002a03144ec84eb07561a2c0b182a3002601940ff903707e1003e03880370006042c083801524ea276427585170756452c08282a300ba32bc00f809510c209f400740158032004600181070226145a007c06d003603543bb80a102c2004a006c10b0005001602c8016800701c40168003000a031400c810900220034120803715020c9c3c882550e722bec4688a98801b00440628003005a00dc00a800d04aa0f2453a400d805a000c00280c5003201b40088015001e00dc0248739153229d4193944901ce22bc46f85830019003e01b8a770792512412a800e802b001400c81090481001600c8011000600540028ac8802b036c32880b5024200fa002c003005a00dc002801100da0d5438c8031003a0c9c93d930900762b3c00a85b115ce015c54c401d81ca0484272811300ee29ea00aca7928922ba2008c003158900160248003805a00140018da30022006400a8121027600fc6c8401586aa20143fd836904aa368c6cc803d0b4a0512008c00300b6009c6b64003800a000c008876500b635a2008c005018a00847d893ab096a0d544f48805100e1fec406881b06d20f1c1e2820104120c0c0d781ba8007001400180c5002205a40108fb10046531a008c005018a))) (q (ReplayFast.packedGroup 3 0x2a6452b8c88802b0314038800f157e050429440138002004c0388ac0802700140008d991b12031400785290d16004c0978bc104ba1b9c00c815700da3592009c0c5000236240078d95168249ec5e0813f019d00160018019000a04fc27580010a2e0eac08882a3096605240324005800e046c00c84eb00da0eac08882a30292006c06a8777008205940098139059a0452000c017022e005c301800300e2003c00a801d1592012400083cf003e097427e800514e9007e000940328990076083813100e22b5400083cf04ba051a00ac003020e04c400b800f06aa031400a8d6d24b220143fd90d303a22f2200bc00d00e2) (q (ReplayFast.packedGroup 2 0xc0088dec800b048400c4001805a0002001c02d001a004c0038005001e01c4001800900162b246cf801900da35b464c816b040e0ed45e4400b8006003c06280150032000c004807103821734036801705be29d448e8b9917862ee41aa852900424eac005802e802f01c412e801719020f64373401780e2) (ReplayFast.packedGroup 0 0x628003000a000400180070032044c01540078182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39342 : (runProg 6 (evenMask 217) (s39342,get4 s39342 0) p39342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h31 h42 h46 h52 h64 h79 h84 h92 h93 h99 h102 h106 h116 h118 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s39342 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,Z6788,(R u1 Z3 1)⟩,⟨Z764,Z4604,Z7347,Z764⟩,⟨(R u65 Z1704 65),(R (R Z5342 u42 42) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z5857,Z2507,Z2507⟩⟩,⟨⟨(R Z166 u20 20),Z3818,(R Z6892 u31 31),(R Z166 u20 20)⟩,⟨Z917,(R Z4783 u127 127),Z7553,Z917⟩,⟨(R u102 Z1900 102),(R Z5523 u93 93),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2766 u118 118),(R Z6134 u31 31),(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u71 Z363 71),Z4102,Z7049,(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),Z4925,(R (R Z7779 u31 31) u99 99),(R u7 Z1135 7)⟩,⟨(R u57 Z2099 57),(R Z5631 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2963 121),Z6418,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4411 u93 93),Z7191,(R Z572 u28 28)⟩,⟨(R u27 Z1355 27),(R Z5055 u127 127),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u46 Z2297 46),(R (R Z5770 u42 42) u106 106),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3357,Z6660,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3619,Z6813,(R u65 Z22 65)⟩,⟨Z800,Z4651,Z7412,Z800⟩,⟨Z1770,(R (R Z5373 u42 42) u106 106),Z1770,Z1770⟩,⟨(R u52 Z2564 52),Z5964,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨Z268,Z3861,Z6918,Z268⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z4828 u42 42) u106 106),(R Z7613 u99 99),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1977,(R Z5561 u93 93),Z1977,Z1977⟩,⟨Z2848,(R Z6206 u99 99),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4216 u42 42) u106 106),(R Z7073 u31 31),(R u65 Z418 65)⟩,⟨Z1182,(R Z4970 u93 93),Z7809,Z1182⟩,⟨Z2202,Z5650,Z2202,Z2202⟩,⟨(R u121 Z3046 121),Z6462,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u92 Z591 92),Z4457,Z7221,(R u92 Z591 92)⟩,⟨Z1464,Z5235,Z1464,Z1464⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R (R Z5786 u42 42) u106 106),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3417,Z6723,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R (R Z6849 u31 31) u99 99),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R Z4690 u127 127),(R Z7461 u99 99),(R u65 Z840 65)⟩,⟨Z1822,Z5392,Z1822,Z1822⟩,⟨Z2652,Z6008,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z304 7),Z3974,(R Z6962 u31 31),(R u7 Z304 7)⟩,⟨Z1062,(R (R Z4863 u42 42) u106 106),(R Z7659 u31 31),Z1062⟩,⟨(R u71 Z2019 71),(R (R Z5580 u93 93) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u52 Z2885 52),Z6298,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z478,Z4266,Z7107,Z478⟩,⟨(R u84 Z1220 84),(R Z4990 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2240 u99 99),Z5693,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u126 Z3206 126),Z6516,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z652,Z4498,(R Z7261 u31 31),Z652⟩,⟨(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R (R Z5272 u42 42) u106 106),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127)⟩,⟨Z2438,(R Z5816 u127 127),Z2438,Z2438⟩,⟨Z3470,(R Z6741 u99 99),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R Z6868 u99 99),(R u65 Z71 65)⟩,⟨(R Z885 u20 20),(R Z4730 u127 127),(R Z7494 u99 99),(R Z885 u20 20)⟩,⟨Z1855,Z5413,Z1855,Z1855⟩,⟨(R u52 Z2680 52),Z6058,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4038,Z7010,(R u71 Z332 71)⟩,⟨Z1104,Z4886,(R Z7714 u99 99),Z1104⟩,⟨Z2061,(R (R Z5610 u42 42) u106 106),Z2061,Z2061⟩,⟨(R u57 Z2947 57),Z6356,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4376 u93 93),Z7148,(R Z541 u79 79)⟩,⟨(R u121 Z1271 121),Z5027,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2274,(R (R Z5754 u42 42) u106 106),Z2274,Z2274⟩,⟨Z3320,Z6606,Z3320,Z3320⟩⟩,⟨⟨Z689,(R (R Z4567 u42 42) u106 106),Z7289,Z689⟩,⟨Z1646,(R Z5306 u127 127),Z1646,Z1646⟩,⟨(R Z2479 u64 64),(R Z5837 u127 127),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3524,Z6760,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3579,Z6795,(R u1 Z7 1)⟩,⟨Z775,Z4624,(R Z7366 u31 31),Z775⟩,⟨(R Z1736 u42 42),Z5347,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2530,(R Z5861 u127 127),Z2530,Z2530⟩⟩,⟨⟨(R u84 Z187 84),Z3825,Z6896,(R u84 Z187 84)⟩,⟨(R Z940 u20 20),Z4790,Z7572,(R Z940 u20 20)⟩,⟨Z1911,(R (R (R Z5542 u42 42) u93 93) u106 106),Z1911,Z1911⟩,⟨Z2771,Z6150,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z367 71),Z4112,Z7055,(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),Z4935,(R Z7784 u31 31),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z5636,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6428,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z577,(R (R Z4419 u93 93) u127 127),Z7197,Z577⟩,⟨(R (R (R u27 Z1364 27) u28 28) u31 31),(R (R Z5198 u42 42) u106 106),(R (R (R u27 Z1364 27) u28 28) u31 31),(R (R (R u27 Z1364 27) u28 28) u31 31)⟩,⟨Z2308,(R (R Z5774 u42 42) u106 106),Z2308,Z2308⟩,⟨Z3375,Z6680,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,Z6818,(R u65 Z26 65)⟩,⟨(R Z805 u79 79),Z4665,Z7418,(R Z805 u79 79)⟩,⟨Z1777,(R (R Z5377 u42 42) u106 106),Z1777,Z1777⟩,⟨(R (R Z2607 u116 116) u118 118),Z5974,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R Z272 u38 38),Z3868,Z6926,(R Z272 u38 38)⟩,⟨Z1025,Z4834,Z7619,Z1025⟩,⟨(R u7 Z1987 7),(R (R Z5565 u93 93) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2857,Z6218,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z427 65),Z4231,Z7078,(R u65 Z427 65)⟩,⟨Z1202,(R Z4974 u93 93),(R Z7823 u99 99),Z1202⟩,⟨Z2212,(R (R Z5665 u42 42) u106 106),Z2212,Z2212⟩,⟨(R u52 Z3079 52),Z6476,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z602,(R Z4466 u127 127),Z7227,Z602⟩,⟨(R (R Z1472 u30 30) u61 61),Z5243,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2407,Z5793,Z2407,Z2407⟩,⟨Z3425,Z6727,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3701,(R Z6853 u31 31),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),Z4698,Z7465,(R u65 Z849 65)⟩,⟨(R u52 Z1826 52),Z5397,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6016,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z310 7),Z3988,(R Z6973 u31 31),(R u7 Z310 7)⟩,⟨(R Z1074 u93 93),(R (R (R Z4867 u42 42) u106 106) u127 127),(R Z7669 u99 99),(R Z1074 u93 93)⟩,⟨Z2035,(R (R Z5585 u93 93) u127 127),Z2035,Z2035⟩,⟨Z2912,Z6308,Z2912,Z2912⟩⟩,⟨⟨(R Z489 u106 106),(R (R Z4276 u42 42) u106 106),(R Z7119 u31 31),(R Z489 u106 106)⟩,⟨(R u84 Z1225 84),Z5000,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2248,(R Z5697 u127 127),Z2248,Z2248⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6530,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z657,Z4508,Z7266,Z657⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z5276 u42 42) u106 106) u127 127),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5821,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3489,Z6745,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3774,Z6873,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z892 84),Z4743,Z7508,(R u84 Z892 84)⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z5417 u127 127),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z6074 u99 99),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4056,(R Z7021 u99 99),(R u7 Z336 7)⟩,⟨Z1110,Z4890,Z7723,Z1110⟩,⟨(R u102 Z2069 102),(R (R Z5614 u42 42) u106 106),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z2951 121),Z6370,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z547,(R Z4386 u93 93),(R Z7155 u99 99),Z547⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5036,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2278,(R (R Z5758 u42 42) u106 106),Z2278,Z2278⟩,⟨Z3324,Z6616,Z3324,Z3324⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4577 u42 42) u106 106),(R Z7298 u31 31),(R Z700 u110 110)⟩,⟨Z1652,Z5310,Z1652,Z1652⟩,⟨Z2488,(R Z5842 u127 127),Z2488,Z2488⟩,⟨Z3530,(R Z6770 u31 31),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3594,Z6800,(R u1 Z14 1)⟩,⟨Z780,Z4630,(R Z7378 u99 99),Z780⟩,⟨(R u102 Z1744 102),(R (R Z5353 u42 42) u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2542 121),(R Z5867 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,Z6901,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z997 84),Z4796,(R (R Z7598 u31 31) u99 99),(R u84 Z997 84)⟩,⟨(R u102 Z1954 102),(R (R (R Z5546 u42 42) u93 93) u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2830,Z6170,Z2830,Z2830⟩⟩,⟨⟨Z386,Z4116,(R Z7061 u99 99),Z386⟩,⟨(R u71 Z1165 71),Z4945,(R Z7791 u31 31),(R u71 Z1165 71)⟩,⟨(R Z2131 u106 106),Z5640,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3021 57),Z6436,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z581,(R (R Z4431 u42 42) u106 106),Z7202,Z581⟩,⟨(R u92 Z1433 92),Z5203,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R Z2342 u110 110),(R (R (R Z5778 u42 42) u106 106) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3385,Z6714,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,Z6825,(R u65 Z30 65)⟩,⟨(R Z809 u79 79),(R Z4672 u127 127),Z7428,(R Z809 u79 79)⟩,⟨Z1788,(R (R (R Z5381 u42 42) u106 106) u127 127),Z1788,Z1788⟩,⟨Z2613,Z5986,Z2613,Z2613⟩⟩,⟨⟨(R u102 Z289 102),Z3882,(R Z6937 u31 31),(R u102 Z289 102)⟩,⟨Z1041,Z4842,Z7631,Z1041⟩,⟨(R u7 Z1995 7),(R Z5570 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2872 u127 127),Z6252,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z436,Z4243,Z7084,Z436⟩,⟨(R Z1208 u20 20),Z4979,(R Z7831 u99 99),(R Z1208 u20 20)⟩,⟨Z2221,(R (R Z5669 u42 42) u106 106),Z2221,Z2221⟩,⟨(R u92 Z3116 92),(R Z6498 u31 31),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z615,(R (R Z4475 u42 42) u106 106),(R Z7239 u31 31),Z615⟩,⟨(R u126 Z1544 126),(R (R Z5248 u42 42) u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2413,Z5800,Z2413,Z2413⟩,⟨Z3434,Z6732,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3729,Z6858,(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R Z4706 u127 127),(R Z7471 u99 99),(R u65 Z856 65)⟩,⟨Z1831,(R Z5402 u127 127),Z1831,Z1831⟩,⟨(R u52 Z2667 52),Z6030,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4012 u42 42) u106 106),(R Z6983 u31 31),(R u71 Z318 71)⟩,⟨Z1079,Z4872,Z7675,Z1079⟩,⟨(R Z2051 u38 38),Z5590,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R (R Z2925 u116 116) u118 118),Z6326,(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨Z493,Z4302,(R Z7137 u31 31),Z493⟩,⟨Z1232,(R (R Z5014 u42 42) u106 106),Z1232,Z1232⟩,⟨Z2252,(R Z5701 u127 127),Z2252,Z2252⟩,⟨(R u126 Z3303 126),(R Z6578 u31 31),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4555 u42 42) u106 106),(R Z7272 u99 99),(R u46 Z667 46)⟩,⟨(R u92 Z1637 92),Z5288,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u46 Z2456 46),Z5828,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3501,Z6751,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3795,Z6880,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),(R Z4750 u127 127),(R Z7533 u31 31),(R u84 Z902 84)⟩,⟨(R Z1870 u116 116),(R Z5514 u93 93),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2735,Z6086,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4083 u42 42) u106 106),Z7039,(R u7 Z340 7)⟩,⟨Z1119,Z4895,(R (R Z7769 u31 31) u99 99),Z1119⟩,⟨Z2073,Z5618,Z2073,Z2073⟩,⟨(R u121 Z2955 121),Z6382,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z553,(R Z4395 u93 93),Z7160,Z553⟩,⟨(R u92 Z1315 92),Z5042,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R Z2289 u106 106),(R (R Z5762 u42 42) u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3335,(R Z6634 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4582 u42 42) u106 106),(R Z7313 u99 99),(R Z704 u110 110)⟩,⟨(R u1 Z1666 1),(R (R (R Z5330 u42 42) u93 93) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2498,Z5848,Z2498,Z2498⟩,⟨Z3547,Z6779,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z6809 u31 31),(R u1 Z18 1)⟩,⟨Z796,(R Z4646 u127 127),Z7398,Z796⟩,⟨(R u102 Z1757 102),Z5358,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2550 121),(R Z5872 u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3854,(R Z6910 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1002 84),(R (R (R Z4816 u42 42) u93 93) u106 106),(R Z7604 u31 31),(R u84 Z1002 84)⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2839,Z6192,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z396 1),Z4204,Z7068,(R u1 Z396 1)⟩,⟨(R u71 Z1172 71),Z4950,(R Z7799 u99 99),(R u71 Z1172 71)⟩,⟨Z2194,Z5645,Z2194,Z2194⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6448,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z587,Z4448,Z7209,Z587⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R (R Z5225 u42 42) u93 93) u106 106),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2347,(R (R (R Z5782 u42 42) u106 106) u127 127),Z2347,Z2347⟩,⟨Z3397,Z6718,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,Z6833,(R u65 Z34 65)⟩,⟨(R u1 Z823 1),Z4683,(R Z7455 u31 31),(R u1 Z823 1)⟩,⟨Z1818,Z5387,Z1818,Z1818⟩,⟨(R u52 Z2620 52),Z5998,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u102 Z293 102),Z3886,(R Z6950 u31 31),(R u102 Z293 102)⟩,⟨Z1049,(R (R Z4859 u42 42) u106 106),(R (R Z7653 u31 31) u99 99),Z1049⟩,⟨(R u71 Z2007 71),(R Z5575 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2876 u127 127),Z6272,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4249 u127 127),(R Z7098 u31 31),(R Z462 u42 42)⟩,⟨(R u84 Z1213 84),Z4985,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2236 u99 99),Z5682,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u126 Z3195 126),(R Z6508 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4484,(R Z7257 u31 31),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u93 93),(R (R Z5268 u42 42) u106 106),(R (R (R Z1600 u79 79) u91 91) u93 93),(R (R (R Z1600 u79 79) u91 91) u93 93)⟩,⟨Z2423,(R Z5810 u127 127),Z2423,Z2423⟩,⟨Z3445,Z6736,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3753,(R Z6863 u99 99),(R u65 Z67 65)⟩,⟨Z873,(R Z4720 u127 127),Z7478,Z873⟩,⟨(R u52 Z1835 52),(R Z5407 u127 127),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2672 52),Z6048,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 Z325 71),Z4028,Z6988,(R u71 Z325 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4879,(R Z7701 u31 31),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2056 u38 38),Z5596,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R (R Z2930 u116 116) u118 118),Z6340,(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨(R u27 Z512 27),Z4308,(R Z7141 u31 31),(R u27 Z512 27)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5018 u42 42) u106 106),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2262,Z5705,Z2262,Z2262⟩,⟨(R Z3315 u127 127),(R Z6592 u31 31),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z680,(R (R Z4562 u42 42) u106 106),(R Z7277 u99 99),Z680⟩,⟨Z1641,Z5301,Z1641,Z1641⟩,⟨Z2463,Z5832,Z2463,Z2463⟩,⟨Z3517,Z6756,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3803,Z6887,(R Z162 u20 20)⟩,⟨(R u84 Z906 84),Z4778,(R Z7547 u99 99),(R u84 Z906 84)⟩,⟨(R Z1894 u38 38),(R Z5518 u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6110,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4092,(R Z7044 u31 31),(R u7 Z344 7)⟩,⟨(R Z1127 u118 118),Z4899,(R Z7775 u31 31),(R Z1127 u118 118)⟩,⟨Z2081,Z5626,Z2081,Z2081⟩,⟨(R u121 Z2959 121),Z6406,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z561,(R Z4405 u93 93),Z7176,Z561⟩,⟨(R u92 Z1326 92),Z5049,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2293,(R (R Z5766 u42 42) u106 106),Z2293,Z2293⟩,⟨Z3351,(R Z6650 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),Z4590,Z7326,(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z5337 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2502 u110 110),Z5853,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3563,(R Z6784 u31 31),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,Z6789,(R u1 Z4 1)⟩,⟨Z770,Z4610,(R Z7362 u31 31),Z770⟩,⟨(R Z1706 u99 99),Z5344,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u57 Z2509 57),Z5858,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u84 Z183 84),Z3821,Z6893,(R u84 Z183 84)⟩,⟨(R u27 Z928 27),Z4786,Z7556,(R u27 Z928 27)⟩,⟨(R u102 Z1902 102),(R Z5524 u93 93),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2767 u118 118),(R Z6136 u31 31),(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u71 Z364 71),Z4104,Z7050,(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R (R Z4927 u42 42) u106 106),(R (R Z7781 u31 31) u99 99),(R u7 Z1139 7)⟩,⟨(R u57 Z2100 57),Z5632,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2964 121),(R Z6422 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z573,(R Z4412 u93 93),(R Z7193 u31 31),Z573⟩,⟨(R u27 Z1361 27),(R Z5056 u127 127),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u46 Z2299 46),(R (R Z5771 u42 42) u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3359,Z6664,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3620,Z6814,(R u65 Z23 65)⟩,⟨Z802,Z4654,Z7415,Z802⟩,⟨Z1771,(R (R Z5374 u42 42) u106 106),Z1771,Z1771⟩,⟨(R u52 Z2576 52),Z5968,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R Z269 u38 38),Z3863,Z6920,(R Z269 u38 38)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4831,(R Z7614 u99 99),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u7 Z1981 7),(R Z5562 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2852,Z6210,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z421 65),Z4221,(R Z7075 u99 99),(R u65 Z421 65)⟩,⟨Z1184,(R Z4971 u93 93),(R Z7818 u99 99),Z1184⟩,⟨Z2206,(R Z5652 u127 127),Z2206,Z2206⟩,⟨(R u121 Z3047 121),(R Z6466 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u92 Z592 92),Z4460,Z7222,(R u92 Z592 92)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z5237 u42 42) u106 106),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2401,(R (R (R Z5787 u42 42) u106 106) u127 127),Z2401,Z2401⟩,⟨Z3420,(R Z6724 u99 99),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R Z6850 u31 31),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R Z4691 u127 127),Z7462,(R u65 Z843 65)⟩,⟨Z1823,Z5394,Z1823,Z1823⟩,⟨Z2657,Z6010,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z305 7),Z3976,(R Z6964 u99 99),(R u7 Z305 7)⟩,⟨(R Z1070 u93 93),(R (R Z4864 u42 42) u106 106),Z7661,(R Z1070 u93 93)⟩,⟨(R u71 Z2023 71),(R Z5581 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2888,Z6300,Z2888,Z2888⟩⟩,⟨⟨Z483,Z4267,(R Z7109 u31 31),Z483⟩,⟨(R u84 Z1221 84),(R (R Z4992 u42 42) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2241 u99 99),Z5694,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 (R (R Z3210 u110 110) u118 118) 126),Z6518,(R u126 (R (R Z3210 u110 110) u118 118) 126),(R u126 (R (R Z3210 u110 110) u118 118) 126)⟩⟩,⟨⟨Z653,Z4502,(R Z7262 u31 31),Z653⟩,⟨Z1606,(R (R Z5273 u42 42) u106 106),Z1606,Z1606⟩,⟨(R Z2449 u79 79),Z5817,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3471,Z6742,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z87,Z3760,Z6869,Z87⟩,⟨(R Z887 u20 20),(R Z4732 u127 127),Z7495,(R Z887 u20 20)⟩,⟨Z1857,(R Z5414 u127 127),Z1857,Z1857⟩,⟨(R u52 Z2683 52),Z6060,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4042,(R Z7016 u99 99),(R (R u71 Z333 71) u79 79)⟩,⟨Z1105,Z4887,Z7718,Z1105⟩,⟨Z2062,(R (R Z5611 u42 42) u106 106),Z2062,Z2062⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6358,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4382 u42 42) u93 93) u106 106),(R Z7152 u99 99),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R Z1282 u91 91) u93 93),Z5031,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2275,(R (R Z5755 u42 42) u106 106),Z2275,Z2275⟩,⟨Z3321,Z6610,Z3321,Z3321⟩⟩,⟨⟨Z690,(R (R Z4568 u42 42) u106 106),Z7293,Z690⟩,⟨(R u92 Z1649 92),Z5307,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2485,Z5838,Z2485,Z2485⟩,⟨Z3525,Z6761,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3589,(R Z6797 u31 31),(R u1 Z10 1)⟩,⟨Z777,Z4625,(R Z7370 u99 99),Z777⟩,⟨(R (R Z1738 u38 38) u42 42),Z5349,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u121 Z2535 121),(R Z5862 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z189,Z3829,Z6897,Z189⟩,⟨(R u84 Z947 84),Z4792,Z7574,(R u84 Z947 84)⟩,⟨Z1914,(R (R (R Z5543 u42 42) u93 93) u106 106),Z1914,Z1914⟩,⟨Z2825,Z6152,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),Z4113,Z7056,(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),Z4940,(R Z7786 u31 31),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),(R Z5637 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,Z6430,Z3018,Z3018⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4420 u93 93) u127 127),Z7198,(R u92 Z578 92)⟩,⟨(R (R u27 Z1365 27) u28 28),Z5199,(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨Z2310,(R (R Z5775 u42 42) u106 106),Z2310,Z2310⟩,⟨Z3378,Z6688,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R Z6820 u31 31),(R u65 Z27 65)⟩,⟨(R Z806 u79 79),Z4666,Z7419,(R Z806 u79 79)⟩,⟨Z1779,(R (R Z5378 u42 42) u106 106),Z1779,Z1779⟩,⟨(R (R Z2608 u116 116) u118 118),Z5978,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u102 Z286 102),Z3875,Z6928,(R u102 Z286 102)⟩,⟨Z1028,(R Z4837 u127 127),Z7622,Z1028⟩,⟨(R u7 Z1990 7),(R Z5566 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2858,Z6232,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z428 65),Z4232,Z7079,(R u65 Z428 65)⟩,⟨(R Z1203 u20 20),(R Z4976 u93 93),(R Z7824 u99 99),(R Z1203 u20 20)⟩,⟨Z2213,(R (R Z5666 u42 42) u106 106),Z2213,Z2213⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6484,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z603,(R Z4468 u127 127),(R Z7229 u31 31),Z603⟩,⟨(R u126 Z1539 126),Z5244,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2408,Z5794,Z2408,Z2408⟩,⟨Z3427,Z6728,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R Z6855 u31 31),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),Z4700,(R Z7468 u99 99),(R u65 Z851 65)⟩,⟨Z1827,Z5398,Z1827,Z1827⟩,⟨(R (R Z2663 u99 99) u116 116),Z6020,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4002,(R Z6975 u99 99),(R u7 Z315 7)⟩,⟨(R Z1075 u93 93),Z4868,(R Z7672 u99 99),(R Z1075 u93 93)⟩,⟨Z2036,(R (R Z5586 u93 93) u127 127),Z2036,Z2036⟩,⟨Z2913,(R Z6314 u31 31),Z2913,Z2913⟩⟩,⟨⟨(R Z490 u106 106),Z4278,(R Z7121 u99 99),(R Z490 u106 106)⟩,⟨(R u84 Z1226 84),(R Z5001 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2249,Z5698,Z2249,Z2249⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6532,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4510 u127 127),Z7267,(R u46 Z659 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5278,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2453 u79 79) u127 127),Z5823,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3491,Z6748,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3780,Z6874,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z894 84),Z4744,(R Z7513 u31 31),(R u84 Z894 84)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5509 u93 93),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6080,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4060,Z7022,(R u7 Z337 7)⟩,⟨Z1113,Z4891,Z7724,Z1113⟩,⟨(R u102 Z2070 102),(R (R Z5615 u42 42) u106 106),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z2952 121),(R Z6374 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z548,(R Z4391 u93 93),(R Z7157 u99 99),Z548⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5037,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2285,(R (R Z5759 u42 42) u106 106),Z2285,Z2285⟩,⟨Z3325,Z6620,Z3325,Z3325⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4578 u42 42) u106 106),(R Z7300 u99 99),(R Z701 u110 110)⟩,⟨Z1656,(R Z5311 u127 127),Z1656,Z1656⟩,⟨Z2489,Z5845,Z2489,Z2489⟩,⟨Z3531,(R Z6772 u99 99),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,Z6801,(R u1 Z15 1)⟩,⟨Z782,Z4632,(R Z7379 u99 99),Z782⟩,⟨(R u102 Z1750 102),Z5355,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2544 121),(R Z5868 u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3837,Z6903,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 (R u84 Z998 84) 92),Z4797,(R Z7599 u31 31),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u102 Z1957 102),(R (R (R Z5547 u42 42) u93 93) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2831,Z6178,Z2831,Z2831⟩⟩,⟨⟨Z387,Z4191,Z7062,Z387⟩,⟨(R u71 Z1167 71),Z4946,(R Z7795 u31 31),(R u71 Z1167 71)⟩,⟨Z2189,Z5641,Z2189,Z2189⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6438,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u92 Z582 92),Z4434,Z7203,(R u92 Z582 92)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5205,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2344 u110 110),(R (R Z5779 u42 42) u106 106),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3386,Z6715,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z6830 u31 31),(R u65 Z31 65)⟩,⟨Z811,Z4674,(R Z7435 u31 31),Z811⟩,⟨Z1789,Z5382,Z1789,Z1789⟩,⟨(R u52 Z2614 52),Z5988,(R u52 Z2614 52),(R u52 Z2614 52)⟩⟩,⟨⟨Z290,Z3883,(R Z6939 u99 99),Z290⟩,⟨Z1044,Z4844,(R Z7634 u31 31),Z1044⟩,⟨(R u7 Z1996 7),(R (R Z5571 u93 93) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2873 u127 127),(R Z6260 u31 31),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z440,Z4244,(R Z7086 u31 31),Z440⟩,⟨(R u84 Z1209 84),(R (R Z4981 u42 42) u106 106),Z7833,(R u84 Z1209 84)⟩,⟨Z2222,(R (R Z5670 u42 42) u106 106),Z2222,Z2222⟩,⟨(R Z3118 u116 116),(R Z6500 u31 31),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z620,(R (R Z4476 u42 42) u106 106),Z7242,Z620⟩,⟨(R u126 Z1545 126),Z5253,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2415,Z5802,Z2415,Z2415⟩,⟨Z3437,Z6733,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3742,Z6859,(R u65 Z64 65)⟩,⟨Z859,(R Z4708 u127 127),Z7474,Z859⟩,⟨(R u52 Z1832 52),Z5403,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2668 52),Z6032,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4014,(R Z6985 u99 99),(R u71 Z319 71)⟩,⟨Z1082,Z4874,Z7677,Z1082⟩,⟨(R Z2052 u38 38),Z5591,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z2926 u116 116) u118 118),Z6328,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R u27 Z496 27),Z4303,(R (R Z7138 u31 31) u99 99),(R u27 Z496 27)⟩,⟨Z1235,(R (R Z5015 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2259,Z5702,Z2259,Z2259⟩,⟨(R u126 Z3304 126),(R Z6580 u31 31),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4556 u42 42) u106 106),(R Z7273 u99 99),(R u46 Z670 46)⟩,⟨(R u92 Z1638 92),Z5296,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u46 Z2458 46),Z5829,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3503,Z6752,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3799,Z6884,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),Z4771,(R Z7535 u31 31),(R u84 Z903 84)⟩,⟨Z1871,(R Z5515 u93 93),Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),Z6092,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4084 u42 42) u106 106),Z7040,(R u7 Z341 7)⟩,⟨(R Z1124 u118 118),Z4896,(R Z7770 u31 31),(R Z1124 u118 118)⟩,⟨Z2074,Z5619,Z2074,Z2074⟩,⟨(R u121 Z2956 121),Z6398,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z555,(R Z4396 u93 93),Z7162,Z555⟩,⟨(R u92 Z1316 92),Z5044,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R Z2290 u106 106),(R (R Z5763 u42 42) u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3337,(R Z6638 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4583 u42 42) u106 106),Z7314,(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R Z5334 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2499,Z5850,Z2499,Z2499⟩,⟨Z3548,Z6780,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z6810,(R u65 Z19 65)⟩,⟨Z797,(R Z4648 u127 127),(R Z7402 u31 31),Z797⟩,⟨(R Z1762 u106 106),Z5360,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2551 121),Z5954,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3858,Z6911,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4822 u93 93),(R Z7605 u99 99),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z5552 u93 93),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨Z2840,(R Z6198 u31 31),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z398 1),Z4207,Z7069,(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R Z4951 u127 127),(R Z7800 u99 99),(R u71 Z1174 71)⟩,⟨Z2196,(R Z5646 u127 127),Z2196,Z2196⟩,⟨(R u57 Z3032 57),Z6450,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u92 Z588 92),Z4450,Z7211,(R u92 Z588 92)⟩,⟨(R u92 Z1439 92),(R Z5227 u93 93),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5783 u42 42) u106 106),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3412,Z6719,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3668,Z6834,Z35⟩,⟨(R u1 Z825 1),Z4684,(R Z7456 u31 31),(R u1 Z825 1)⟩,⟨Z1819,(R Z5389 u127 127),Z1819,Z1819⟩,⟨(R u52 Z2623 52),(R Z6002 u99 99),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z294,Z3907,Z6953,Z294⟩,⟨Z1050,(R (R Z4860 u42 42) u106 106),(R Z7654 u31 31),Z1050⟩,⟨(R u71 Z2012 71),(R (R Z5576 u93 93) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2877 u127 127),Z6276,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z467,(R Z4252 u127 127),(R Z7100 u99 99),Z467⟩,⟨(R u84 Z1215 84),Z4986,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2237 u99 99),Z5688,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u126 Z3199 126),Z6510,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4486,(R (R Z7258 u31 31) u99 99),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),(R (R Z5269 u42 42) u106 106),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127)⟩,⟨Z2428,Z5812,Z2428,Z2428⟩,⟨Z3446,Z6737,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3754,(R Z6864 u99 99),(R u65 Z68 65)⟩,⟨Z881,Z4724,Z7480,Z881⟩,⟨Z1836,Z5409,Z1836,Z1836⟩,⟨(R u52 Z2674 52),Z6050,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 Z326 71),Z4030,(R Z7003 u31 31),(R u71 Z326 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4881,(R Z7702 u31 31),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z2057 102),(R Z5597 u127 127),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z2939 57),Z6348,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z515,(R Z4311 u127 127),(R Z7142 u31 31),Z515⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z5019 u42 42) u106 106),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2266 u42 42),(R Z5706 u127 127),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3317,(R Z6598 u31 31),Z3317,Z3317⟩⟩,⟨⟨Z681,(R (R Z4564 u42 42) u106 106),Z7278,Z681⟩,⟨Z1642,(R Z5302 u127 127),Z1642,Z1642⟩,⟨(R u46 Z2467 46),Z5833,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3519,(R Z6757 u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z163,Z3805,Z6888,Z163⟩,⟨Z908,Z4779,(R Z7548 u99 99),Z908⟩,⟨(R Z1895 u38 38),(R Z5519 u93 93),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2758,Z6114,Z2758,Z2758⟩⟩,⟨⟨Z360,Z4094,(R Z7046 u99 99),Z360⟩,⟨(R Z1128 u118 118),(R Z4900 u127 127),(R (R Z7776 u31 31) u99 99),(R Z1128 u118 118)⟩,⟨Z2083,Z5627,Z2083,Z2083⟩,⟨(R u121 Z2960 121),Z6408,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z564,(R Z4407 u93 93),(R Z7181 u99 99),Z564⟩,⟨(R u92 Z1328 92),(R Z5050 u127 127),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2294 u106 106),(R (R (R Z5767 u42 42) u106 106) u127 127),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3352,(R Z6652 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),Z4594,(R Z7336 u99 99),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5338 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2503 u110 110),Z5854,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3564,Z6785,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,Z6790,(R u1 Z5 1)⟩,⟨Z771,Z4614,(R (R Z7363 u31 31) u99 99),Z771⟩,⟨Z1712,Z5345,Z1712,Z1712⟩,⟨(R u57 Z2512 57),(R Z5859 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u84 Z184 84),Z3823,(R Z6894 u99 99),(R u84 Z184 84)⟩,⟨(R u27 Z932 27),Z4787,(R Z7569 u31 31),(R u27 Z932 27)⟩,⟨(R u102 Z1903 102),(R Z5525 u93 93),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2769 u118 118),Z6138,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u71 Z365 71),Z4108,Z7052,(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),Z4931,(R Z7782 u31 31),(R u7 Z1141 7)⟩,⟨(R Z2105 u42 42),Z5633,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6424 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z574,(R Z4414 u93 93),(R Z7195 u99 99),Z574⟩,⟨(R (R (R u27 Z1362 27) u28 28) u31 31),Z5195,(R (R (R u27 Z1362 27) u28 28) u31 31),(R (R (R u27 Z1362 27) u28 28) u31 31)⟩,⟨(R u46 Z2302 46),(R (R Z5772 u42 42) u106 106),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3372,Z6672,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3633,Z6815,(R u65 Z24 65)⟩,⟨Z803,Z4656,(R Z7416 u99 99),Z803⟩,⟨Z1773,(R (R Z5375 u42 42) u106 106),Z1773,Z1773⟩,⟨(R (R Z2585 u54 54) u58 58),Z5970,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z270 u38 38),Z3864,(R Z6923 u31 31),(R Z270 u38 38)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4832,(R Z7615 u99 99),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1984 7),(R Z5563 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2854,Z6212,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z422 65),Z4224,Z7076,(R u65 Z422 65)⟩,⟨Z1196,(R Z4972 u93 93),(R Z7819 u99 99),Z1196⟩,⟨Z2207,(R (R Z5663 u42 42) u106 106),Z2207,Z2207⟩,⟨(R u121 Z3058 121),Z6470,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z594,Z4462,Z7223,Z594⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5241,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2402,(R (R (R Z5788 u42 42) u106 106) u127 127),Z2402,Z2402⟩,⟨Z3422,Z6725,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R Z6851 u31 31),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R Z4692 u127 127),Z7463,(R u65 Z845 65)⟩,⟨(R u52 Z1824 52),Z5395,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6012,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3982,Z6965,(R u7 Z306 7)⟩,⟨Z1072,(R (R Z4865 u42 42) u106 106),(R Z7667 u99 99),Z1072⟩,⟨(R Z2024 u99 99),(R Z5582 u93 93),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u52 Z2897 52),Z6304,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z487,(R (R Z4274 u42 42) u106 106),Z7112,Z487⟩,⟨Z1222,Z4994,Z1222,Z1222⟩,⟨Z2242,Z5695,Z2242,Z2242⟩,⟨(R (R Z3232 u61 61) u64 64),Z6520,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z654,Z4504,(R Z7264 u31 31),Z654⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5274 u42 42) u106 106),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5818,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3472,Z6743,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z6870,Z88⟩,⟨(R Z888 u20 20),Z4739,(R Z7503 u31 31),(R Z888 u20 20)⟩,⟨Z1859,Z5415,Z1859,Z1859⟩,⟨(R u52 (R Z2688 u20 20) 52),(R Z6066 u31 31),(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨Z334,Z4044,(R Z7017 u99 99),Z334⟩,⟨Z1107,(R Z4888 u127 127),Z7719,Z1107⟩,⟨(R u102 Z2067 102),(R (R Z5612 u42 42) u106 106),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2949 121),Z6360,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z4383 u42 42) u93 93) u106 106),(R Z7153 u99 99),(R (R Z545 u79 79) u91 91)⟩,⟨Z1288,Z5033,Z1288,Z1288⟩,⟨Z2276,(R (R Z5756 u42 42) u106 106),Z2276,Z2276⟩,⟨Z3322,Z6612,Z3322,Z3322⟩⟩,⟨⟨Z692,(R (R Z4570 u42 42) u106 106),Z7295,Z692⟩,⟨(R u92 Z1650 92),Z5308,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2486,Z5840,Z2486,Z2486⟩,⟨Z3527,Z6763,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z6798,(R u1 Z12 1)⟩,⟨Z778,Z4627,Z7371,Z778⟩,⟨(R u102 Z1739 102),Z5350,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2538 121),Z5864,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z194,Z3830,Z6898,Z194⟩,⟨(R u84 Z950 84),Z4793,Z7577,(R u84 Z950 84)⟩,⟨Z1923,(R (R (R Z5544 u42 42) u93 93) u106 106),Z1923,Z1923⟩,⟨Z2826,Z6154,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z369 71),Z4114,Z7057,(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),(R (R Z4942 u42 42) u106 106),(R Z7787 u31 31),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z5638,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),Z6432,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z579,Z4422,Z7199,Z579⟩,⟨(R (R (R u27 Z1366 27) u28 28) u31 31),Z5200,(R (R (R u27 Z1366 27) u28 28) u31 31),(R (R (R u27 Z1366 27) u28 28) u31 31)⟩,⟨Z2334,(R (R Z5776 u42 42) u106 106),Z2334,Z2334⟩,⟨Z3382,Z6708,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R Z6822 u99 99),(R u65 Z28 65)⟩,⟨(R Z807 u79 79),Z4667,Z7420,(R Z807 u79 79)⟩,⟨Z1782,(R (R Z5379 u42 42) u106 106),Z1782,Z1782⟩,⟨(R Z2611 u118 118),Z5982,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z287,Z3880,Z6933,Z287⟩,⟨Z1032,(R (R Z4839 u42 42) u106 106),Z7624,Z1032⟩,⟨(R u7 Z1992 7),(R Z5567 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,Z6244,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z430 65),Z4236,Z7081,(R u65 Z430 65)⟩,⟨(R Z1205 u20 20),(R Z4977 u93 93),(R Z7827 u99 99),(R Z1205 u20 20)⟩,⟨Z2216,(R (R Z5667 u42 42) u106 106),Z2216,Z2216⟩,⟨(R u92 Z3104 92),Z6490,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨Z605,(R (R Z4473 u42 42) u106 106),Z7232,Z605⟩,⟨(R u126 Z1541 126),Z5245,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2409,Z5798,Z2409,Z2409⟩,⟨Z3428,Z6730,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R Z6856 u99 99),(R u1 Z45 1)⟩,⟨(R u65 Z853 65),Z4702,(R Z7469 u99 99),(R u65 Z853 65)⟩,⟨(R u52 Z1828 52),Z5400,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6026,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4010 u42 42) u106 106),Z6976,(R u7 Z316 7)⟩,⟨Z1076,Z4869,Z7673,Z1076⟩,⟨Z2047,(R (R Z5588 u42 42) u106 106),Z2047,Z2047⟩,⟨Z2914,(R Z6316 u31 31),Z2914,Z2914⟩⟩,⟨⟨(R Z491 u106 106),Z4291,Z7122,(R Z491 u106 106)⟩,⟨(R u84 Z1227 84),(R (R Z5012 u42 42) u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2250,Z5699,Z2250,Z2250⟩,⟨(R u126 Z3301 126),(R Z6572 u31 31),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z663,(R (R Z4553 u42 42) u106 106),Z7268,Z663⟩,⟨(R u92 Z1633 92),Z5286,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2454,Z5825,Z2454,Z2454⟩,⟨Z3498,Z6749,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3783,Z6875,(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z4745,Z7516,Z897⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R (R Z5511 u42 42) u93 93) u106 106),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2719,Z6082,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z338 7),Z4076,Z7023,(R u7 Z338 7)⟩,⟨Z1114,Z4892,Z7729,Z1114⟩,⟨(R u102 Z2071 102),(R (R (R Z5616 u42 42) u106 106) u127 127),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2953 121),Z6378,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z550,(R Z4392 u93 93),Z7158,Z550⟩,⟨(R (R Z1312 u28 28) u58 58),Z5040,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2286,(R (R (R Z5760 u42 42) u106 106) u127 127),Z2286,Z2286⟩,⟨Z3326,Z6628,Z3326,Z3326⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4579 u42 42) u106 106),Z7301,(R Z702 u110 110)⟩,⟨Z1659,(R Z5312 u127 127),Z1659,Z1659⟩,⟨Z2490,(R Z5846 u127 127),Z2490,Z2490⟩,⟨Z3545,Z6773,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,Z6802,(R u1 Z16 1)⟩,⟨Z783,Z4636,Z7383,Z783⟩,⟨(R u102 Z1751 102),Z5356,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2547 121),Z5869,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3840,Z6905,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),(R Z4798 u127 127),(R Z7601 u31 31),(R u84 Z999 84)⟩,⟨(R u102 Z1963 102),(R (R (R Z5548 u42 42) u93 93) u106 106),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2834,Z6184,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z389 1),(R Z4199 u93 93),Z7064,(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z4947,(R Z7797 u99 99),(R u71 Z1169 71)⟩,⟨Z2190,(R Z5642 u127 127),Z2190,Z2190⟩,⟨(R u57 Z3029 57),Z6440,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u92 Z584 92),Z4445,Z7204,(R u92 Z584 92)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5206,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2345 u110 110),(R (R Z5780 u42 42) u106 106),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3388,Z6716,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,Z6831,(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z4681,Z7438,(R u1 Z814 1)⟩,⟨Z1790,Z5383,Z1790,Z1790⟩,⟨(R u52 Z2617 52),(R Z5994 u31 31),(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R u102 Z291 102),Z3884,Z6940,(R u102 Z291 102)⟩,⟨Z1046,Z4847,Z7637,Z1046⟩,⟨(R u7 Z1997 7),(R Z5573 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2874,(R Z6266 u99 99),Z2874,Z2874⟩⟩,⟨⟨Z452,Z4246,Z7089,Z452⟩,⟨Z1210,Z4983,Z7845,Z1210⟩,⟨Z2228,(R (R (R Z5671 u42 42) u106 106) u127 127),Z2228,Z2228⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6504,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z621,Z4478,Z7243,Z621⟩,⟨(R u126 Z1546 126),Z5256,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2418,Z5804,Z2418,Z2418⟩,⟨Z3441,Z6734,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3747,Z6860,(R u65 Z65 65)⟩,⟨Z864,Z4712,Z7475,Z864⟩,⟨Z1833,Z5405,Z1833,Z1833⟩,⟨(R u52 Z2669 52),Z6044,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z321 71),Z4022,Z6986,(R u71 Z321 71)⟩,⟨Z1088,(R Z4875 u127 127),(R (R Z7698 u31 31) u99 99),Z1088⟩,⟨(R Z2053 u38 38),Z5592,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z2927 u116 116) u118 118),Z6330,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u27 Z499 27),Z4304,(R Z7139 u31 31),(R u27 Z499 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5016 u42 42) u106 106),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2260,Z5703,Z2260,Z2260⟩,⟨(R u126 Z3305 126),(R Z6584 u31 31),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4558 u42 42) u106 106),(R Z7274 u99 99),(R Z673 u30 30)⟩,⟨(R u92 Z1639 92),Z5298,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2459,Z5830,Z2459,Z2459⟩,⟨Z3505,Z6753,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3800,Z6885,Z141⟩,⟨(R u84 Z904 84),(R (R Z4774 u42 42) u106 106),Z7540,(R u84 Z904 84)⟩,⟨Z1883,(R Z5516 u93 93),Z1883,Z1883⟩,⟨(R (R Z2741 u54 54) u61 61),Z6100,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4086,Z7041,(R u7 Z342 7)⟩,⟨(R Z1125 u118 118),(R Z4897 u127 127),(R Z7771 u31 31),(R Z1125 u118 118)⟩,⟨Z2075,(R Z5624 u127 127),Z2075,Z2075⟩,⟨(R u121 Z2957 121),Z6400,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z557,(R Z4399 u93 93),Z7169,Z557⟩,⟨(R u92 Z1317 92),Z5045,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2291 u106 106),(R (R Z5764 u42 42) u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3339,(R Z6642 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4584 u42 42) u106 106),(R Z7323 u31 31),(R u7 Z710 7)⟩,⟨(R u1 Z1677 1),(R Z5335 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2500,(R Z5851 u127 127),Z2500,Z2500⟩,⟨Z3550,Z6781,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z6811 u99 99),(R u65 Z20 65)⟩,⟨Z798,Z4649,Z7405,Z798⟩,⟨Z1767,Z5361,Z1767,Z1767⟩,⟨Z2556,Z5958,Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3859,Z6913,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4824 u93 93),Z7606,(R u92 (R u84 Z1007 84) 92)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5559 u93 93),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z2842,(R Z6200 u31 31),Z2842,Z2842⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4213 u42 42) u106 106),Z7070,(R u1 Z402 1)⟩,⟨(R u71 Z1175 71),(R Z4967 u93 93),(R Z7802 u99 99),(R u71 Z1175 71)⟩,⟨Z2198,Z5647,Z2198,Z2198⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6452,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u92 Z589 92),Z4452,(R Z7218 u31 31),(R u92 Z589 92)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5231 u93 93),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5784 u42 42) u106 106),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3413,Z6720,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,Z6835,(R u1 Z36 1)⟩,⟨(R u1 Z827 1),Z4686,(R Z7457 u31 31),(R u1 Z827 1)⟩,⟨Z1820,Z5390,Z1820,Z1820⟩,⟨Z2626,(R Z6004 u99 99),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z302 7),Z3947,Z6955,(R u7 Z302 7)⟩,⟨Z1053,(R (R Z4861 u42 42) u106 106),(R Z7655 u31 31),Z1053⟩,⟨(R u71 Z2013 71),(R Z5577 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2878,Z6292,Z2878,Z2878⟩⟩,⟨⟨Z472,(R Z4259 u93 93),Z7101,Z472⟩,⟨Z1217,Z4988,Z1217,Z1217⟩,⟨Z2238,Z5691,Z2238,Z2238⟩,⟨(R u126 Z3200 126),Z6512,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4494,(R Z7259 u31 31),(R Z650 u93 93)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5270 u42 42) u106 106),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2429,Z5814,Z2429,Z2429⟩,⟨Z3454,(R Z6739 u31 31),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R Z6865 u99 99),(R u65 Z69 65)⟩,⟨Z882,(R Z4726 u127 127),Z7483,Z882⟩,⟨(R u52 Z1837 52),Z5410,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2677 52),Z6054,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 Z328 71),Z4034,(R Z7005 u31 31),(R u71 Z328 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4883,Z7706,(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z2058 102),(R (R Z5608 u42 42) u106 106),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z2941 57),Z6350,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z523,(R Z4371 u93 93),(R Z7144 u31 31),Z523⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R (R Z5020 u42 42) u106 106) u127 127),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R Z2268 u42 42),(R Z5707 u127 127),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3318,(R Z6600 u31 31),Z3318,Z3318⟩⟩,⟨⟨Z683,(R (R Z4565 u42 42) u106 106),Z7279,Z683⟩,⟨(R u92 Z1643 92),Z5304,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u46 Z2469 46),Z5835,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3521,Z6758,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3806,Z6889,(R Z164 u20 20)⟩,⟨Z910,Z4781,(R Z7549 u99 99),Z910⟩,⟨Z1897,(R (R Z5520 u93 93) u127 127),Z1897,Z1897⟩,⟨Z2761,Z6118,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z361 71),Z4096,Z7047,(R u71 Z361 71)⟩,⟨Z1129,Z4901,(R (R Z7777 u31 31) u99 99),Z1129⟩,⟨(R u57 Z2095 57),Z5629,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),(R Z6414 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4408 u93 93),Z7182,(R Z569 u28 28)⟩,⟨Z1331,Z5052,Z1331,Z1331⟩,⟨Z2295,(R (R Z5768 u42 42) u106 106),Z2295,Z2295⟩,⟨Z3353,Z6654,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),Z4599,Z7337,(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R (R Z5339 u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2504 u110 110),Z5855,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3566,(R Z6786 u99 99),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,Z6794,(R u1 Z6 1)⟩,⟨Z774,(R Z4618 u127 127),(R Z7364 u31 31),Z774⟩,⟨(R Z1735 u38 38),Z5346,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2518 57),Z5860,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u84 Z186 84),Z3824,Z6895,(R u84 Z186 84)⟩,⟨(R u27 Z935 27),(R (R Z4789 u42 42) u106 106),(R Z7571 u99 99),(R u27 Z935 27)⟩,⟨(R u102 Z1905 102),(R Z5530 u93 93),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2770 u118 118),(R Z6142 u99 99),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u71 Z366 71),Z4110,Z7054,(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),Z4932,(R Z7783 u31 31),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),Z5634,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6426,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u92 Z575 92),(R Z4416 u93 93),Z7196,(R u92 Z575 92)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u31 31),Z5196,(R (R (R u27 Z1363 27) u28 28) u31 31),(R (R (R u27 Z1363 27) u28 28) u31 31)⟩,⟨(R u46 Z2304 46),(R (R (R Z5773 u42 42) u106 106) u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3373,Z6674,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3641,Z6817,(R u65 Z25 65)⟩,⟨Z804,Z4660,Z7417,Z804⟩,⟨Z1776,(R (R Z5376 u42 42) u106 106),Z1776,Z1776⟩,⟨Z2596,Z5972,Z2596,Z2596⟩⟩,⟨⟨(R Z271 u38 38),Z3866,(R Z6925 u99 99),(R Z271 u38 38)⟩,⟨Z1023,Z4833,Z7618,Z1023⟩,⟨(R u7 Z1986 7),(R Z5564 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2855,Z6216,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z424 65),Z4228,Z7077,(R u65 Z424 65)⟩,⟨Z1197,(R Z4973 u93 93),(R Z7822 u99 99),Z1197⟩,⟨Z2210,(R (R Z5664 u42 42) u106 106),Z2210,Z2210⟩,⟨Z3071,Z6472,Z3071,Z3071⟩⟩,⟨⟨Z599,Z4464,Z7224,Z599⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5242,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2404,Z5790,Z2404,Z2404⟩,⟨Z3424,Z6726,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3699,(R Z6852 u31 31),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),Z4696,Z7464,(R u65 Z847 65)⟩,⟨Z1825,(R Z5396 u127 127),Z1825,Z1825⟩,⟨(R Z2661 u116 116),Z6014,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3986,Z6968,(R u7 Z309 7)⟩,⟨(R Z1073 u93 93),(R (R Z4866 u42 42) u106 106),(R Z7668 u99 99),(R Z1073 u93 93)⟩,⟨Z2030,(R Z5584 u93 93),Z2030,Z2030⟩,⟨(R (R Z2902 u54 54) u64 64),Z6306,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4275 u42 42) u106 106),Z7114,(R Z488 u106 106)⟩,⟨Z1223,Z4995,Z1223,Z1223⟩,⟨Z2247,Z5696,Z2247,Z2247⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6524,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z656 46),Z4506,(R Z7265 u99 99),(R u46 Z656 46)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5275 u42 42) u106 106),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5820,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3488,Z6744,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3767,Z6871,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z891 84),(R (R Z4741 u42 42) u106 106),Z7506,(R u84 Z891 84)⟩,⟨Z1862,(R Z5416 u127 127),Z1862,Z1862⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z6068 u31 31),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4046 u127 127),(R Z7018 u99 99),(R u7 Z335 7)⟩,⟨Z1108,Z4889,Z7722,Z1108⟩,⟨(R u102 Z2068 102),(R (R Z5613 u42 42) u106 106),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2950 121),(R Z6368 u31 31),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z546,(R (R (R Z4384 u42 42) u93 93) u106 106),(R Z7154 u99 99),Z546⟩,⟨Z1296,Z5034,Z1296,Z1296⟩,⟨Z2277,(R (R Z5757 u42 42) u106 106),Z2277,Z2277⟩,⟨Z3323,Z6614,Z3323,Z3323⟩⟩,⟨⟨Z695,(R (R Z4571 u42 42) u106 106),Z7296,Z695⟩,⟨(R u92 Z1651 92),(R Z5309 u127 127),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2487,Z5841,Z2487,Z2487⟩,⟨Z3528,Z6764,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3593,(R Z6799 u99 99),(R u1 Z13 1)⟩,⟨Z779,Z4628,(R Z7377 u99 99),Z779⟩,⟨Z1741,(R Z5351 u127 127),Z1741,Z1741⟩,⟨(R u121 Z2541 121),Z5866,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,Z6900,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z969 u91 91),Z4794,Z7582,(R Z969 u91 91)⟩,⟨(R u102 Z1951 102),(R (R (R Z5545 u42 42) u93 93) u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2827,Z6168,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z370 71),Z4115,(R Z7059 u31 31),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),Z4943,(R Z7790 u31 31),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),Z5639,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),Z6434,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u92 Z580 92),(R (R Z4430 u42 42) u106 106),Z7201,(R u92 Z580 92)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5202,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2336,(R (R Z5777 u42 42) u106 106),Z2336,Z2336⟩,⟨Z3384,Z6713,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,Z6823,(R u65 Z29 65)⟩,⟨(R Z808 u79 79),(R Z4670 u127 127),(R Z7425 u31 31),(R Z808 u79 79)⟩,⟨Z1787,(R (R Z5380 u42 42) u106 106),Z1787,Z1787⟩,⟨(R (R Z2612 u116 116) u118 118),Z5984,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u102 Z288 102),Z3881,Z6934,(R u102 Z288 102)⟩,⟨Z1038,Z4840,Z7627,Z1038⟩,⟨(R u7 Z1993 7),(R Z5568 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,Z6248,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z431 65),Z4240,Z7083,(R u65 Z431 65)⟩,⟨(R Z1207 u20 20),(R (R Z4978 u93 93) u127 127),(R Z7829 u99 99),(R Z1207 u20 20)⟩,⟨Z2219,(R (R Z5668 u42 42) u106 106),Z2219,Z2219⟩,⟨(R u92 Z3107 92),Z6492,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z609,(R (R Z4474 u42 42) u106 106),Z7234,Z609⟩,⟨(R u126 Z1542 126),(R Z5246 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2412,Z5799,Z2412,Z2412⟩,⟨Z3430,Z6731,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,Z6857,(R u65 Z62 65)⟩,⟨(R u65 Z854 65),Z4704,(R Z7470 u99 99),(R u65 Z854 65)⟩,⟨(R u52 Z1830 52),Z5401,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2665 u99 99),Z6028,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4011 u42 42) u106 106),Z6978,(R u7 Z317 7)⟩,⟨Z1077,Z4870,Z7674,Z1077⟩,⟨Z2048,Z5589,Z2048,Z2048⟩,⟨Z2924,Z6318,Z2924,Z2924⟩⟩,⟨⟨(R Z492 u106 106),Z4300,Z7124,(R Z492 u106 106)⟩,⟨Z1228,(R (R Z5013 u42 42) u106 106),Z1228,Z1228⟩,⟨Z2251,Z5700,Z2251,Z2251⟩,⟨(R u126 Z3302 126),(R (R Z6576 u31 31) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4554 u42 42) u106 106),Z7269,(R u46 Z665 46)⟩,⟨Z1635,Z5287,Z1635,Z1635⟩,⟨(R u46 Z2455 46),Z5826,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3500,Z6750,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3793,Z6878,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),Z4749,Z7518,(R u84 Z901 84)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5513 u93 93),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2732,Z6084,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4082 u42 42) u106 106),Z7038,(R u7 Z339 7)⟩,⟨Z1116,(R Z4893 u127 127),Z7731,Z1116⟩,⟨(R u102 Z2072 102),Z5617,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2954 121),Z6380,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z551,(R Z4393 u93 93),Z7159,Z551⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5041 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2287,(R (R Z5761 u42 42) u106 106),Z2287,Z2287⟩,⟨Z3333,(R Z6632 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4580 u42 42) u106 106),Z7303,(R Z703 u110 110)⟩,⟨(R u1 Z1663 1),(R Z5328 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2497,Z5847,Z2497,Z2497⟩,⟨Z3546,Z6775,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3614,Z6806,(R u1 Z17 1)⟩,⟨Z795,Z4640,Z7384,Z795⟩,⟨Z1754,Z5357,Z1754,Z1754⟩,⟨(R u121 Z2548 121),(R Z5871 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3841,Z6906,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4814 u93 93),(R Z7602 u31 31),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R Z5549 u42 42) u93 93) u106 106),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨Z2836,Z6190,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z392 1),(R Z4200 u93 93),Z7067,(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),Z4949,(R Z7798 u99 99),(R u71 Z1171 71)⟩,⟨Z2193,Z5643,Z2193,Z2193⟩,⟨(R u57 Z3030 57),Z6446,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u92 Z586 92),Z4447,(R Z7208 u99 99),(R u92 Z586 92)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5207 u127 127),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R Z2346 u110 110),(R (R Z5781 u42 42) u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3390,Z6717,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3663,(R Z6832 u99 99),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z4682,Z7440,(R u1 Z817 1)⟩,⟨Z1791,Z5384,Z1791,Z1791⟩,⟨(R u52 Z2619 52),(R Z5996 u31 31),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u102 Z292 102),Z3885,Z6942,(R u102 Z292 102)⟩,⟨Z1047,(R Z4848 u127 127),Z7639,Z1047⟩,⟨Z1998,(R Z5574 u93 93),Z1998,Z1998⟩,⟨(R Z2875 u127 127),(R Z6268 u99 99),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z461,Z4248,Z7091,Z461⟩,⟨Z1212,Z4984,Z1212,Z1212⟩,⟨Z2234,Z5673,Z2234,Z2234⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6506 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z632,Z4482,Z7244,Z632⟩,⟨(R Z1547 u93 93),(R Z5257 u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2420,Z5808,Z2420,Z2420⟩,⟨Z3443,Z6735,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3752,Z6862,(R u65 Z66 65)⟩,⟨Z869,Z4716,Z7476,Z869⟩,⟨(R u52 Z1834 52),Z5406,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2671 52),Z6046,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z322 71),Z4026,Z6987,(R u71 Z322 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4876,(R Z7699 u31 31),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2055,Z5593,Z2055,Z2055⟩,⟨(R Z2928 u118 118),Z6332,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R u27 Z503 27),Z4306,(R Z7140 u31 31),(R u27 Z503 27)⟩,⟨(R u57 Z1242 57),(R (R Z5017 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2261,(R Z5704 u127 127),Z2261,Z2261⟩,⟨(R u126 Z3306 126),(R Z6588 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z679,(R (R Z4560 u42 42) u106 106),(R Z7275 u99 99),Z679⟩,⟨Z1640,Z5299,Z1640,Z1640⟩,⟨Z2461,(R Z5831 u127 127),Z2461,Z2461⟩,⟨Z3506,(R Z6755 u31 31),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z159,Z3801,Z6886,Z159⟩,⟨(R u84 Z905 84),Z4775,(R Z7546 u99 99),(R u84 Z905 84)⟩,⟨(R Z1893 u38 38),(R Z5517 u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6102,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4088,Z7042,(R u7 Z343 7)⟩,⟨(R Z1126 u118 118),Z4898,(R Z7772 u31 31),(R Z1126 u118 118)⟩,⟨Z2076,Z5625,Z2076,Z2076⟩,⟨(R u121 Z2958 121),Z6404,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z559,(R Z4404 u93 93),Z7174,Z559⟩,⟨(R u92 Z1325 92),Z5048,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R Z2292 u106 106),(R (R Z5765 u42 42) u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3341,(R Z6644 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4586 u42 42) u106 106) u127 127),(R Z7325 u99 99),(R u7 Z714 7)⟩,⟨(R u1 Z1678 1),(R Z5336 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2501 u110 110),(R Z5852 u127 127),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3551,Z6782,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,Z6812,(R u65 Z21 65)⟩,⟨Z799,Z4650,Z7407,Z799⟩,⟨Z1768,(R Z5362 u127 127),Z1768,Z1768⟩,⟨Z2560,Z5962,Z2560,Z2560⟩⟩,⟨⟨Z247,Z3860,Z6917,Z247⟩,⟨(R u84 Z1008 84),Z4826,(R Z7612 u99 99),(R u84 Z1008 84)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z5560 u93 93),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨Z2843,Z6202,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4214 u42 42) u106 106),Z7071,(R u65 Z415 65)⟩,⟨Z1177,(R (R (R Z4969 u42 42) u93 93) u106 106),Z7804,Z1177⟩,⟨Z2200,Z5648,Z2200,Z2200⟩,⟨(R u57 (R u27 Z3034 27) 57),(R Z6460 u31 31),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨Z590,Z4456,(R Z7220 u99 99),Z590⟩,⟨(R u92 (R Z1443 u91 91) 92),(R (R Z5234 u93 93) u127 127),(R u92 (R Z1443 u91 91) 92),(R u92 (R Z1443 u91 91) 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R (R Z5785 u42 42) u106 106) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3415,(R Z6722 u31 31),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,(R Z6848 u31 31),(R u1 Z37 1)⟩,⟨(R u1 Z830 1),Z4688,(R Z7460 u31 31),(R u1 Z830 1)⟩,⟨(R u52 Z1821 52),Z5391,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2632,Z6006,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z303 7),Z3955,Z6959,(R u7 Z303 7)⟩,⟨Z1056,(R (R Z4862 u42 42) u106 106),(R Z7656 u31 31),Z1056⟩,⟨(R u71 Z2018 71),(R Z5578 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u52 Z2884 52),Z6294,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z477,Z4263,Z7104,Z477⟩,⟨(R u84 Z1219 84),Z4989,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2239 u99 99),(R Z5692 u127 127),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u126 Z3203 126),Z6514,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4496,(R Z7260 u31 31),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R Z5271 u42 42) u106 106),(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨Z2432,(R Z5815 u127 127),Z2432,Z2432⟩,⟨Z3469,Z6740,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R Z6866 u99 99),(R u65 Z70 65)⟩,⟨Z884,(R Z4728 u127 127),(R Z7492 u31 31),Z884⟩,⟨(R u52 Z1838 52),(R Z5411 u127 127),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2678 52),Z6056,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u71 Z329 71),Z4036,(R Z7009 u99 99),(R u71 Z329 71)⟩,⟨Z1103,Z4884,(R Z7712 u99 99),Z1103⟩,⟨(R u102 Z2059 102),(R (R Z5609 u42 42) u106 106),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z2945 57),Z6354,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4372 u93 93),(R Z7145 u99 99),(R (R Z540 u79 79) u91 91)⟩,⟨(R u121 Z1270 121),Z5026,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2273,(R (R Z5753 u42 42) u106 106),Z2273,Z2273⟩,⟨Z3319,(R Z6602 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z686,(R (R Z4566 u42 42) u106 106),Z7284,Z686⟩,⟨(R u92 Z1644 92),Z5305,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2472,(R Z5836 u127 127),Z2472,Z2472⟩,⟨Z3522,Z6759,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3809,Z6890,(R Z165 u20 20)⟩,⟨Z915,Z4782,Z7552,Z915⟩,⟨(R u102 Z1899 102),(R (R (R Z5522 u42 42) u93 93) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2764,Z6126,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z362 71),Z4100,Z7048,(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R Z4903 u127 127),(R (R Z7778 u31 31) u99 99),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),Z5630,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2962 121),(R Z6416 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4410 u93 93),Z7189,(R Z571 u28 28)⟩,⟨Z1339,Z5054,Z1339,Z1339⟩,⟨(R u46 Z2296 46),(R (R Z5769 u42 42) u106 106),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3355,Z6656,Z3355,Z3355⟩⟩,⟨⟨Z758,Z4602,(R Z7344 u31 31),Z758⟩,⟨(R u65 Z1703 65),Z5340,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2506 u110 110),(R Z5856 u127 127),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3568,Z6787,Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39342 ok39342)
