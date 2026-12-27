import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s39558 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837764092583575563) (lf 7674728344649111994430) (lf 90117)) (node (lf 2751766537) (lf 8634058105779951190060) (lf 2751766537) (lf 2751766537)) (node (lf 114912724082829) (lf 1117024657037197412) (lf 114912724082829) (lf 114912724082829)) (node (lf 16108085478) (lf 7453115184498247565320) (lf 16108085478) (lf 16108085478))) (node (node (lf 90119) (lf 119853479051271) (lf 90119) (lf 90119)) (node (lf 7449468967) (lf 1080962874132430900) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486509076) (lf 1103503963892465676) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 25636487262) (lf 7231790286609372577804) (lf 25636487262) (lf 25636487262))) (node (node (lf 118757323341960) (lf 8634031075386093895708) (lf 118757323341960) (lf 118757323341960)) (node (lf 1414164371814629402) (lf 963875880085143616) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956382669815962) (lf 1103472079396962336) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227943) (lf 7231817312605183361044) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454621) (lf 8486457129393218813992) (lf 123708011454621) (lf 123708011454621)) (node (lf 954875284410613892) (lf 8486511196778003169364) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108012517094375590) (lf 1103486374122078256) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490139) (lf 7453367395972985421850) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 981883680853491723) (lf 7674737355146901635140) (lf 1409359877)) (node (lf 58827026571307) (lf 8633913994989921583156) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449747535) (lf 1130491476527284232) (lf 7449747535) (lf 7449747535)) (node (lf 132506990543024) (lf 6272613635771236352008) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1812111379) (lf 1053968763756265483) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607913) (lf 8855301948771138011194) (lf 132504104607913) (lf 132504104607913)) (node (lf 122610110881991) (lf 1130507970007253012) (lf 122610110881991) (lf 122610110881991)) (node (lf 3383707) (lf 7305604284502109274124) (lf 3383707) (lf 3383707))) (node (node (lf 120407060603027) (lf 9150593952646429409308) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592303) (lf 1080969471202197568) (lf 4362592303) (lf 4362592303)) (node (lf 123160269373654) (lf 1130525562998865952) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260721) (lf 7453340371076686266388) (lf 3260721) (lf 3260721))) (node (node (lf 8338730055520019054755) (lf 8634085125178692206632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973270597) (lf 8486484176279750525014) (lf 5973270597) (lf 5973270597)) (node (lf 8120999977) (lf 1103492972131467326) (lf 8120999977) (lf 8120999977)) (node (lf 3359083) (lf 7674755349754201849888) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221666949) (lf 1080966172666970123) (lf 13221666949) (lf 13221666949)) (node (lf 128655344099490) (lf 8486421107193269551156) (lf 128655344099490) (lf 128655344099490)) (node (lf 6510223377) (lf 1130514566271811592) (lf 6510223377) (lf 6510223377)) (node (lf 2056419) (lf 8781397851398063046664) (lf 2056419) (lf 2056419))) (node (node (lf 14295408787) (lf 8043555121041219354652) (lf 14295408787) (lf 14295408787)) (node (lf 837768498751226002) (lf 8265123232001670463546) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6510288983) (lf 1103473178237517846) (lf 6510288983) (lf 6510288983)) (node (lf 3178773) (lf 7453232280287582666764) (lf 3178773) (lf 3178773))) (node (node (lf 88521223397517) (lf 9150359772062875484200) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115624206496) (lf 8265105227498765598796) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709958062240) (lf 1130525563267301412) (lf 123709958062240) (lf 123709958062240)) (node (lf 3408193) (lf 7305766419586253045782) (lf 3408193) (lf 3408193))) (node (node (lf 99517145063557) (lf 8633886968994110799916) (lf 99517145063557) (lf 99517145063557)) (node (lf 5973352457) (lf 9150639020528540401750) (lf 5973352457) (lf 5973352457)) (node (lf 131407411765419) (lf 1130525565414785092) (lf 131407411765419) (lf 131407411765419)) (node (lf 3187075) (lf 7969903257133114802212) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42333143932933) (lf 112156897542155) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390243469) (lf 8634040095779488186420) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 1130493675819008012) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 8191246156226359771144) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659603) (lf 837755299309240348) (lf 5838659603) (lf 5838659603)) (node (lf 4228177943) (lf 9150666026733141884986) (lf 4228177943) (lf 4228177943)) (node (lf 1117015867454570708) (lf 1130534358420930582) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3391773) (lf 8191210129628363997196) (lf 3391773) (lf 3391773))) (node (node (lf 1826967) (lf 9150422822457658785832) (lf 1826967) (lf 1826967)) (node (lf 15235342531) (lf 9150621000632472748108) (lf 15235342531) (lf 15235342531)) (node (lf 6778560549) (lf 1103503965637296166) (lf 6778560549) (lf 6778560549)) (node (lf 3178833) (lf 8191075029336124031002) (lf 3178833) (lf 3178833))) (node (node (lf 1384489) (lf 8486421102795223040044) (lf 1384489) (lf 1384489)) (node (lf 129207314784459) (lf 9150666044325327929434) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211051) (lf 1130534361910591562) (lf 7584211051) (lf 7584211051)) (node (lf 756690501989793803) (lf 7453277332776530870314) (lf 756690501989793803) (lf 756690501989793803))))) (node (node (node (node (lf 548883) (lf 94564711235595) (lf 7453376422963449479230) (lf 548883)) (node (lf 335881) (lf 8634085127377715462188) (lf 335881) (lf 335881)) (node (lf 130306155323589) (lf 137998776573974) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584210993) (lf 5903624711100845686792) (lf 7584210993) (lf 7584210993))) (node (node (lf 1140957193) (lf 1053962166686400523) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672361) (lf 9150620987438333214772) (lf 62125695672361) (lf 62125695672361)) (node (lf 9002984002601856041108) (lf 1103464382010146836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162371) (lf 7969660049559096819724) (lf 3162371) (lf 3162371))) (node (node (lf 32437539397651) (lf 8486466129995403804700) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911276715) (lf 9150548936441364922432) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338139) (lf 1103478676466827296) (lf 6510338139) (lf 6510338139)) (node (lf 3244331) (lf 6493974571253223391252) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 963862685945610280) (lf 2886000675) (lf 2886000675)) (node (lf 116561924366468) (lf 1035944469373681748) (lf 116561924366468) (lf 116561924366468)) (node (lf 8121016421) (lf 1130512369932877872) (lf 8121016421) (lf 8121016421)) (node (lf 3342687) (lf 7453223284083444187168) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483134469) (lf 1080962874132037643) (lf 7969903274725300846660) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 7896071253637961613364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 1103475376321282056) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 7674566185375712411656) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 1117021358502264843) (lf 10403094675) (lf 10403094675)) (node (lf 131954281685160) (lf 8633995063081749282874) (lf 131954281685160) (lf 131954281685160)) (node (lf 135804653068487) (lf 1130514567077117972) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260681) (lf 8191048000041778364428) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868947) (lf 1116978477548732444) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575611) (lf 9150620994035402981440) (lf 12953575611) (lf 12953575611)) (node (lf 53332689952801) (lf 1130496975964553252) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 7674755343157132083220) (lf 3473717) (lf 3473717))) (node (node (lf 29140078370853) (lf 1053934678895788072) (lf 29140078370853) (lf 29140078370853)) (node (lf 663623) (lf 1008923970986836054) (lf 663623) (lf 663623)) (node (lf 925737) (lf 1130522266477199422) (lf 925737) (lf 925737)) (node (lf 3506539) (lf 7231871364596804927524) (lf 3506539) (lf 3506539)))) (node (node (node (lf 319495) (lf 963875879145439243) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 7896161325630509187124) (lf 24741897609229) (lf 24741897609229)) (node (lf 15034097868) (lf 1103503963624030216) (lf 15034097868) (lf 15034097868)) (node (lf 1859763) (lf 7305766411889671651336) (lf 1859763) (lf 1859763))) (node (node (lf 10537312389) (lf 7822230220953321111580) (lf 10537312389) (lf 10537312389)) (node (lf 11363716796102272647188) (lf 8486511182484352008250) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769429) (lf 1130500273559961622) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293461) (lf 7305676342096147333132) (lf 3293461) (lf 3293461))) (node (node (lf 87971467575444) (lf 7896017203845363302440) (lf 87971467575444) (lf 87971467575444)) (node (lf 5033730115) (lf 8265123241897275113548) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 1103486373450989606) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 7305793441184017317910) (lf 3162439) (lf 3162439))) (node (node (lf 774711505958748292) (lf 837764095402262572) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 50033081294923) (lf 8634085152666482901082) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224444023324234301610) (lf 1103496271203270726) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3416479) (lf 8191147093527231856678) (lf 3416479) (lf 3416479)))) (node (node (node (lf 81000834017446539126980612) (lf 1117004865827602443) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 981883681524891700) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698602707) (lf 1130500272888872972) (lf 14698602707) (lf 14698602707)) (node (lf 991321) (lf 8781559980984648679432) (lf 991321) (lf 991321))) (node (node (lf 10134659209) (lf 8043645193033766928412) (lf 10134659209) (lf 10134659209)) (node (lf 532521) (lf 918839883811356736) (lf 532521) (lf 532521)) (node (lf 50033349713947) (lf 1130494776270176282) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522845) (lf 8191237151226128269324) (lf 3522845) (lf 3522845))) (node (node (lf 53330676293661) (lf 864783494143279144) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 8265105231896812109908) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 1130500274902138922) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 7231889373497756303386) (lf 3424597) (lf 3424597))) (node (node (lf 2751782949) (lf 8265096202707324796972) (lf 2751782949) (lf 2751782949)) (node (lf 128657491853515) (lf 1117015860944076896) (lf 128657491853515) (lf 128657491853515)) (node (lf 62129856897103) (lf 1130534362313244752) (lf 62129856897103) (lf 62129856897103)) (node (lf 85768618082315) (lf 7969849217236121141290) (lf 85768618082315) (lf 85768618082315))))) (node (node (node (node (lf 1335429) (lf 1080958476085461003) (lf 8781541996272953114686) (lf 1335429)) (node (lf 97318121808009) (lf 1080958476085919788) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062963875027697860) (lf 138003608412254) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507192107217) (lf 7674521149379438624776) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2214731785) (lf 1035951066443415563) (lf 2214731785) (lf 2214731785)) (node (lf 91880723694654925561987088) (lf 7527136375461634375738) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106587159) (lf 1130491477332590612) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227907) (lf 7010438364923710062604) (lf 3227907) (lf 3227907))) (node (node (lf 10404224881745549475850) (lf 8265123215508996046876) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1126004372998078618) (lf 8855419045659984740416) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909938767) (lf 1103489671583268896) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391789) (lf 7453205263087864905748) (lf 3391789) (lf 3391789))) (node (node (lf 11476967587) (lf 9150548923247225389096) (lf 11476967587) (lf 11476967587)) (node (lf 56630151012419) (lf 8634112170965712289876) (lf 56630151012419) (lf 56630151012419)) (node (lf 925799) (lf 999895882152001584) (lf 925799) (lf 925799)) (node (lf 3490145) (lf 7231979448788838760480) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9463472261) (lf 864793387331960843) (lf 7674755370644922777670) (lf 9463472261)) (node (lf 102815948431523) (lf 8486367063997741006900) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750412365) (lf 1103486371437723656) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056437) (lf 7453223270889304653832) (lf 2056437) (lf 2056437))) (node (node (lf 7748434236364146507923) (lf 6862945485923151052828) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 8265096210403906191418) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 1130525562193559572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244301) (lf 7305631306099873546252) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 8855491083462813499420) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592289) (lf 7896161338824648720460) (lf 4362592289) (lf 4362592289)) (node (lf 1585320401457250336) (lf 1103489671851704356) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227961) (lf 7453205264187376533526) (lf 3227961) (lf 3227961))) (node (node (lf 55528894275589) (lf 9150620980841263448104) (lf 55528894275589) (lf 55528894275589)) (node (lf 581641) (lf 9150593984532266614870) (lf 581641) (lf 581641)) (node (lf 61030076604459) (lf 1103490773510832196) (lf 61030076604459) (lf 61030076604459)) (node (lf 3482023) (lf 7231979450987862016036) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740061023700435124228) (lf 1053947873035026439) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1351104630041640972) (lf 8486457135990288580660) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728595) (lf 666609718516678668) (lf 1728595) (lf 1728595)) (node (lf 991349) (lf 7305793433487435923464) (lf 991349) (lf 991349))) (node (node (lf 14295408773) (lf 810733701544968220) (lf 14295408773) (lf 14295408773)) (node (lf 1098977826827436180) (lf 1053944574500438074) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762043093) (lf 1130511268676403222) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277079) (lf 8191120057635816423436) (lf 3277079) (lf 3277079))) (node (node (lf 1319067) (lf 8633886966795087544360) (lf 1319067) (lf 1319067)) (node (lf 6644392003) (lf 8855419052257054507084) (lf 6644392003) (lf 6644392003)) (node (lf 6913024067) (lf 1103490771497566246) (lf 6913024067) (lf 6913024067)) (node (lf 3162443) (lf 8191264178321450680342) (lf 3162443) (lf 3162443))) (node (node (lf 2751782947) (lf 7896071249239915102252) (lf 2751782947) (lf 2751782947)) (node (lf 58829979639883) (lf 1053962166686482522) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726093) (lf 1130525565549002822) (lf 15906726093) (lf 15906726093)) (node (lf 3539325) (lf 7305793449980110340134) (lf 3539325) (lf 3539325)))) (node (node (node (lf 112711552966797) (lf 1035944469373550603) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 9150566944242804670516) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 1130511268005314572) (lf 14698569875) (lf 14698569875)) (node (lf 2056427) (lf 5534689831825006821388) (lf 2056427) (lf 2056427))) (node (node (lf 14563860617) (lf 7896125283639350624284) (lf 14563860617) (lf 14563860617)) (node (lf 8120606761) (lf 8043735284817523802176) (lf 8120606761) (lf 8120606761)) (node (lf 1558295504352788506) (lf 1130507970409906202) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277089) (lf 8781541968785162420236) (lf 3277089) (lf 3277089))) (node (node (lf 1297089473536073744) (lf 7822338313941447966760) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 5704884293) (lf 9150548947436481200212) (lf 5704884293) (lf 5704884293)) (node (lf 127008828350631) (lf 1103490771766001706) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359063) (lf 8191120065332397817882) (lf 3359063) (lf 3359063))) (node (node (lf 2751782921) (lf 8855392013067104190508) (lf 2751782921) (lf 2751782921)) (node (lf 42336231399437) (lf 8855491120846208843872) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960527) (lf 1130534363252768862) (lf 7449960527) (lf 7449960527)) (node (lf 774711497837576203) (lf 7674755355251759988778) (lf 774711497837576203) (lf 774711497837576203))))) (node (node (node (node (lf 1597603) (lf 864790088797028363) (lf 8781560010671462629438) (lf 1597603)) (node (lf 96768366002312) (lf 9150638997438796218412) (lf 96768366002312) (lf 96768366002312)) (node (lf 1062963875027648652) (lf 1103464381204840456) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507124990160) (lf 7305604282303086018568) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5436088337) (lf 126450683117579) (lf 5436088337) (lf 5436088337)) (node (lf 91882494649641645356941328) (lf 8265006138411358617658) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 52232641372183) (lf 1103475377126588436) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 8781325796003048243212) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 8855419025868775440412) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 8634085138372831739968) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 1130514567882424352) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522861) (lf 8191093040436098662420) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 8634058103580927934504) (lf 12013854883) (lf 12013854883)) (node (lf 15436669122) (lf 9150639019429028773972) (lf 15436669122) (lf 15436669122)) (node (lf 8121098341) (lf 1103489673596534846) (lf 8121098341) (lf 8121098341)) (node (lf 3424613) (lf 7305793446681575456800) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000375941) (lf 981886979388424203) (lf 8781623065464292442182) (lf 10000375941)) (node (lf 102266125508770) (lf 7822338320538517733428) (lf 102266125508770) (lf 102266125508770)) (node (lf 6510223437) (lf 1103490769484300296) (lf 6510223437) (lf 6510223437)) (node (lf 2056439) (lf 7010510420318724866056) (lf 2056439) (lf 2056439))) (node (node (lf 10182836931262867980292) (lf 8264898035527627112476) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170915) (lf 9150539925943575281722) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 1103469879702585366) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 7231862344203410636812) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635340) (lf 7895981175048344272936) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691323553) (lf 8634031101774372962380) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025179297) (lf 1130514568150859812) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473723) (lf 7453223278585886048278) (lf 3473723) (lf 3473723))) (node (node (lf 99517145063587) (lf 7822230229749414133804) (lf 99517145063587) (lf 99517145063587)) (node (lf 729157) (lf 1117010363385938006) (lf 729157) (lf 729157)) (node (lf 1630361895557480490) (lf 1103496271069052996) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3473779) (lf 8191210142822503530532) (lf 3473779) (lf 3473779)))) (node (node (node (lf 221195) (lf 1116998268757737479) (lf 221195) (lf 221195)) (node (lf 130304007577771) (lf 8043744285419708792884) (lf 130304007577771) (lf 130304007577771)) (node (lf 5704933395) (lf 1130488178260787212) (lf 5704933395) (lf 5704933395)) (node (lf 2040053) (lf 8191237149027105013768) (lf 2040053) (lf 2040053))) (node (node (lf 117110136348821) (lf 7084387479601361141788) (lf 117110136348821) (lf 117110136348821)) (node (lf 516119) (lf 8855473085556978401338) (lf 516119) (lf 516119)) (node (lf 16711885015) (lf 1130514567211335702) (lf 16711885015) (lf 16711885015)) (node (lf 3244315) (lf 7305766414088694906892) (lf 3244315) (lf 3244315))) (node (node (lf 1269911) (lf 8043618178033072422952) (lf 1269911) (lf 1269911)) (node (lf 14161584323) (lf 1035940071327170636) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 1130514568285077542) (lf 15772442819) (lf 15772442819)) (node (lf 3440973) (lf 7231844337501482516506) (lf 3440973) (lf 3440973))) (node (node (lf 126455112851618) (lf 8633941012189639344172) (lf 126455112851618) (lf 126455112851618)) (node (lf 99740291233317385855918090) (lf 8855473103149164445786) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 1130522267282505802) (lf 15906480301) (lf 15906480301)) (node (lf 3441023) (lf 7674755353052736733222) (lf 3441023) (lf 3441023)))) (node (node (node (lf 112161730035853) (lf 1008923970718318603) (lf 112161730035853) (lf 112161730035853)) (node (lf 3154468903) (lf 8855446060660679245876) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623812) (lf 936825696159399948) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056429) (lf 6124985642184786214924) (lf 2056429) (lf 2056429))) (node (node (lf 14563942537) (lf 8633995046589074866204) (lf 14563942537) (lf 14563942537)) (node (lf 34638576115739) (lf 8634031095177303195712) (lf 34638576115739) (lf 34638576115739)) (node (lf 1126021967331868874) (lf 1130514567479771162) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227941) (lf 8781559983183671934988) (lf 3227941) (lf 3227941))) (node (node (lf 1581217) (lf 9150503887250951602216) (lf 1581217) (lf 1581217)) (node (lf 55531042021381) (lf 8634058127770183745620) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805189808295) (lf 1130517867088445482) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 7453340374375221149722) (lf 3359067) (lf 3359067))) (node (node (lf 26940786647049) (lf 8634040091381441675308) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495239061920104460) (lf 1080990361923141732) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131957436268774) (lf 5903588682303826657288) (lf 131957436268774) (lf 131957436268774)) (node (lf 1008898681950502923) (lf 7969930285327948841008) (lf 1008898681950502923) (lf 1008898681950502923)))))) (node (node (node (node (node (lf 155653) (lf 864785690750451723) (lf 7969876249829001691198) (lf 155653)) (node (lf 3288670217) (lf 9150566939844758159404) (lf 3288670217) (lf 3288670217)) (node (lf 130305886871749) (lf 9150639029324633423974) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040935654) (lf 7674476113383164837896) (lf 16040935654) (lf 16040935654))) (node (node (lf 385035) (lf 119853479051275) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 1116991671688265780) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 1130525561656688652) (lf 119311307415701) (lf 119311307415701)) (node (lf 25636487230) (lf 7305577262904345001996) (lf 25636487230) (lf 25636487230))) (node (node (lf 118757994446984) (lf 9150539909450900865052) (lf 118757994446984) (lf 118757994446984)) (node (lf 1414164371814563866) (lf 8486466149786613104704) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1826911) (lf 1130493677161185312) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 7305604288900155785236) (lf 3309863) (lf 3309863))) (node (node (lf 15101075617) (lf 8855392010868080934952) (lf 15101075617) (lf 15101075617)) (node (lf 112163408068740) (lf 8634085149367948017748) (lf 112163408068740) (lf 112163408068740)) (node (lf 1108016365720617126) (lf 1130507971886301232) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539291) (lf 7674728324857902694426) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483101701) (lf 98962757812235) (lf 7969885260326791331908) (lf 2483101701)) (node (lf 58827831877675) (lf 9150422829054728552500) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 1103472077786349576) (lf 5302214727) (lf 5302214727)) (node (lf 958563) (lf 7231844327605877866504) (lf 958563) (lf 958563))) (node (node (lf 1812127763) (lf 1080990361923141643) (lf 1812127763) (lf 1812127763)) (node (lf 105564995944616) (lf 9150449853951027707962) (lf 105564995944616) (lf 105564995944616)) (node (lf 122610110881943) (lf 1103489670777962516) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178761) (lf 7453178237092054122508) (lf 3178761) (lf 3178761))) (node (node (lf 120409073885339) (lf 1035913683048103964) (lf 120409073885339) (lf 120409073885339)) (node (lf 532543) (lf 1116998268758032448) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 1130534359092019232) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 8191210134026410508308) (lf 3309873) (lf 3309873))) (node (node (lf 1351717) (lf 8855446054063609479208) (lf 1351717) (lf 1351717)) (node (lf 581701) (lf 8634058128869695373398) (lf 581701) (lf 581701)) (node (lf 827433) (lf 1130514569895690302) (lf 827433) (lf 827433)) (node (lf 3391851) (lf 8191291205416773091360) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221798021) (lf 1116994970222805003) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 8633995059783214399540) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298487312) (lf 1103496267042521096) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056403) (lf 7453250292487068925960) (lf 2056403) (lf 2056403))) (node (node (lf 99516339626131) (lf 8486276978811053899804) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 8634058113476532584506) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 1130494776001740822) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195157) (lf 7674593209172499939340) (lf 3195157) (lf 3195157))) (node (node (lf 86322065875085) (lf 6862999535715749363752) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953452704) (lf 8486466156383682871372) (lf 12953452704) (lf 12953452704)) (node (lf 123709957996704) (lf 1130534359360454692) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522881) (lf 7453340372176197894166) (lf 3522881) (lf 3522881))) (node (node (lf 99517413499013) (lf 9150395803058917769260) (lf 99517413499013) (lf 99517413499013)) (node (lf 663561) (lf 9150666042126304673878) (lf 663561) (lf 663561)) (node (lf 129207851638955) (lf 1103512763743715396) (lf 129207851638955) (lf 129207851638955)) (node (lf 3219847) (lf 7969930278730879074340) (lf 3219847) (lf 3219847)))) (node (node (node (lf 42334217805837) (lf 1035940071326973963) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 8855401024664405458996) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 1130494775330652172) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 8781541966586139164680) (lf 16577781975) (lf 16577781975))) (node (node (lf 1252047976952643590) (lf 8633913981795782049820) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 532533) (lf 7822338327135587500096) (lf 532533) (lf 532533)) (node (lf 1794139) (lf 1103469879971020826) (lf 1794139) (lf 1794139)) (node (lf 3440925) (lf 7453367388276404027404) (lf 3440925) (lf 3440925))) (node (node (lf 1827007) (lf 7822284270745919422504) (lf 1827007) (lf 1827007)) (node (lf 14161633475) (lf 9150639015030982262860) (lf 14161633475) (lf 14161633475)) (node (lf 13134604253569890156580) (lf 1130525563401519142) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3227987) (lf 7453223280784909303834) (lf 3227987) (lf 3227987))) (node (node (lf 26940786663461) (lf 8633995055385167888428) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314768067) (lf 1035951066443448416) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929871) (lf 1103500669920936016) (lf 62129856929871) (lf 62129856929871)) (node (lf 810733698323546123) (lf 7231979454286396899370) (lf 810733698323546123) (lf 810733698323546123))))) (node (node (node (node (lf 548899) (lf 1035922479140667399) (lf 7674737351848366751806) (lf 548899)) (node (lf 97318121824421) (lf 9150593961442522431532) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724033677) (lf 138000118751274) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 7453151213295266594824) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731789) (lf 1080983764853276683) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605713) (lf 8855491096656953032756) (lf 35737416605713) (lf 35737416605713)) (node (lf 1098995421161226388) (lf 1130485979774369812) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3187075) (lf 8191020978444014092300) (lf 3187075) (lf 3187075))) (node (node (lf 50029725442067) (lf 8634040082585348653084) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911276699) (lf 8265123235300205346880) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690001999) (lf 1130500274231050272) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260715) (lf 7010483405318030360596) (lf 3260715) (lf 3260715))) (node (node (lf 3422904355) (lf 8486466136592473571368) (lf 3422904355) (lf 3422904355)) (node (lf 1630279) (lf 1053958868151599188) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 1130514568956166192) (lf 843877) (lf 843877)) (node (lf 3375457) (lf 7453232291282698944544) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630618117) (lf 1116991671687872519) (lf 7969930296323065118788) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 8043645206227906461748) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 1130496974085505032) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 8781370829800298774536) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 1117024657037197319) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475564863656) (lf 9150503897146556252218) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 122609976533143) (lf 1103496267847827476) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293449) (lf 8781343810401557757964) (lf 3293449) (lf 3293449))) (node (node (lf 981886983818403986) (lf 8634112140179386712092) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12886466746) (lf 8855491103254022799424) (lf 12886466746) (lf 12886466746)) (node (lf 53332287299617) (lf 1130500274499485732) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506485) (lf 8191264177221939052564) (lf 3506485) (lf 3506485))) (node (node (lf 55528357437477) (lf 1080956277062664232) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436399625) (lf 8486511197877514797142) (lf 5436399625) (lf 5436399625)) (node (lf 991273) (lf 999903578733396030) (lf 991273) (lf 991273)) (node (lf 3539307) (lf 7453232293481722200100) (lf 3539307) (lf 3539307)))) (node (node (node (lf 581639) (lf 981890277923356683) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 8043735278220454035508) (lf 26941055082509) (lf 26941055082509)) (node (lf 16107839692) (lf 1130525561388253192) (lf 16107839692) (lf 16107839692)) (node (lf 1728691) (lf 7453340364479616499720) (lf 1728691) (lf 1728691))) (node (node (lf 12147990677) (lf 7896017197248293535772) (lf 12147990677) (lf 12147990677)) (node (lf 99517816152213) (lf 8634085135074296856634) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901717) (lf 1103486372377247766) (lf 8120901717) (lf 8120901717)) (node (lf 3162391) (lf 7453250294686092181516) (lf 3162391) (lf 3162391))) (node (node (lf 87971467575436) (lf 8043591156435308150824) (lf 87971467575436) (lf 87971467575436)) (node (lf 5570601027) (lf 981896875664425036) (lf 5570601027) (lf 5570601027)) (node (lf 6913040483) (lf 1130507971215212582) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 7969876227838769135638) (lf 3211591) (lf 3211591))) (node (node (lf 810740302977712260) (lf 8633913990591875072044) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 50032947060803) (lf 8855446081551400173658) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224435015574619766954) (lf 1130517868967493702) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3441021) (lf 7231979452087373643814) (lf 3441021) (lf 3441021)))) (node (node (node (lf 95118293049477) (lf 963886874261880843) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 8486484157588052852788) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 1103486371706159116) (lf 14430134467) (lf 14430134467)) (node (lf 16712122612) (lf 7969930263337716285448) (lf 16712122612) (lf 16712122612))) (node (node (lf 14563860629) (lf 864776897073512476) (lf 14563860629) (lf 14563860629)) (node (lf 991297) (lf 8633995066380284166208) (lf 991297) (lf 991297)) (node (lf 1558297154224275530) (lf 765696606900404250) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178785) (lf 7453376395475658784780) (lf 3178785) (lf 3178785))) (node (node (lf 1297071879269613584) (lf 8633941009990616088616) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 6778560579) (lf 8486466160781729382484) (lf 6778560579) (lf 6778560579)) (node (lf 6912794663) (lf 855777395541000234) (lf 6912794663) (lf 6912794663)) (node (lf 3473749) (lf 7453250302382673575962) (lf 3473749) (lf 3473749))) (node (node (lf 3288670247) (lf 954857685714108460) (lf 3288670247) (lf 3288670247)) (node (lf 128657491845314) (lf 8634112177562782056544) (lf 128657491845314) (lf 128657491845314)) (node (lf 7584211023) (lf 1103503968992739416) (lf 7584211023) (lf 7584211023)) (node (lf 1035913683047514123) (lf 8191210146121038413866) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 1597573) (lf 1116987273641295879) (lf 7674755366246876266558) (lf 1597573)) (node (lf 792726454291169416) (lf 1116987273641754668) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 936861435992506508) (lf 1103458883646619656) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192107185) (lf 5903651732698609958920) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3288473609) (lf 1053965465221333003) (lf 3288473609) (lf 3288473609)) (node (lf 91882494582086001678942224) (lf 7822284280641524072506) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775721031) (lf 1103472078591655956) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 7453160222693544607756) (lf 3252619) (lf 3252619))) (node (node (lf 10404368996933625331722) (lf 981870487385358364) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1126004372998013082) (lf 9150566950839874437184) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6376087639) (lf 1130511269347491872) (lf 6376087639) (lf 6376087639)) (node (lf 3440941) (lf 7674566191972782178324) (lf 3440941) (lf 3440941))) (node (node (lf 12013838499) (lf 8265123222106065813544) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 8855473099850629562452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 991335) (lf 1103503966308384816) (lf 991335) (lf 991335)) (node (lf 3514795) (lf 7453340377673756033056) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 918836583665713163) (lf 7969930297422576746566) (lf 10000343173)) (node (lf 129204227498147) (lf 8633941016587685855284) (lf 129204227498147) (lf 129204227498147)) (node (lf 62127843434573) (lf 1130507969201946632) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007267) (lf 7674584199774221926408) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 7084306414808068325404) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 954865382295502906) (lf 483379) (lf 483379)) (node (lf 9076770979996205891734) (lf 1103512760522489876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260685) (lf 7453205258689818394636) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 9150638988642703196188) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 8043735291414593568844) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738332016672) (lf 1130511269615927332) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277113) (lf 6125057705276382412822) (lf 3277113) (lf 3277113))) (node (node (lf 88253503491431971867082756) (lf 8855491090059883266088) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352517) (lf 1035945568885309526) (lf 5973352517) (lf 5973352517)) (node (lf 1630363545429098570) (lf 1130512371275055172) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359091) (lf 7453340379872779288612) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11342520453) (lf 1053947873035026443) (lf 11342520453) (lf 11342520453)) (node (lf 1351106279510409228) (lf 8634031088580233429044) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5839167571) (lf 1130484879725854732) (lf 5839167571) (lf 5839167571)) (node (lf 958565) (lf 7453367386077380771848) (lf 958565) (lf 958565))) (node (node (lf 14295670933) (lf 8486313007608072929308) (lf 14295670933) (lf 14295670933)) (node (lf 134152566636692) (lf 1080966172667314234) (lf 134152566636692) (lf 134152566636692)) (node (lf 14564384981) (lf 1103490770423824406) (lf 14564384981) (lf 14564384981)) (node (lf 3326231) (lf 8781415867995595816972) (lf 3326231) (lf 3326231))) (node (node (lf 1319063) (lf 8855247895680004816936) (lf 1319063) (lf 1319063)) (node (lf 97322144410151951708749891) (lf 9150566957436944203852) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15772475619) (lf 1130512369261789222) (lf 15772475619) (lf 15772475619)) (node (lf 3195211) (lf 8781559988681230073878) (lf 3195211) (lf 3195211))) (node (node (lf 88859811084653856798556166) (lf 8043645201829859950636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979607107) (lf 1080983764853358682) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726061) (lf 1103512763877933126) (lf 15906726061) (lf 15906726061)) (node (lf 3359103) (lf 7453367402570055188518) (lf 3359103) (lf 3359103)))) (node (node (node (lf 94568470126724) (lf 1053958868151468043) (lf 94568470126724) (lf 94568470126724)) (node (lf 3288719399) (lf 1008905279289163828) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 1103490769752735756) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 5682263784414951669772) (lf 2056411) (lf 2056411))) (node (node (lf 10805747849) (lf 8265060165114212745244) (lf 10805747849) (lf 10805747849)) (node (lf 8120705065) (lf 8265096213702441074752) (lf 8120705065) (lf 8120705065)) (node (lf 12765570287405265141786) (lf 1130511268944838682) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293473) (lf 7674755338759085572108) (lf 3293473) (lf 3293473))) (node (node (lf 1319069) (lf 8043699242826365239336) (lf 1319069) (lf 1319069)) (node (lf 6778626117) (lf 8265123246295321624660) (lf 6778626117) (lf 6778626117)) (node (lf 135805726941383) (lf 1130512369530224682) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408215) (lf 8781415875692177211418) (lf 3408215) (lf 3408215))) (node (node (lf 335911) (lf 9150539918246993887276) (lf 335911) (lf 335911)) (node (lf 44535388872717) (lf 9150639026026098540640) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960495) (lf 5460866824533992112136) (lf 7449960495) (lf 7449960495)) (node (lf 810740295393411083) (lf 8191264189316566958122) (lf 810740295393411083) (lf 810740295393411083))))) (node (node (node (node (lf 106663500726404) (lf 918833285130780683) (lf 7969930293024530235454) (lf 106663500726404)) (node (lf 96768365985928) (lf 9150666019036560490540) (lf 96768365985928) (lf 96768365985928)) (node (lf 5436465227) (lf 1130485978969063432) (lf 5436465227) (lf 5436465227)) (node (lf 132507124990128) (lf 7453178234893030866952) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5436219409) (lf 128649974808587) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766697) (lf 864793389747929146) (lf 106114751766697) (lf 106114751766697)) (node (lf 12617996333166656897094) (lf 1130496974890811412) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3318163) (lf 6272586616372495335436) (lf 3318163) (lf 3318163))) (node (node (lf 12550643867) (lf 9150566931048665137180) (lf 12550643867) (lf 12550643867)) (node (lf 4362592315) (lf 9150593972437638709312) (lf 4362592315) (lf 4362592315)) (node (lf 15101321435) (lf 1103496268653133856) (lf 15101321435) (lf 15101321435)) (node (lf 3178801) (lf 7453232284685629177876) (lf 3178801) (lf 3178801))) (node (node (lf 15235080355) (lf 9150566937645734903848) (lf 15235080355) (lf 15235080355)) (node (lf 15436792007) (lf 9150666041026793046100) (lf 15436792007) (lf 15436792007)) (node (lf 925797) (lf 1130511271360757822) (lf 925797) (lf 925797)) (node (lf 3457381) (lf 7674728328156437577760) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074117765) (lf 1008908577555300359) (lf 8191327260602071187536) (lf 11074117765)) (node (lf 128654404575394) (lf 8043699249423435006004) (lf 128654404575394) (lf 128654404575394)) (node (lf 7583965261) (lf 1130512367248523272) (lf 7583965261) (lf 7583965261)) (node (lf 2023651) (lf 7453232278088559411208) (lf 2023651) (lf 2023651))) (node (node (lf 10182981046450943836164) (lf 756690506016423964) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12148170899) (lf 8043744288718243676218) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 1130491477466808342) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 7453223273088327909388) (lf 3244303) (lf 3244303))) (node (node (lf 1279038238836817932) (lf 8043555127638289121320) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115624206496) (lf 8855392030659290234956) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025113761) (lf 1103496268921569316) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506491) (lf 7453232285785140805654) (lf 3506491) (lf 3506491))) (node (node (lf 99517413499043) (lf 8043591158634331406380) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973254153) (lf 8855473100950141190230) (lf 5973254153) (lf 5973254153)) (node (lf 131407546245323) (lf 1103500669115629636) (lf 131407546245323) (lf 131407546245323)) (node (lf 3506547) (lf 7453367401470543560740) (lf 3506547) (lf 3506547)))) (node (node (node (lf 352267) (lf 1116998268757737483) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 8265105214304626065460) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 1103469879031496716) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 7453376393276635529224) (lf 2007253) (lf 2007253))) (node (node (lf 117110136283269) (lf 7527109337371195686940) (lf 117110136283269) (lf 117110136283269)) (node (lf 319511) (lf 9150620990736868098106) (lf 319511) (lf 319511)) (node (lf 15101272277) (lf 1130517865746268182) (lf 15101272277) (lf 15101272277)) (node (lf 3277083) (lf 7453340366678639755276) (lf 3277083) (lf 3277083))) (node (node (lf 1564827) (lf 8264979106917989695528) (lf 1564827) (lf 1564827)) (node (lf 15235326147) (lf 1053954470105088076) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 1103496269055787046) (lf 15772442787) (lf 15772442787)) (node (lf 3457357) (lf 7305631313796454940698) (lf 3457357) (lf 3457357))) (node (node (lf 126455112851618) (lf 8855301941074556616748) (lf 126455112851618) (lf 126455112851618)) (node (lf 99740291233317385788735498) (lf 9150621008329054142554) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080994218401956012) (lf 999910175803162698) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3473791) (lf 7969903258232626429990) (lf 3473791) (lf 3473791)))) (node (node (node (lf 918828892453707908) (lf 1035945568885194763) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228243499) (lf 9150593965840568942644) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623764) (lf 1103496267310956556) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007277) (lf 6272559594774731063308) (lf 2007277) (lf 2007277))) (node (node (lf 87970997764232) (lf 9150503880653881835548) (lf 87970997764232) (lf 87970997764232)) (node (lf 34638576050203) (lf 9150539929242110165056) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967331868826) (lf 1130517866014703642) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3309861) (lf 7969930265536739541004) (lf 3309861) (lf 3309861))) (node (node (lf 1843361) (lf 8043735271623384268840) (lf 1843361) (lf 1843361)) (node (lf 117111747289283) (lf 8855419056655101018196) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846534) (lf 1130525563669954602) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391835) (lf 7674701303260138422298) (lf 3391835) (lf 3391835))) (node (node (lf 3288670245) (lf 9150548925446248644652) (lf 3288670245) (lf 3288670245)) (node (lf 1495237412451287052) (lf 1117019159478976612) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131957436268774) (lf 6124949611188743929864) (lf 131957436268774) (lf 131957436268774)) (node (lf 1053934678895296523) (lf 8781623053369664536624) (lf 1053934678895296523) (lf 1053934678895296523)))))) (node (node (node (node (node (lf 286725) (lf 918828887084204043) (lf 8191237178713918963774) (lf 286725)) (node (lf 401449) (lf 1008900881242652716) (lf 401449) (lf 401449)) (node (lf 112713566560397) (lf 9150666050922397696102) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 8781280757807751200776) (lf 1974385) (lf 1974385))) (node (node (lf 647215) (lf 1035947767908483083) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 8634112153373526245428) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109380) (lf 1103512759985618956) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 25636356158) (lf 7453151215494289850380) (lf 25636356158) (lf 25636356158))) (node (node (lf 118757994430600) (lf 8043744272225569259548) (lf 118757994430600) (lf 118757994430600)) (node (lf 1414162721943142426) (lf 8634040102376557953088) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034775) (lf 1130494776672829472) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 7453178241490100633620) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 9150539916047970631720) (lf 1335331) (lf 1335331)) (node (lf 116561454579844) (lf 8855446078252865290324) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870067985174806694) (lf 1103489672657010736) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 7674755346455666966554) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630585349) (lf 1035926877187244043) (lf 8191246189211708604484) (lf 4630585349)) (node (lf 58827831894059) (lf 7527136372163099492404) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 1130493675550572552) (lf 6375989323) (lf 6375989323)) (node (lf 958547) (lf 7305631303900850290696) (lf 958547) (lf 958547))) (node (node (lf 5570256915) (lf 1117019159478976523) (lf 5570256915) (lf 5570256915)) (node (lf 131953275011240) (lf 8043699252721969889338) (lf 131953275011240) (lf 131953275011240)) (node (lf 135804250415303) (lf 1103490770289606676) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211529) (lf 7674539165976971395084) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 1053928081826021404) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 8634112159970596012096) (lf 516155) (lf 516155)) (node (lf 53332690018385) (lf 1103473179177041956) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375413) (lf 7453367392674450538516) (lf 3375413) (lf 3375413))) (node (node (lf 55528357404707) (lf 9150593959243499175976) (lf 55528357404707) (lf 55528357404707)) (node (lf 4765294601) (lf 8855419057754612645974) (lf 4765294601) (lf 4765294601)) (node (lf 991345) (lf 1130517868430622782) (lf 991345) (lf 991345)) (node (lf 3441003) (lf 8781650066171335786528) (lf 3441003) (lf 3441003)))) (node (node (node (lf 73735) (lf 918839882200645643) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 8855355988668131672116) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353741) (lf 1130517864806744072) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056371) (lf 7674611221371986198536) (lf 2056371) (lf 2056371))) (node (node (lf 117108525670547) (lf 8633850931400998748188) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187605) (lf 9150566947541339553850) (lf 3557187605) (lf 3557187605)) (node (lf 8120901719) (lf 1130496975025029142) (lf 8120901719) (lf 8120901719)) (node (lf 3227925) (lf 7010528436916257636364) (lf 3227925) (lf 3227925))) (node (node (lf 88521223348365) (lf 7084360464600666636328) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 8634040108973627719756) (lf 1597507) (lf 1597507)) (node (lf 1013431976446263456) (lf 1130496976098770982) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3547567) (lf 7969849206241004863510) (lf 3547567) (lf 3547567))) (node (node (lf 6641602578041397330052) (lf 7084387488397454164012) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 729097) (lf 1008926170010091610) (lf 729097) (lf 729097)) (node (lf 9224444023324234498250) (lf 1130534361507938372) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3375485) (lf 7453250308979743342630) (lf 3375485) (lf 3375485)))) (node (node (node (lf 80999653353768227677749252) (lf 1053954470104891403) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 9150548929844295155764) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 1103475376589717516) (lf 14295916739) (lf 14295916739)) (node (lf 136356019618006) (lf 7674755336560062316552) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1761431) (lf 8855274910680699322396) (lf 1761431) (lf 1761431)) (node (lf 434217) (lf 7896125303430559924288) (lf 434217) (lf 434217)) (node (lf 52232909905995) (lf 1130491477735243802) (lf 52232909905995) (lf 52232909905995)) (node (lf 3473693) (lf 7674728317161321299980) (lf 3473693) (lf 3473693))) (node (node (lf 999903581619568790) (lf 7896071247040891846696) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 15235375299) (lf 9150666036628746534988) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1103512761730449446) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 7453232287984164061210) (lf 3375445) (lf 3375445))) (node (node (lf 2751782949) (lf 9150503889449974857772) (lf 2751782949) (lf 2751782949)) (node (lf 119860459299010) (lf 1053965465221365856) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129856929839) (lf 1130525566220091472) (lf 62129856929839) (lf 62129856929839)) (node (lf 864776894657298443) (lf 7453340383171314171946) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922479140667403) (lf 7969885257028256448574) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 1035922479141126188) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323533) (lf 138000521404464) (lf 130306155323533) (lf 130306155323533)) (node (lf 7583965233) (lf 5903633718300100444168) (lf 7583965233) (lf 7583965233))) (node (node (lf 3288473613) (lf 1117012562409111563) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446957) (lf 9150639001836842729524) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098997070629994644) (lf 1130488178797658132) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3195139) (lf 8781316788803793485836) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 8855401011470265925660) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 981890278594658368) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338135) (lf 1103486373048336416) (lf 6510338135) (lf 6510338135)) (node (lf 3309867) (lf 7231844334202947633172) (lf 3309867) (lf 3309867))) (node (node (lf 6644129827) (lf 8634040089182418419752) (lf 6644129827) (lf 6644129827)) (node (lf 6912860231) (lf 1080980466318475348) (lf 6912860231) (lf 6912860231)) (node (lf 6913040425) (lf 1103496269726875696) (lf 6913040425) (lf 6913040425)) (node (lf 3408225) (lf 7010528447911373914144) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483200005) (lf 1116991671687872523) (lf 8191291225207982391364) (lf 2483200005)) (node (lf 90068884532266470469812234) (lf 8265006135112823734324) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7449862223) (lf 1103478674856214536) (lf 7449862223) (lf 7449862223)) (node (lf 1666395640378834994) (lf 6125057697579801018376) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 14161191059) (lf 1117024657037197323) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 7896161328929044070458) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1103500665894404116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178765) (lf 7010483400919983849484) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 8855473069064303984668) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 9150639008433912496192) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 1103486373316771876) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522869) (lf 8191291198819703324692) (lf 3522869) (lf 3522869))) (node (node (lf 55528894308389) (lf 1116985074618499112) (lf 55528894308389) (lf 55528894308389)) (node (lf 729159) (lf 8634085150467459645526) (lf 729159) (lf 729159)) (node (lf 1925227) (lf 1130525565012131902) (lf 1925227) (lf 1925227)) (node (lf 3285391) (lf 8191102056431446442020) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 1008911876090232843) (lf 1122313) (lf 1122313)) (node (lf 1351106279510458404) (lf 8265096207105371308084) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 131956429430988) (lf 1103512759717183496) (lf 131956429430988) (lf 131956429430988)) (node (lf 9224480056518695862450) (lf 7674701293364533772296) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295474325) (lf 8043591149838238384156) (lf 14295474325) (lf 14295474325)) (node (lf 134152566751396) (lf 9150593969139103825978) (lf 134152566751396) (lf 134152566751396)) (node (lf 8120967257) (lf 1130507970141470742) (lf 8120967257) (lf 8120967257)) (node (lf 3211543) (lf 7674611223571009454092) (lf 3211543) (lf 3211543))) (node (node (lf 86321998758028) (lf 810740298614734888) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033746499) (lf 8486484170782192386124) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 1103489671985922086) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 7453376400973216923670) (lf 3227975) (lf 3227975))) (node (node (lf 810742502000967812) (lf 9150422824656682041388) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829040083011) (lf 9150593986731289870426) (lf 58829040083011) (lf 58829040083011)) (node (lf 9224444022773874507946) (lf 1103500669249847366) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3473789) (lf 7305766428382346068006) (lf 3473789) (lf 3473789)))) (node (node (node (lf 112710479093893) (lf 981901273039798283) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 8634058110177997701172) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 1130507969470382092) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437720) (lf 8191291192222633558024) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10805764233) (lf 8633941003393546321948) (lf 10805764233) (lf 10805764233)) (node (lf 991273) (lf 9150503900445091135552) (lf 991273) (lf 991273)) (node (lf 1558297154224275482) (lf 1130496975293464602) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211553) (lf 7674737324360576057356) (lf 3211553) (lf 3211553))) (node (node (lf 1297089471455658000) (lf 8855301938875533361192) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 46734412128323) (lf 8634040113371674230868) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808136231) (lf 1130507971483648042) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 7674611231267590848538) (lf 3490133) (lf 3490133))) (node (node (lf 26940786663433) (lf 8486457131592242069548) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 8855473106447699329120) (lf 1679437) (lf 1679437)) (node (lf 7449960551) (lf 1103512765085892696) (lf 7449960551) (lf 7449960551)) (node (lf 1053928081825431563) (lf 8781505956480817807402) (lf 1053928081825431563) (lf 1053928081825431563))))) (node (node (node (node (lf 1335443) (lf 1116987273641295883) (lf 7969903271426765963326) (lf 1335443)) (node (lf 96768366002340) (lf 9150620983040286703660) (lf 96768366002340) (lf 96768366002340)) (node (lf 1062963875027697804) (lf 1130480481410842632) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507191877809) (lf 6272586614173472079880) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957257) (lf 1080987063388209163) (lf 5435957257) (lf 5435957257)) (node (lf 91882494649641645491191824) (lf 7896071256936496496698) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232775720983) (lf 1103473178103300116) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 7674521151578461880332) (lf 3260675) (lf 3260675))) (node (node (lf 10404369013426366930954) (lf 8486484144393913319452) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1126002723126591642) (lf 1008911876358930496) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6376087631) (lf 1130512368859136032) (lf 6376087631) (lf 6376087631)) (node (lf 3457325) (lf 8191075026037589147668) (lf 3457325) (lf 3457325))) (node (node (lf 15235063971) (lf 981877084455125032) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 9150621005030519259220) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121016361) (lf 1130525564072607792) (lf 8121016361) (lf 8121016361)) (node (lf 3375461) (lf 7969849211738563002400) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074084997) (lf 954865381221548043) (lf 8191291226307494019142) (lf 11074084997)) (node (lf 129205167038635) (lf 8855301945472603127860) (lf 129205167038635) (lf 129205167038635)) (node (lf 6510223439) (lf 1103489669972656136) (lf 6510223439) (lf 6510223439)) (node (lf 2007251) (lf 6272640657369000624136) (lf 2007251) (lf 2007251))) (node (node (lf 46732801187861) (lf 7527028272577902870556) (lf 46732801187861) (lf 46732801187861)) (node (lf 417827) (lf 8634031091878768312378) (lf 417827) (lf 417827)) (node (lf 9076798002144061472918) (lf 1130534358286712852) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293453) (lf 7674566187574735667212) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 9150666010240467468316) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362477601) (lf 8265096220299510841420) (lf 4362477601) (lf 4362477601)) (node (lf 1585320401054597152) (lf 1103490771363348516) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359035) (lf 7010501420816051503126) (lf 3359035) (lf 3359035))) (node (node (lf 88255274414891845003001860) (lf 9150638995239772962856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 663621) (lf 1053959967663226966) (lf 663621) (lf 663621)) (node (lf 1630363545429098538) (lf 1103492972534120516) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391859) (lf 7674701308757696561188) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11275411588) (lf 1080969471201902599) (lf 11275411588) (lf 11275411588)) (node (lf 97318390292645) (lf 8855392017465150701620) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 1130485979237498892) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 7674728314962298044424) (lf 958549) (lf 958549))) (node (node (lf 99516339626117) (lf 8633886960198017777692) (lf 99516339626117) (lf 99516339626117)) (node (lf 417831) (lf 1116994970223149114) (lf 417831) (lf 417831)) (node (lf 136904298930391) (lf 1130512368188047382) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162395) (lf 7453277316283856453644) (lf 3162395) (lf 3162395))) (node (node (lf 1564833) (lf 9150395800859894513704) (lf 1564833) (lf 1564833)) (node (lf 13356277955) (lf 1008918473428697164) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 909818392046288934) (lf 15504007363) (lf 15504007363)) (node (lf 3260747) (lf 6272613645666841002010) (lf 3260747) (lf 3260747))) (node (node (lf 127004935774371) (lf 864785693166534700) (lf 127004935774371) (lf 127004935774371)) (node (lf 99739700883462732043010058) (lf 1117012562409193562) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177933) (lf 1130534361642156102) (lf 16175177933) (lf 16175177933)) (node (lf 3383707) (lf 7969876236634862157862) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112160656171140) (lf 1117009263874179083) (lf 112160656171140) (lf 112160656171140)) (node (lf 4228259887) (lf 8486511179185817124916) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 1130512367516958732) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056379) (lf 5903624713299868942348) (lf 2056379) (lf 2056379))) (node (node (lf 14563942549) (lf 918820092602056732) (lf 14563942549) (lf 14563942549)) (node (lf 1405189058732654632) (lf 954868680830386240) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 122610245066955) (lf 1130512368456482842) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178789) (lf 7969903243938975268876) (lf 3178789) (lf 3178789))) (node (node (lf 12953329821) (lf 8265060171711282511912) (lf 12953329821) (lf 12953329821)) (node (lf 6778691653) (lf 981901273710936148) (lf 6778691653) (lf 6778691653)) (node (lf 135805726941351) (lf 1103492970789290026) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424599) (lf 7674638252865355120666) (lf 3424599) (lf 3424599))) (node (node (lf 2751782921) (lf 8043744281021662281772) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920104516) (lf 9150666047623862812768) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7449927727) (lf 5534653800828964536328) (lf 7449927727) (lf 7449927727)) (node (lf 837761893560287243) (lf 7969930282029413957674) (lf 837761893560287243) (lf 837761893560287243))))) (node (node (node (node (lf 1089541) (lf 954862082686615563) (lf 8191327250706466537534) (lf 1089541)) (node (lf 1400875) (lf 8264979113515059462196) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1130488177992351752) (lf 5436465223) (lf 5436465223)) (node (lf 1085498367919390896) (lf 7674539163777948139528) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1204243) (lf 131948912345099) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 8486367067296275890234) (lf 132503030833321) (lf 132503030833321)) (node (lf 12617996333166656897046) (lf 1103478675661520916) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3416479) (lf 7010456379322219577356) (lf 3416479) (lf 3416479))) (node (node (lf 14698127515) (lf 1008892085149630492) (lf 14698127515) (lf 14698127515)) (node (lf 35738356244527) (lf 1035933474257403968) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321431) (lf 1130517866417356832) (lf 15101321431) (lf 15101321431)) (node (lf 3211569) (lf 7453250299084138692628) (lf 3211569) (lf 3211569))) (node (node (lf 12013887651) (lf 1008898682219397160) (lf 12013887651) (lf 12013887651)) (node (lf 126458200121538) (lf 8265123247394833252438) (lf 126458200121538) (lf 126458200121538)) (node (lf 7584129065) (lf 1130512370872401982) (lf 7584129065) (lf 7584129065)) (node (lf 3506533) (lf 7969876233336327274528) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221601413) (lf 102261292744715) (lf 8781623070961850581072) (lf 13221601413)) (node (lf 128655344107691) (lf 8265060178308352278580) (lf 128655344107691) (lf 128655344107691)) (node (lf 62128917192781) (lf 909801899371872264) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 7674593206973476683784) (lf 2023635) (lf 2023635))) (node (node (lf 10537312403) (lf 9150341751067296202780) (lf 10537312403) (lf 10537312403)) (node (lf 12550824099) (lf 8265105217603160948794) (lf 12550824099) (lf 12550824099)) (node (lf 5973401685) (lf 1103472078725873686) (lf 5973401685) (lf 5973401685)) (node (lf 3260687) (lf 7674584201973245181964) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305586188) (lf 8264916056523206393896) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953567408) (lf 9150539935839179931724) (lf 12953567408) (lf 12953567408)) (node (lf 123709622460577) (lf 1103500666968145956) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522875) (lf 7453250300183650320406) (lf 3522875) (lf 3522875))) (node (node (lf 99517413531813) (lf 810742497637990444) (lf 99517413531813) (lf 99517413531813)) (node (lf 565257) (lf 9150621006130030886998) (lf 565257) (lf 565257)) (node (lf 131407546245291) (lf 1130522266879852612) (lf 131407546245291) (lf 131407546245291)) (node (lf 3252619) (lf 7674728330355460833316) (lf 3252619) (lf 3252619)))) (node (node (node (lf 614411) (lf 981896874993221643) (lf 614411) (lf 614411)) (node (lf 130303739125925) (lf 963869283015376948) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107586627) (lf 1130491476795719692) (lf 6107586627) (lf 6107586627)) (node (lf 2007221) (lf 7674737322161552801800) (lf 2007221) (lf 2007221))) (node (node (lf 7822230220957683957892) (lf 8043618171436002656284) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228276263) (lf 8855491099955487916090) (lf 4228276263) (lf 4228276263)) (node (lf 16711885013) (lf 1103500666028621846) (lf 16711885013) (lf 16711885013)) (node (lf 3293467) (lf 7674701295563557027852) (lf 3293467) (lf 3293467))) (node (node (lf 1826971) (lf 837761896379007016) (lf 1826971) (lf 1826971)) (node (lf 13624729795) (lf 1080976068271964236) (lf 13624729795) (lf 13624729795)) (node (lf 6778806341) (lf 1130517866820010022) (lf 6778806341) (lf 6778806341)) (node (lf 3490125) (lf 7453205266386399789082) (lf 3490125) (lf 3490125))) (node (node (lf 15436415143) (lf 9150449846254446313516) (lf 15436415143) (lf 15436415143)) (node (lf 120410282221763) (lf 8855491117547673960538) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 1103503968053215306) (lf 1957999) (lf 1957999)) (node (lf 3506559) (lf 8191264187117543702566) (lf 3506559) (lf 3506559)))) (node (node (node (lf 139275) (lf 1117010363385823243) (lf 139275) (lf 139275)) (node (lf 7449468971) (lf 1035926877187637300) (lf 7449468971) (lf 7449468971)) (node (lf 102762974708232082422267924) (lf 1103500665357533196) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16779215084) (lf 6493920523659648335884) (lf 16779215084) (lf 16779215084))) (node (node (lf 972865490509791368) (lf 954848889621086236) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 32439015923739) (lf 8043744292016778559552) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126021967331803290) (lf 1130525562596212762) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162407) (lf 7453160227091591118868) (lf 3162407) (lf 3162407))) (node (node (lf 12953329821) (lf 8265096200508301541416) (lf 12953329821) (lf 12953329821)) (node (lf 117111747289221) (lf 9150566961834990714964) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846502) (lf 1130534359763107882) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440987) (lf 7969849208440028119066) (lf 3440987) (lf 3440987))) (node (node (lf 2751766537) (lf 8265123224305089069100) (lf 2751766537) (lf 2751766537)) (node (lf 1495239061920055308) (lf 1080992560946430052) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131957436268774) (lf 6272523563778688778248) (lf 131957436268774) (lf 131957436268774)) (node (lf 1116985074618007563) (lf 7305793463174249873470) (lf 1116985074618007563) (lf 1116985074618007563)))))) (node (node (node (node (node (lf 286739) (lf 981879282806915079) (lf 8781532989073698357310) (lf 286739)) (node (lf 3288670217) (lf 8486511174787770613804) (lf 3288670217) (lf 3288670217)) (node (lf 130305886871693) (lf 9150666053121420951658) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211025) (lf 5682263782215928414216) (lf 7584211025) (lf 7584211025))) (node (node (lf 9961593105863934033926) (lf 1053962166686400519) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 35737416605737) (lf 8855473082258443518004) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098997070630109332) (lf 1130534357749841932) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 210014103650366) (lf 7674512144379207122956) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1269787) (lf 963856088875843612) (lf 1269787) (lf 1269787)) (node (lf 11584834533905444192282) (lf 8855401031261475225664) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690034767) (lf 1130496975696117792) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195179) (lf 6051252713483388846100) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 8043744278822639026216) (lf 2885984291) (lf 2885984291)) (node (lf 954875284410613892) (lf 9150593983432754987092) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584145509) (lf 1103490772168654896) (lf 7584145509) (lf 7584145509)) (node (lf 3318163) (lf 7969903251635556663322) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 1053941275965161483) (lf 7674755369545411149892) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 7822284277342989189172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 1130494775062216712) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 7453205256490795139080) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 1080992560946429963) (lf 10134659219) (lf 10134659219)) (node (lf 131954281685164) (lf 918836585276473402) (lf 131954281685164) (lf 131954281685164)) (node (lf 119311441649815) (lf 1130512368053829652) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 7969687071156861091852) (lf 3227913) (lf 3227913))) (node (node (lf 14698373275) (lf 1080949679992897564) (lf 14698373275) (lf 14698373275)) (node (lf 4228341807) (lf 8855473088855513284672) (lf 4228341807) (lf 4228341807)) (node (lf 53332690018337) (lf 1130494776941264932) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424565) (lf 8191237155624174780436) (lf 3424565) (lf 3424565))) (node (node (lf 55528894275619) (lf 1035920280117870632) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973352519) (lf 9150566962934502342742) (lf 5973352519) (lf 5973352519)) (node (lf 8121098281) (lf 1103500668712976446) (lf 8121098281) (lf 8121098281)) (node (lf 3457387) (lf 7010510435711887654948) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 954868679756480523) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 9150503893848021368884) (lf 26941055131661) (lf 26941055131661)) (node (lf 131956429430988) (lf 1103500665089097736) (lf 131956429430988) (lf 131956429430988)) (node (lf 1859795) (lf 7231979435594699227144) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 9150359765465805717532) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557072917) (lf 1008908577824047162) (lf 3557072917) (lf 3557072917)) (node (lf 6510288981) (lf 1103478675795738646) (lf 6510288981) (lf 6510288981)) (node (lf 3277077) (lf 7231889365801174908940) (lf 3277077) (lf 3277077))) (node (node (lf 720662262378037388) (lf 7822230227550390878248) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 9150548943038434689100) (lf 4765294659) (lf 4765294659)) (node (lf 123709555343520) (lf 1130500274633703462) (lf 123709555343520) (lf 123709555343520)) (node (lf 3457347) (lf 8191210135125922136086) (lf 3457347) (lf 3457347))) (node (node (lf 810742502202319010) (lf 8043618180232095678508) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1663051) (lf 8486511200076538052698) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234498218) (lf 1130514570432561222) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3391869) (lf 7453277330577507614758) (lf 3391869) (lf 3391869)))) (node (node (node (lf 81000833945388945089052676) (lf 1080976068271767563) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 8265123228703135580212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 1130496974353940492) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 8191264170624869285896) (lf 2039929) (lf 2039929))) (node (node (lf 10805764245) (lf 9150422815860589019164) (lf 10805764245) (lf 10805764245)) (node (lf 991285) (lf 8043699256020504772672) (lf 991285) (lf 991285)) (node (lf 52232909840411) (lf 1130493676758532122) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 7969876222341210996748) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 8043645199630836695080) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 8043744303011894837332) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7449927751) (lf 1130534359494672422) (lf 7449927751) (lf 7449927751)) (node (lf 3391829) (lf 7010528444612839030810) (lf 3391829) (lf 3391829))) (node (node (lf 22542605918217) (lf 7896161321232462676012) (lf 22542605918217) (lf 22542605918217)) (node (lf 128656552321218) (lf 1080987063388242016) (lf 128656552321218) (lf 128656552321218)) (node (lf 7584211047) (lf 1103512764549021776) (lf 7584211047) (lf 7584211047)) (node (lf 981870486713761799) (lf 7674701312056231444522) (lf 981870486713761799) (lf 981870486713761799))))) (node (node (node (node (lf 1204357) (lf 1053936877918584843) (lf 8191246185913173721150) (lf 1204357)) (node (lf 97318121824393) (lf 1053936877919043628) (lf 97318121824393) (lf 97318121824393)) (node (lf 130305886822541) (lf 138001460928574) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792661942320) (lf 7453160220494521352200) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5435957261) (lf 123152013983755) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446953) (lf 9150666023434607001652) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 1103469879568367636) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 6272568601973985820684) (lf 3219847) (lf 3219847))) (node (node (lf 50031738707987) (lf 9150548916650155622428) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998078634) (lf 8634058116775067467840) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510338127) (lf 1130507970812559392) (lf 6510338127) (lf 6510338127)) (node (lf 3375405) (lf 7305631310497920057364) (lf 3375405) (lf 3375405))) (node (node (lf 11208532131) (lf 8855401018067335692328) (lf 11208532131) (lf 11208532131)) (node (lf 6912925767) (lf 1117009263874310228) (lf 6912925767) (lf 6912925767)) (node (lf 8121098343) (lf 1103500667773452336) (lf 8121098343) (lf 8121098343)) (node (lf 3440993) (lf 7453250305681208459296) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630814725) (lf 864793387331960839) (lf 8191327254005001420868) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 864790091213045812) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 1130500272620437512) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 7231862342004387381256) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 6641584557038233780252) (lf 12013756563) (lf 12013756563)) (node (lf 434227) (lf 8043735281518988918842) (lf 434227) (lf 434227)) (node (lf 8191327264458147414166) (lf 1103503964429336596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195149) (lf 7231844329804901122060) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 9150620974244193681436) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592305) (lf 9150666030031676768320) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401457315872) (lf 1130507971080994852) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211577) (lf 7453178242589612261398) (lf 3211577) (lf 3211577))) (node (node (lf 55528894341157) (lf 8855473075661373751336) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973270537) (lf 8855446079352376918102) (lf 5973270537) (lf 5973270537)) (node (lf 61030076801099) (lf 1130534361105285182) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457393) (lf 7453250307880231714852) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2751537157) (lf 105559827677195) (lf 2751537157) (lf 2751537157)) (node (lf 1351106279510458380) (lf 954862083760619572) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16107962577) (lf 1130534357481406472) (lf 16107962577) (lf 16107962577)) (node (lf 2007157) (lf 8781505937789120135176) (lf 2007157) (lf 2007157))) (node (node (lf 12147925125) (lf 8264952078723155656732) (lf 12147925125) (lf 12147925125)) (node (lf 134152566751380) (lf 1035930175722520634) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709622509781) (lf 1103489670912180246) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227927) (lf 7969759128750899150860) (lf 3227927) (lf 3227927))) (node (node (lf 87971467526284) (lf 8486313014205142695976) (lf 87971467526284) (lf 87971467526284)) (node (lf 5570650179) (lf 8634058123372137234508) (lf 5570650179) (lf 5570650179)) (node (lf 7181492323) (lf 1130511269750145062) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 7674755344256643710998) (lf 3260743) (lf 3260743))) (node (node (lf 810742502202318980) (lf 7822284272944942678060) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 58829979623499) (lf 1035947767908565082) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177963) (lf 1103503967784779846) (lf 16175177963) (lf 16175177963)) (node (lf 3506557) (lf 7453340380972290916390) (lf 3506557) (lf 3506557)))) (node (node (node (lf 112711552835717) (lf 116554944118795) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693858444) (lf 8855419039062914973748) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 1103489670241091596) (lf 14698569923) (lf 14698569923)) (node (lf 16712106200) (lf 8781587002582412951560) (lf 16712106200) (lf 16712106200))) (node (node (lf 14563942551) (lf 9150449837458353291292) (lf 14563942551) (lf 14563942551)) (node (lf 8120705077) (lf 7896161332227578953792) (lf 8120705077) (lf 8120705077)) (node (lf 1558297154224209946) (lf 1130500273828397082) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244321) (lf 8191246158425383026700) (lf 3244321) (lf 3244321))) (node (node (lf 10625756967207516209168) (lf 9150449844055423057960) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 55531042021443) (lf 8855401042256591503444) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143526599) (lf 1103489672254357546) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539285) (lf 7969759136447480545306) (lf 3539285) (lf 3539285))) (node (node (lf 3288670247) (lf 8634031084182186917932) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 9150621011627589025888) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833871) (lf 1130534362850115672) (lf 61030076833871) (lf 61030076833871)) (node (lf 1116978477548142603) (lf 7969876238833885413418) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 1597587) (lf 837768490630152203) (lf 8191264200311683235902) (lf 1597587)) (node (lf 92919873962120) (lf 8855491092258906521644) (lf 92919873962120) (lf 92919873962120)) (node (lf 1062962225558880396) (lf 1103463281693196296) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057660081) (lf 7231817306008113594376) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288604689) (lf 1117015860944044043) (lf 3288604689) (lf 3288604689)) (node (lf 91882494649641645491159056) (lf 8043645209526441345082) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48934106488855) (lf 1130494775867523092) (lf 48934106488855) (lf 48934106488855)) (node (lf 3285391) (lf 8191029985643268849676) (lf 3285391) (lf 3285391))) (node (node (lf 10404369013426299748362) (lf 8634058096983858167836) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9224227823600260169882) (lf 8486511185782886891584) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913153249393756520526) (lf 1103492970118201376) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3506477) (lf 7453223277486374420500) (lf 3506477) (lf 3506477))) (node (node (lf 11476983971) (lf 8486484150990983086120) (lf 11476983971) (lf 11476983971)) (node (lf 14362927298) (lf 8855491114249139077204) (lf 14362927298) (lf 14362927298)) (node (lf 843817) (lf 1130534360165761072) (lf 843817) (lf 843817)) (node (lf 3391845) (lf 8191210140623480274976) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221568645) (lf 963872580610506763) (lf 8781587036667273412678) (lf 13221568645)) (node (lf 129205167022243) (lf 9150449850652492824628) (lf 129205167022243) (lf 129205167022243)) (node (lf 7583965263) (lf 1130511267736879112) (lf 7583965263) (lf 7583965263)) (node (lf 2007219) (lf 6494001586253917896712) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122309) (lf 8043537106642709839900) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550840499) (lf 8855392020763685584954) (lf 12550840499) (lf 12550840499)) (node (lf 9076798001593970114710) (lf 1130488178931875862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 8191075021639542636556) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305635348) (lf 7084324435803647606824) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1441187619047604256) (lf 8486457149184428113996) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025179345) (lf 1130512369127571492) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391803) (lf 7231862349700968775702) (lf 3391803) (lf 3391803))) (node (node (lf 95119098552483) (lf 9150666016837537234984) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436383241) (lf 1080981565830103126) (lf 5436383241) (lf 5436383241)) (node (lf 1630363545428901930) (lf 1130514570298343492) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3424627) (lf 7969849213937586257956) (lf 3424627) (lf 3424627)))) (node (node (node (lf 106507) (lf 1080969471201902603) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 9150539922645040398388) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 1103466580496564236) (lf 5704933443) (lf 5704933443)) (node (lf 958517) (lf 7969876220142187741192) (lf 958517) (lf 958517))) (node (node (lf 117108525670533) (lf 9150395794262824747036) (lf 117108525670533) (lf 117108525670533)) (node (lf 516135) (lf 8634112156672061128762) (lf 516135) (lf 516135)) (node (lf 15101272279) (lf 1103492969447112726) (lf 15101272279) (lf 15101272279)) (node (lf 3195163) (lf 7231979437793722482700) (lf 3195163) (lf 3195163))) (node (node (lf 1826977) (lf 7084387486198430908456) (lf 1826977) (lf 1826977)) (node (lf 13624713411) (lf 9150593979034708475980) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 1103492970520854566) (lf 15504007331) (lf 15504007331)) (node (lf 3375437) (lf 7010483408616565243930) (lf 3375437) (lf 3375437))) (node (node (lf 11275657378) (lf 8486367059599694495788) (lf 11275657378) (lf 11275657378)) (node (lf 99740291179273090748661770) (lf 8634112174264247173210) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177901) (lf 1130517869235929162) (lf 16175177901) (lf 16175177901)) (node (lf 3408255) (lf 7453376409769309945894) (lf 3408255) (lf 3408255)))) (node (node (node (lf 112161729912964) (lf 981902372551442443) (lf 112161729912964) (lf 112161729912964)) (node (lf 7449485359) (lf 8634085131775761973300) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 1130514566540247052) (lf 48933972254741) (lf 48933972254741)) (node (lf 3113076) (lf 6051198665889813790732) (lf 3113076) (lf 3113076))) (node (node (lf 14563844233) (lf 8486421093999130017820) (lf 14563844233) (lf 14563844233)) (node (lf 1531963) (lf 8486457142587358347328) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 1103492969715548186) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 8191264172823892541452) (lf 3195173) (lf 3195173))) (node (node (lf 15100813469) (lf 918826689671823400) (lf 15100813469) (lf 15100813469)) (node (lf 55531042086981) (lf 8486484175180238897236) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 1130514568553513002) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490135) (lf 7231979445490303877146) (lf 3490135) (lf 3490135))) (node (node (lf 3288670245) (lf 8265105209906579554348) (lf 3288670245) (lf 3288670245)) (node (lf 12248998395249496195084) (lf 1053968763756265572) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192090855) (lf 5682227753418909384712) (lf 132507192090855) (lf 132507192090855)) (node (lf 864783491727163403) (lf 7453340386469849055280) (lf 864783491727163403) (lf 864783491727163403))))) (node (node (node (node (lf 872488965) (lf 963869282075574283) (lf 8781623061066245931070) (lf 872488965)) (node (lf 32438747504683) (lf 837768493448773684) (lf 32438747504683) (lf 32438747504683)) (node (lf 6376005711) (lf 1103469878763061256) (lf 6376005711) (lf 6376005711)) (node (lf 132507124760752) (lf 6125039683181291503624) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1543675923) (lf 136347495727115) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 8633941019886220738618) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441748167) (lf 1103486372243030036) (lf 119311441748167) (lf 119311441748167)) (node (lf 3482023) (lf 7231817308207136849932) (lf 3482023) (lf 3482023))) (node (node (lf 102814874558611) (lf 8486511165991677591580) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362592315) (lf 1053947873035321408) (lf 4362592315) (lf 4362592315)) (node (lf 14967070935) (lf 1103500666699710496) (lf 14967070935) (lf 14967070935)) (node (lf 3244337) (lf 7231979442191768993812) (lf 3244337) (lf 3244337))) (node (node (lf 15235113123) (lf 8486511172588747358248) (lf 15235113123) (lf 15235113123)) (node (lf 5436399685) (lf 981902373222563926) (lf 5436399685) (lf 5436399685)) (node (lf 991333) (lf 909831586185822270) (lf 991333) (lf 991333)) (node (lf 3539301) (lf 8191237162221244547104) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074183301) (lf 1053944574500093963) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578930204834) (lf 918833286741590068) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7584096337) (lf 1103492968507588616) (lf 7584096337) (lf 7584096337)) (node (lf 2023603) (lf 8191102041038283653128) (lf 2023603) (lf 2023603))) (node (node (lf 12147925139) (lf 7895981168451274506268) (lf 12147925139) (lf 12147925139)) (node (lf 12550824083) (lf 9150548933142830039098) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 1130493676490096662) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 7969732107153134878732) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397525) (lf 774711501595705384) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953567392) (lf 8043744298613848326220) (lf 12953567392) (lf 12953567392)) (node (lf 123709958062288) (lf 1103503965503078436) (lf 123709958062288) (lf 123709958062288)) (node (lf 3350935) (lf 7453277321781414592534) (lf 3350935) (lf 3350935))) (node (node (lf 95119098552453) (lf 8486313016404165951532) (lf 95119098552453) (lf 95119098552453)) (node (lf 729169) (lf 8855491115348650704982) (lf 729169) (lf 729169)) (node (lf 130307900137643) (lf 1103503967650562116) (lf 130307900137643) (lf 130307900137643)) (node (lf 3449251) (lf 7453376408669798318116) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155085) (lf 1008918473160097803) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 8486466143189543338036) (lf 130303739125901) (lf 130303739125901)) (node (lf 102157552558725185994768402) (lf 1103472078054785036) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 7969885227341442498568) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 8264979100320919928860) (lf 1237015) (lf 1237015)) (node (lf 4228276247) (lf 9150639005135377612858) (lf 4228276247) (lf 4228276247)) (node (lf 16711950553) (lf 1130525562327777302) (lf 16711950553) (lf 16711950553)) (node (lf 3375389) (lf 7969849200743446724620) (lf 3375389) (lf 3375389))) (node (node (lf 1564823) (lf 8633913988392851816488) (lf 1564823) (lf 1564823)) (node (lf 14161600707) (lf 1117004865827799116) (lf 14161600707) (lf 14161600707)) (node (lf 6778806309) (lf 1103500667102363686) (lf 6778806309) (lf 6778806309)) (node (lf 3539277) (lf 7674566195271317061658) (lf 3539277) (lf 3539277))) (node (node (lf 15436406946) (lf 918828888695078956) (lf 15436406946) (lf 15436406946)) (node (lf 129206375243971) (lf 9150639022727563657306) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929895) (lf 1130525565817438282) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539327) (lf 8781559997477323096102) (lf 3539327) (lf 3539327)))) (node (node (node (lf 385041) (lf 1008926169741606923) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 1053941275965554740) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 1130522263121756172) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7449862207) (lf 7010429357724455305228) (lf 7449862207) (lf 7449862207))) (node (node (lf 118757994446996) (lf 8486457122796149047324) (lf 118757994446996) (lf 118757994446996)) (node (lf 1414164371814629418) (lf 8265105220901695832128) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1126020317460381850) (lf 1130534358689366042) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211559) (lf 7010456383720266088468) (lf 3211559) (lf 3211559))) (node (node (lf 15100813469) (lf 954855486690852904) (lf 15100813469) (lf 15100813469)) (node (lf 116561924366530) (lf 1008922871475208276) (lf 116561924366530) (lf 116561924366530)) (node (lf 1071983720075411622) (lf 855780694075883568) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473755) (lf 8191210137324945391642) (lf 3473755) (lf 3473755))) (node (node (lf 335909) (lf 8486484153190006341676) (lf 335909) (lf 335909)) (node (lf 114912724082885) (lf 1117021358502264932) (lf 114912724082885) (lf 114912724082885)) (node (lf 16108085482) (lf 7231754255613330292744) (lf 16108085482) (lf 16108085482)) (node (lf 810742494416699403) (lf 7453367415764194721854) (lf 810742494416699403) (lf 810742494416699403)))))))
set_option maxRecDepth 524288 in
private def p39558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6041a1514b809244d28a4c131010e019c8a3c6b70f821ab28a2c08d04960a4a8a1c03100e5234e46188d3035e248a8a0c6750ce2178456b50e981da43a289fc0310066053289ec4270856371a89dc6bb010d44e6024804b1aa544de0c28240a26b06240e950e58ce619c48725133869a12641c95131803e0142897c6730ce2109c2158d8b210e3622896d0871ba144ae051815b19d944a667a908719f10a5614a8086a24f00d402a512580ca0a44891c6af0e3b1f0c38e51218f7a1b3a88fc671165617b4593511d812e0cd486c511b866a345288cc6cf0f7a1aea14ac6bf052a1a6e34d8722a22f16c466c511580b2016c6765113828a434a888c7c10d951a4e0238692a21f011c011809121ab014404390d50d4544360aa910b8cea0d0c19551098f5a1b6a883c34302fa01ca882c17d068534ce6998c25074a34da347c15506850f5633a86712205073e33c86750ce20f540e790f50d1e09a4881c19704811a3e87a81cf07aa19d433986710c8a18e431882cd0d1e0cac14d816302b6075c6f88cff00320fac6f084e712960b9c335899aa203061c02d840b080237146f0802f0692003287fc565072543f6196816a8d1f073c6a1868f03c207f445f8c4ea1eb359c0af90f4839f1a3c1ea82430cea096c1308d7d1b2e016c138816302be05546f88ce11a4643440238097039e359c0f590d90d170cb419541cf8d1e0f5412d8d7d00b609846cb827102c637c4868815f19c2011c0aa8d23012e021c35b868b0e36090c0c781cf052243ee0f081d6839f0554691868f07aa09840e750f98042014287ac2db19c143ce19a82908eab1f0437e468f990e0f5487981551a46022c02b867921ea35f4136875502c6057c0ad8df119c233fc098804721a21a3c04382791ace082c0eb4755990e0f540aa8d2302b633fc09890f51afa19e4136818f1ace09e402480190116015c339867102c6057c1f58df119c2378486880a309ce1d5287bc7c30dad43d664383d521e60554691808b00ae090c33a86730ce209541208d43003200a40ad8cff02620194356868b0daa058c0af83eb1be233846f080a309ce044a879c6790cea19c413590f184de43be0c882408eab044c04386d70d2f1f0c35c43d582aa1a5c8738d7d00b6348c0b1815f02b637c46708cff21a232d405190ef0116024404c8c87189e37a4018807707da10042058de11b8a139c1a4811307aa1b6c3d68754a1df028c023805b0cea19cc338868f010e087c110811115861b54284868b0dd605b2347c0a3008e1a3a876c05b04e20cd404b90eb82d6021c86a86eaa1d303a40a448bf80620152349c0a3010e1a3e35b86b90d761a2c34786930dd61b5c367816d0226141407148078f861b0a34bc8bf0ce6201c8738d7d0ce2190c31c816302be056c0aa8df119c233fc05186971bc2421c6ea84b7093227d2873c6750ce208f2872c40107d1438e33a832a917f19cc33886430c72058c0af815b02aa37c467f8d230a2614242738cb51bc2421c1f484b7117e27dc0a584010a85438684384b6a1bf1f5c3d1c7c90f45437638190db810e1a6c35f41cf866a365a0e3c1c70022073a86cc29121af021c38d90d58f821ada20ec6730ce2026c148871b0d161adc043841b083a433a34bccff1a4632d486880590cea19cc33884e71402271c11288c10226052c0a486d70db600e403b868f0d2e0fb435c875507aa021c1a480991b8a102c6f44cb5825a04bc0988cb5190e434e01c8072a1a319cc3388429084a433e6ea90871bc124e633986430c7224ec2898509127224f426b84b08f5f063c0eb469f8d3e1eba866c5090a59432e01b8054a19318e4318866ca18f1f5c34150c58c8218e42be50c383060d0a860c65b09a219b20cdc1990336193285fc4dd214542f632d867ca177196433546a18d421f163e28676a15f42dc29647c7871e126a298c6770a6242bc3e350b98a5e42de3c6869d8d3a1f1c33b50b5819642ce32c82b7059d42c63b390af8f921e32856c2eb13a942ae0668148a0ef196c23084d3019a121a393c67720ee1c9a854c42f0c31429e32d82b701a60b3a81bc5e7071e40da81cc4c1071e40e2852c66109b2428e32c866c8f6f1edc31646e38dc61da63df87688ef31de43ea86dea143196432f866aa13f1e043c9873aa13b1d9484dc7d50ef1426624d87650ee31f543b850978cea0c4418982bd047542563df8726a1271904319867ca123195425e845308f1423e0208388a11b0c54845c191047542261ae83e4a10f0d741f550858cba0b32841d0831cd60ea472f5083877e0eb472e50818dfa41fe3e0871a862b19d418a507d8732198c1cb507b856e0b3283cc6770f3241de3df87ca8327064c0ca864c895f198c1cc84aea0eb1424298507382ae41b2337c6590cdd41c61088054a0df02fc0dd801a896b12d431e84aea0db31042738c4aa0d30d5c834506b86aa0e62834c3ff07c9419e31a867ca0cb0f3c831c4eb20c319dc3bc905f8faa1f122dec5bd047941760cb82388f2f1f243cb505b849a416633b87150f621f3282bc6430c6a41562ec867ca0a70f3c27850518aee411a827c7d50fa541368268b85097e2eba826c4c309922dba2f2c46508ce006a2f1c5e30bca021a825c2b320930c6c17f5047832e077a822c50508b613aa821cb0909822c6a820c28d049940fe21d843f16ad) (ReplayFast.packedGroup 6 0x47be17d8d7ca3db064413551eb8ce219d412b823ca28f451c04351e98d72021a8f3c09102a234128f2cd6905f6360a8f1c6710cea095411f5173a2e605aa8f0c2fb0221477e8b886b0a3bb0bec11351db88b6141427651d980b6089a8ebc6730cea003c01f803b025605440a751d58fae1cde3e48736a3a7448437751d18f5a1c2a37fc2090dfd473e11491cd80ca472e38687870d69472613082a2a38f09848a951c582fa05228e1c6310c8a0b3a8e0c167067d1a66386800d0f0e1a628dfc1590ce205742ff8cdf159719fc670466d95960c9433651bb801e00c40a7812aa3430c6419f4acb8cda0c8c8cb831923422b2c65b91bb01ce0cfa8dec6150bfd2b2e8d086710cea19b41919197063219cc0ac8acb11c604ac0ae8151001e02a466f83411976322c33f813519c231542ff829f00e52b2e0ac91a10ce619c433a8ac30cda0c8c8cb8319237604fc1a0815d19be19fc2848ce1159617fc30a8542a37719d433886310c8a46ec1678a20a3770b9437f51a185b219b28cec151237a0a8a336c675233a0cac67886310ce6191433a866d23420b3a8ced1bb0dfe46fc8ce8cf0a37f07840ad815f196e0b6c3d78ce8a37b09840a751bb8c621914166866ca34302fc065812a8cdb1bfc31886730c7219c417682e514da2a3433684d909be298453b845b0a2646944c6c4ed12bf1f5c3bdc7c90ef51bfe4c686ff12be0554678495f82a2263237fc6710cea1bfc192895ea20f1afc0434ad199e20564666498d8ce219d437f895f131a0c6418f8ad093331ddc3c987dc8ecf1f243b3498d8dfe26343eb87c90e6e19c433a86ff2322257a4c6c6730ce2266434285030a12144c4d0898d191b135c2a04ad1867e25aa37fc6730ce219d456889cb191a441c0ac91a11b06333402381511a1e05746d686ff1ada09041ea80191a960fac1398da300ba109488e46ff812e19c402d8271237636bc2ff86030c0a15948ad86ff0852352c2bb8d9ca37710b4138805b223946e60a88340a35309046b651a186460cf48cb507f8e0a41fc14851978ce219d41928a9ea20f272c646833d139633bc6468cf10ce219d48dc8c8d064a33c2646c9cb02b6461c67749cb95a2272c0ad8ad11396055433986710cea0cac14d82a102be058c50090e7142e33f467685130a1232344fc8a09041e135c0814c8d8ce233a413c86ff0aca179c2fd90f4939732346788325139532360ac919d139619c4883829d191a2762883c6390c6219c48838b2b0cd62cb42cc8b1ea20f272c646c31f199a18c432286390ce20b6c17182eb1a96082c16691a8939718c432286710cea272c14d8a9f21c632340ac8323199a0b6c1718d4b1442082c1664c8d864633c2568cc8d02b63234883919715a2057c8d04ad18c62191433886750416339c1668ad11441468665b82db19d132368cb91bb19e219c433a82430c6219141918a9f047a33b48d08ce7059a09245108c8d18b146ee31886390ce219d48ce8a9f05d619ac56f5107a32e441c8de91ba95a306bc56851bd8ce219d419e8a9f0646360c19a81511a1d46ee8cb91070ce219d46788cef067a46e61978a9ea36f06041a051b5888a1872883c24321ce056c6768cef048a091c6738c59007619d4883832aa34b14343425197864a46948da91a7232d46d60ad91b382b246c616d8ccca357368c2138daea32f05640ad8ccd008e090c31886390ce219d46a591ab1a5e08340c7820b186608fc3358d83232a35b4049824700a231b435291930f863284361809f232e46be17191ad85ce2cb28d5c15902b6090c338867502a208f46b682450492360c636820f232603ea8d4c66b1519469e0ad919ca34b0c941218cf121ce33b488a815f043e32dc16d8cf10cea0554672816319fa057c65b832b0ce233a41a182a10416083c2ff8ce7183a073c8d1c42d221d32361218671035e0b1c58f8c8d22260cfa8d0c319067a082c8cfc2d719d146760a8833ea3370acc1805199848a339a8cbc6730cea464c65080b9025a04ac0078072a32719cc33a9192a32b19cc33a801f004231b465091938152050c095519185660c94180518f881601da8c6c73d0e8a1e0c276473586021a863508734a31733b42d88cf8a0db41b460e51898c4217fa8c3c2852219461632086390ce2460e2c08602a263011c8c1827122b644c46e883b11895460e615916d876235ca898c429084a30ec8988dc6992310a4212916c98a732448c18c53025e31628c1c13502623232648cc9119ca04cc62e5181812e317234bc229010e1a5c38351758f821c12630d17518c2319a898d13122c545fe33986711aee421c6b9517d8ce619c41f4916307da45ee00f8066a2f31ef4380517783c607b461251758496091c69451738dde45c63de86a6a2df19cc3388c41210e30ea87cc04903da43e28b2c05922c945ae8b580470cea19cc071848f06560cb40b885230a4214346b1516d9ab2421c6a9516b814645928b4c7d50e69459e1ab8418a2cb056c67451638ce619c484383e918ea10046e5511f812e024c6104b258ce22c942f3911ea2c31c1c38e8292a2bf12545d14c61848a31828aec7c30d5d456e86b8292a2b3025c0ab8d04a0bf18b433b905f0f65455e32891558d0a1f4e33b905f0fa51f2e3e58676a2a700ec0395151a1d2450a37fc05b0092062489a82290dfe453e3e18706a29b)) (q (ReplayFast.packedGroup 6 0x8bc2f88ce10c0617fc30a858119b6421c20d8cd8a42f02740b08cb700b2055c65d80910ce219d411e91eb0486464c62a4b258ce619c4213842b2329177e14080450126021c35b86bb0f821ef438d8701052e074c30285df0aca2c92840c2730ce2180c2ff85650c0a074c8408296a42b0904683521382ae058c687493d85b624f23dac7c90f6a18b28f3cdad02aa34828b2c243044d438667e815719c924f649e8d0502aa352c191893d1a0a055c6b1874902aa352c04e8ce900b2011433986710cea45946b385ff0c0a43846a28241047a006412183eb1ab2139c8b5829f1a8e024c13a8294a2d719cc33a8325152d438649e8d0502ae358c06f81551a96027467486730c7219c433a864305f645ac54b84e70a2635648708a94a2d724f40bc8d04a2cb24f468281571ac6055464bc67f1a9524f604e80450ce619c433a81670122479c0b182db19d245946b1874924260cac49e8d67192e0a6c8b58d45048247ac8f1801918c6052c69383eb026207f46ac84e7116d45ae8b2827d010e1adc35d87c10f7a1bac367916a992f1d243388675047a351413e8693025a04bc0988c9721a6318a49ecd6302ce19c433a85ff053e1854150823d1aba150c1048d450a5224f44ad82231341484e8f3921182ce442a907c04503ce008c02851e785b6479a8d4c0a300b2480c088517b8ce219d40c2818923511b2e0b380df013a0594339917b1b4a1b2c6cd83a5077636746d484a10a6e14828bdc3ab0782483c6ce84a11b511b2e04e8cf1014601640b380df02ca0244022921101c61b2c3e086ad0dd6484c0b6852308920fb4205917b18d9484e0978131194231b401c840b00e94846339848f0a4214dc6d48497241a3672907c3ab076e36746cd920d86aa0e5a901c6730db21b5c3de87c30d9e1bb407191f982da123c2918520a3cf0b646a55131804644c28c9c01f02620192899c6730c7219c4321805b00ae01746838c671aee45fc84390e5093212dc2a18d790a5221e26e0c27b04e2360a565cddf210e0fac6e88357074a370204ecacb02ba056c04e82d91b5932463388423084e37446f883218aee180a110c5b11bbd027604e815102b6011433986710cea08848f38d4b1a0a1d248998c911a8a439c1208243002a00640c8812b07d6349c0968d5900ba0c843e186af00ca318c8f58d47066609d40fc90d886431ae43768087064205aa648c09d22661d240ad8d4b23ce041c37f80450ce2016c13d80870d6e1f043518c911ab216c46b385ff00a2081c1e18d470c2a3572899c01f0042318c8c98c96992302743398671210e0fac6a98357074a353a3a4c6730ce23242110c6730ce20884212842d083e10a486886030aee371c6e583e907fe1b461de8db2844305440ad804522661d243e086a30442008c3688d0f012244c610080508e9f0a0c6be46d185b22b2a110cacb02b6088416c8d2e8443056c56583d5240244cc3a787ad0da21d343de86bb0e921f0435186ad020e1bfc0a8815d009a19e4338818f03ae077c0f0820b2406481402e85b1240e17fc2bb86050c4210bc16c8d0f23f2360c04882212261482e1ea86790c0a186c2bb8d731b1234546ce827b012648261998296a40719cc32086390ce2421c2bd92030bfd481616c8da2a40719e431091d702a219cc338867507d6439400b826b02560734065814ea2672b2c0ad804522660b6487f4d33809a19cc3388d39210e0fac1ab8d32a1ff19cc3388da3210e0fac6ce8019068a126487f81dea2670f5456581070dfe056c89985b124030b646b651339596056c0229201240648142b29133240e15dc16c8d9ca40f0b646d752058ce2077c301818f1a85480e02e83d5159605440ad8671240a180c02e83d5008a159489985771b3a34549018d72a40b36bc6918d7d240709ec8875201808a07840eb81dd031e159489991ff0402350a8ffc577040234da565c15902ba337c0ad8ccd013a330c56586710c0615dc1d88cd4a26f44dc6bd51bf885a43428cacd19210e345287ec67f1af9074668391e31a05027604e81f5232902760a8815b02b2011433a8cbb199a024413f809d068246740f6833303a20f36192883083a305640a88cbb02b63334199815d19be47ec04386b70f821c6c14b8605237d02760ac90fd18aa007c0ae8cdf23f6056c666827f02a232ec048804523fe021c35c87c30d1a1adc3e086eb0d461ab408386ff0ce619d402881e103a20274095812d02d601941968243054502760ac8151197619cc3388017013a02a41f5800d191633641e6813500cd43f60ac815d19be47ec0ad8ccd04fe054465d8091008a47fc04386b70f821bac35191931916008402881e103ce32fc87e91c6a3ff016c02b8cc523fb47ac62a51fb8ce619c4212842919b2421c66a519582a2056c02286730ce219d417091951a1e024402886a30d4a1f043e186b70d961abc8fc808304e609e46c18d6d21ce47ac120824318da0054032812d025547e60ad81511a1e02440ae8dad008a19cc33891f91942027c07184991b3a421c6d1805d084a021a8fcc15b02a2343c048815d1b5a01143398675232602a4636812b00ae04b40438425083e10a48be8da2a33b360c1708cc8a1fb04b40a88159197e32ec87e919ca3ef448436c51f586462a7a8f9c7870e1947c633886751a5643bc6b451efa3de33fa8f1c19123c5) (q (ReplayFast.packedGroup 6 0x178e1d88d9c88530ccc17d89c483a7013c33986790ce2074c21684250852434430185770c420a066e390690da1074e302809d009e0f5488a8045040a48440e981f59b8209d46b641e7810e456c35b87c10e3648246b682451a5d074e04386b70f821c6c19a8296809f027402286710bc617bc0af8153009e17fc30281e703a633a46828d4b1ac61d2402c8091010e1adc3e0871b03ea351c103920883eb074c338804f0bfe18541e18d5c83a7079c338804f0c0615942f781530bc6027402286750502074c67e8d2100b202440fa8cf31a8236541999081030a062464b4d418ce217fc30186730c8218e430a85811bca421c20d8dde99e7021c35d87bd0e0219c433a90dd226a44da64bc2411af5074e0f38671009e180c2b285ef02a6027402286730cea07d40e98ce50122177c49e8241003206141f590dd00ba33e249ed11519da062486e45df8ce619c421284292251074e0fa81e70ce2013c30185650bfe17bc0a980450ce601640e985df117243742128429232922e604980951a16185468e45df8ce219d40c281892429074e02c81f50502079c338804f0c0615942ff80450ce6190431c8675012216041c5908703a606140028189048245fc21290d483a7181486e81d3083e109437e8dd70f82185438d92091b150a060f38671009e180c2b285ef02a6057c2f1893d008a2b44687917b1b5a0164048820103ea4372100c6730ce210942148da3210e36720f3c671009e17fc2f7815302be178c49e809d0cea080413f827304f22b446878dad1ada360c11e91eb0c2a0a740a58c6d0a8636940fa81e6840319c402785ff0bde054c0af85e3013a19d46748d051a96358c13d82751a8a351c11e91eb23c6185414e814b18c6349c2a18d5d0402079e09885291171013e2f7815f009e07460e882810506352a0e8cd6704fe36ba027d1fb0bde054c0af85e3013a01143388675009e359c67f8d231b5e37c48688059010e1adc3e086a303a235f41208191241e350a0e8c09d19fe016402290d1010e1ae43e187070dae19cc33882fb0312089c1218cb5022a139c6f0908707d637541ab83a51b89013e8fd85ef02be178c04e86730ce2013c6b18dad19fa07446bd82fb03ce109c2158293a25a377a0f3c1d11af6062404e8cfd00b201143398671010e1ae43e18707045e16c456541d1813a33f402c80450ce619c433a8241003206140c883eb1a82377c0f3842721ba15942b683991ba1013e8fd85ef02be074402785df192e33cc14981ed03ce47c2679c15f0cfe45ea149c42d008a016404386b70f821c6c0af90dd0cfe19c433a8d6d1b0608f412185e7052531c62738d8a8bbf17bc0af809d0cfe33c2027c5ef02be054c0e88341085a027402d804f19d233c46728cef031207b419985de83a310b48fd809d0ce619c40e886ff19d231c48c5908707d633d41ab83a519e531c604e80450ce219d412091eb23c600640c28c5919ce015c0f390dd0aca15b41cc8cf483a310b48fd85ef02a6011402c80870d6e1f04351804f18e2341490781d098e310b48fd804500b2021c02786b70f821ab42f7815f0cfe016433886751ada08f48f58243232631b2027c42d23f6011402c80870d761ef438086b90f861d4c35b87c10d5a17bc0a9815f0ce619c490b908707d20fac1f6921906ae10bc872921d18e2013c63a813122f931c602c8d4f18c600940988066809f0164022856d226a013c1d2914918e1487668a921b874a344a90cc5ef0ce219cc0af842d008a016404386b90f861d4c90b90870cfe36941d58d9ca42f016421686730ce219d433f8c0f1b46139c2d88ac307b60bf46684c098ce619c433a8c091a1d47f62d88ac2a3f717bc0a9815f0bc6027433986710cea02440498089012a33946878d211a46342c62e8d1d23d643946838c099a320bec2d884e7158517be2f1893d013a01143388675196e330c66f8059243247ec2f78cc5048200640c88cbf03ce30246708281242e4374049808923fa332290bc5650ada0e6466a4c09927a027465b85e319be19cc33886750bde3314120801907d633642738cc3032232fc0f3823d23f6486402c80450c0617fc2b28c0921ba09fc1398ccd1992055430a829d1976336c2a185291325437686e81d28bdf24f42f18cdf23f6330c90c809d196e0164022867104f217bc67086030bfe15940fa81d30e061e1c35f80871813024c04a8cc90c2a336a2f7c93d198609e42f18cdf23f6027465b80591812011433986710cea17bc66c84e70b622b0c33f82fd199a055465d8091010e1ae43e1875307b633461a7835120bd17be3398671210e0fac66a8357074a33422f1c93d02c2330c0fa893d02c2058c666815719760cc449e81611986486404e8cb700b2058c666827f02ae32ec04880450ce619c42f181d30aca17bc3018cc919c215b466a908719b2109c04386b70d721f043e186ad0e0e485c66282fb0b6208ba2f7d219013a32dc02c8cbb0122333402282850682465c8408ce10bde177a90cc6710cea06140c482411989178e022893d02c2058c666809d196e330c0ab8cbb0122016413f86710e061bf43c387c10d7e1c6c90c919d06820a5c8cb86050bc617fc670521982c224f40ab8cbb0122027465b80591986058c666827f008a1c0c3c386bf010e1c043de87090d6a19cc32086390ce2485c662818905f6) (ReplayFast.packedGroup 6 0x1aec3e087c30f7a1bac36b87070ea61b3c887874f210e271469192131a32002c2d883d704560fb4031824300f231724e2c10b021a04b40b0816303a6027402783d5222a19cc0978131138a1d3424785210a4605c419186ca938b322c62a91c713891d3e0968d15025e04c46538c75238e434c3a78d36a21f013c1ea8cb1a4023312595c12d0762074c04e804f07aa445433886030402345466a8d731b3a04c413d8c75238e47fc8878d368d270ec40e9809d009e0f5488a80450cea43441a8912d02ca44a40e7827d010e1adc3e086eb16561a4c6998d208d272cac02783d50762434404e912d02ca44a40e7827d03a60d4488a86730ce2139c65890871a321a4c66c4cb18762027402783d5222a34543498cd49657027402783d5222a074c1d88351008a434489681652252073c13e80870d721f0c38386730ce204b40868b2b19623742595c10d025a027402783d5222a074c1d88351008a434489681652252073c13e80870d761ef436786b90f861c1c339867109ce44bc8438d19025e04c46548c77238e2cac869512f82163354289874ca25b013c0e983b106a20f54868809d222a0114339867102be43fc17d827b010e44bc35c87c30dae1c1c8948111000e08bc8968dd11be2421c110512d876244b21a8c6730ce244c48df8dd119220d42898c6710bfe080430a8dd1083e372a897c12d009e0f541d890d102be43fc13d82fb013a445402286730ce2021c35c87c30e0e44a48978dd11be232c66909087025e04c46ef8cb1190616c48698243045544be87f912d89ce19fc867c6730ce2433a894c3b103a6013c33885ff040218541e18dcaa1ff19cc3388d9d1b5a421c2738da2a1a345fc2738d7a9b8b16c46d14db39ada09f46d74d4f8bde47e43a64d338d1605aa679c1fd221d326e0228c55238e44c465f4b2b84862caa606c6730cf219c40398079002600f41f584109657027402783d5222a089c11581871a8616c469943d387a635f2592c20b0f5d2b2e683812f193527166628c55197e434c3a7c18722c91d3602280e28dff013c1ea809d0dfe1d268c58cfe8bc716c41ed442b8cfe378220ec09d009e0f54676804502c233148d4831b02d50f4e33f8d7a869f09ec3a74321a426479a0e9c1d3064244346c14321809e074c190912f1b2e08041d88d888643013c1ea81d31ad209ec04e8cef05f6303488a80450ce619c433a80870d721f0c38383b11b12421c6c582011b2e16c4561822f09d20a060c6818b20bd08063388320801709ec17d80090016045c1e9822e83a7013c33c86710402180c2ff85770c0a1884217834f03a6054c0ab82810762027402783d5222a09d402280870d721f0c36b8cf51ba235cc66a82fb0146081c08b915b09ce091c8b18dc6850319e4310867307623744212828083a719c4100804f0c0615dc0e9841c869f080402786710c0615dc0e9834f083b0ec468a434f8402013c33886030aee05542f1420183a6027402783d5222a011488681f504020d3c02783d5221a074c04e86710cea10ac3a48ce51a0e0d0417d8a9f0b621072149c42705251d260ab815303a64434215867f05b2337a215cd2302a6481c670434f808a027402781d3221a0f540fa832f069d107633986710cfe10740ab8d19210e0fac68a835724351076339867115950a4e3398671164a10b4215815705250d468438dde869f0f5488a8201a426343c6788c0f1b5e35b46d681530402333404380a30d721f0c36b8753083a16c427383db069e045c1a885eb85fa417a20ec201010e1aec3de874d21fd074e19a81d3009e19c42ff910d02ce0d043a489c507aa07d404e9115008a19cc33c8675165617ac67f8d7d23de10a454b8a9f04d6080c86c841d07a237a48728de08bd7027402783d5222a01142f54b2b813a013c1ea9115008a36bc2f5c5eb040643624e2c6710bfe27143048dae938b0a348cb828d048619c42ff804f07aa027402286730cea271454b85e119fe35f465a8247190e18346f490ed21ca0f446f049c58ce217fc04e804f07aa18248f7474982ce013c33881d3221a0d041ea86750e920cd45508b2b04460c946b64749809e0f5433881d30bfe44340fa8167068202740228335222a19c433a829515422cac2f891ef1b5d074e33c81d30c351b4689e8dd5084637822f7cdad02c233320e9c1d3013a013c1ea9115008a19e433886030aee18842f782430da209c412389c502c60814641874921ca1a8c6ef87c11922325e35b8086938b08142f786d1048e090c33c804f0c4219c430185770e9217bc368824704e219e402786210ce2180c3028167013a0f5488a80450d461a9c3e087bd0d6e1c7c043920b2412108c63690e51b451d2602283bd00a20ec46d9801d231e31d2368c04f0ce2180c2bb83d522d917be33c804f0c4219c4301857703a6181404e83d5222a0114368826b21ca17bc6bd8d731aee058c103842303ea456a2f7c679009e18841ea86d104d6439433886030aee074c302809d222a011413889c502c617bc3a4833319ea33e42118294938b013c33886030aee02741ea9115008a08146e88ddf0846456a3a4c2710cf2013c31083d50da209ac87286710c0615dc3028167013a445402286730cea0d042f7833305f60a5454b8a9f07a20ec46e346d182ce19d48c383410bde0ccc19289c48bdf013c33886030aee)))) (q (q (ReplayFast.packedGroup 6 0x2c6778c5919f643948de86fe8017002404a80890126013c33986710cea002c0aa81570762458c1498321021e08846d68ddf1be20bec8fe4221821e0a4c0048089012a0ec48b1800b02aa19cc338867506922b0c110867f1b89088614986750ce60d240278009012602541d883210016054c6708de904422aec24a850d1bde14f45604221813a013c1ea91150526002c0a98155021e0024049809507620c8411086d90f7a1b3c67080a3008a123c0714349821e013c0048093012a0ec419082930112458c005815702aa054c33986390ce2190c17d8ccd1b5e368c2d883490962457c6d44349801605540048095021e0bec0448c6d1b4a14f4224840b077a366a087c04f0012024c04a83b10642002c0ab815507aa043a190c6710bfe08046c486151b950a4e0048089012a0ec48b1800b02ae0554049804f21fe0c8414986930762002c0ab804f0012024c044809506420a4c1ea90d102aa43fc17d86710cea16c40bc91f4864319c42ff820103a6372a140c6931bc1074e30a8c691b2a4394638400b801202540448091009e0f5431886730c7219c46838c5d1a3a439468c800b1a4616c40e983190642139c3358bdf0b3e2f420e9c0090122022462e80951a3a439468c804f07aa341c0058d230b6219cc33886751a1e074c17d83491586344c1e5840b1551074e00480910112317404a8d1d21ca346402783d51a0e002c69185b10126342c03f809d222a343c60482fb1a42058465d80a302162c94681410b808a008c0c38699045d002e00480910ce222e42ff4009809e027433986710762002467a908704021bfa004c3b103a6027402783d5222a0114085800902a605540ab834f06a2021c35c87c30dae1c1c3a98281040219c43398281210e043c110800b0146045c17d82fd181e368c66885e2844333841108dae850333546b98d9d0443028c17d81168013042c1d8809d009e0f5488a80450ce619c433a800902c605841a7912904420f24843828107a61b5c3e186b9010e329c8d582fb15861a442f88d2287a7044c08a80a305f63332140c04f0762058c1a7809d07aa44540228b2b07ae021a110d129001205840b1810b076219cc338867504420a041e99087194e46ac17d8ac30be2481a1e9cdd51a2a1b44210813122c50a0609682212252013c1d8800902c60d3c0b0810b03a602741ea9115008a19cc33880870d721f0c36b87070ea60a041e990870016028c08b82fb0d96343a005cccd19b2002c2f143d39b3a0bec3a742218012058c0b0910e8013042c1d8809d009e0f5488a8675225200241a7815f039e09f46838cc52256088408986d70f861bb46994221809e0f54004912907620d3c0e7827d1a0e074c8bf83510216027488a8045025a2b2c0988c67238e00e46948075004607f41f680510d461f043a885f307b10026894804f03a60ec41a8810b013a0f5488a80450ce619c404386b90f861b5c3a9822102be073c1e981130012028c66a8cc5210e31d21e9c09d009e0f5488a8045010e1ae43e187530216074c339867107a6304484386bb0012028c63ac5e319b11aee33886731822421c0e983d3013a013c1ea9115008a021c35d87bd0d9e1ae43e18753021631d465d8d190bc6321c0714c758ce219cc843812d013a013c1ea9115008a021c35d87bd0d9e1ae43e187530d6e1f04351810b03a604c464d874d091e31d42f18c77238e33cc69c4c75868a0e5a608c12d0762074c04e804f07aa445468a8cd5026231d48e38cf31a6d0f4e096809d009e0f5488a8d07198a04c463391c719e634a2110c6b90f861d4c38386d7222a19cc3388221022a044c004810f05f636746d790870bc6368a110c6730ce204b40878281044236746879087025e04c46d18ca118da16c401c83d907da01d2110c6730ce219d417d874f1586421c33f82208503348c6d78cb505f6090c08b8007044d043e1e98d6c82170ec40e9809d009e0f5488a80450ce619c4085815502ae43fc1a790d106a2021c35c87c30e0e44a4087908705260a04349c67f1bbd0a0617d85b109ce13a41178c110501107666f84e719b10a4e6f884e7219d043e6ea867f1ba1042e1d8804f0ce619c4349816302c2042c1a7810f083a0f24843820123560bec65386910525329e670842719b11a4602291a8879305840b183b1013a013c1ea9115008a345466a83c90146480a20ec3d51ae60804595434f869e09ec13e8d9d040236ba1a7c3d51ada35cc100834e821f042c349816102c60ec404e804f07aa445402286730ce2021c35c87c30dae1c1c1e4908704020f5c0878111000e028c117911719c1043e349810b07ae1aec3de86cf0d6e1f0437581630a0619cc08782fb1a9e343a1ebc6b70f821bac0b1804f07aa35b420e8d06879333546b98d9d01464782085c69302c20f5c894810b05270a4c691410b809e0f541d88b2b010a042c086812d03a6027488a8045025e04c41e48421084e458c66c8ca918ee371c8e390d31a72090c0118187044e1c243de86910d9e00343a68c87868a123c1cb43c982620214085810d0ce219d48678cb5190e106c1e883c9048609846f48aa90456350c880870919171ef43484b2ba2fe109c6be43d78d2605840b1804f07aa2cac1eb89c5869e36ca1ebc69302c60584595810d025a0ec40e9809d009e0f5488a80450ce619c404386b70d72) (q (ReplayFast.packedGroup 6 0x44d2113c18900921c0c38087870f7a1afc384822f044e0f441239181010d2b768ce8d46916b19e41358009185622d46174a958136107c04349c78ce619d454b8ddf0a26142454a8c8d1531043e6bb8d8b0cf219d408748b5801219d4610809d182917be35e808683d319e433a826b029607a417d85ef116a139c690809d190522d63398675152e271c199824718b917be33986751a1631a46ca813109ce23720f4c6731ad2319c6838d7b02620ccc27388e883a319c433a81d119e233e4674805d009209fc0f4874919fe478c8f5823d0482109c6738c590486004401485ef1a66022c33f90e08bdf002460e83ed07de33ec02a829d089507a6674827f009233e402e86710cea2aa43018cfb0aca106c2f791e323d609046738c59030a07a462545ef99f22aa467d841b0ce2180c2b28ce9001230742f7808f013231646068ce48bdf09fc02481f31279074632086390ce219d40e885ef116a2b746078d6c9897023c86e4add8bde22d41498d4b1b4607442d88add23612cae6d28da30cf219c4636841502960fbc09888f895bb0a4c6a5838b0ce6190431c867102c243fc2be856917ad22d62f78009186619c433a85ff116a08f4120829d1173004402a48b58bde368c5548da5083619c430185651a9645ec0248059165622d40ab8ca1117122d659585ef116a19c43018565155236946a58da3001230cc0b28add18da30360b980310ce217fc5548c0c95bb106c8bd804900b2023c45cc1f321b922d62f78da31552369420d86710bfe180c2b28d4b00b219e433a81531a1e328456e821d23c647ac11e88b91a5e10540a5829d07de04c40f488b495bb352c8bd8049001230cc59590dd076a07848658d9a8bdf17bc6ac8add07a5303e1208019189517be33a8671181e090400c86390bde07443208c4a981f36bc0ab8add0bde303a62ac5b123e9303e338867507960bec60785b106460cfc54f4c4b8afa0e6256ec5ef03a2190431c80e50afa0e6a2f7c1d1155217bc6ac83d31bae0ed41df8db71bb21b461aa84a7072d17be33885ff155219e433a86d10bde478c8f5823d082a0a7c14e8ad919c2055c0a58cb505c232ec62a8cbf189604c40f4831b116517be36886710bfe2aa402c800916562b740ab85ef07960bec16b8cc3184e35746828047014600c420d8099010e1ae43e186d7022204b4606cc0d053a01522f7c6790cea10540a583cb05f6312c1708d5d1a0a17bc6314c4b8cea32ec66d85ef18a92b763688aa902ca2b746258ce115b1321e07c84b1072d312e33885ff155205d414f8c0c95bb0b6469b49b385c23512368c6710bfe2aa433a815302c21b448f191eb047a090414e801100aa01640048c27182a312c6228c2119363094024827f084a0fbc6a746d182c22aa40a981d10716016459586d115ba358c0c489b295bb054c273833f15b126ce024816102a619c43018565155235046908ca71bc91b462a186730cea35e468390d11af614a41928ac08bdf04c41f788da86a3150c00486730cea41b46258c45184214a456041d183a2368c1a88cde87930b6c6a543519a9646141498d9d0ada18e432085850ce6037c0a985ef1a1e139c56e85b11ada22e48f58131029624520e8d1850d2646140e886d1227201643388675190e36bc0ab8c0f06a208748f191eb047a090412181850792354c6618d051366349c1a680a3026200a4045800d191601921e4c2e119aa32ec65f8c550ada022c0f490dc86a318e432085850ce219d41a88d531a8a0bec2d883c89b5f321c0b28d9799c205e456c4c8782a6058419f8c8715b11a4e6ac8de107a60584349435185c20d4417d8cc49a9f00a48a44d398cfe312a645cc8b0d6134de33c84150ce619d420e8cdb18aa0fbc1928aa49a67451c0344d13801230cc1c586730ce243fc02a8033006244fc62989169a07078402a4cf385ae32d2670c4e7083a0b846b14cdfa362352a668c32311b132d616c8cc286a319c433a82e119aa338460483509953002461382e118350be617c84e906911d263a4866c994f07cc04c90dc9943369404c8d0e99370024610809918892cae595827b04f2352a595cb2b1ad9321e27382d71ac51b1e3d686c698e30114638808698eb108c1008d9c98e3011435b87c10d4643ec0284c0998123382608cd8b1ad216c46cb41f59b8207d46b44c0f8d223382604c5b119892cae13f8d4495bb352c14986730c8218e433885851b3a15b45eb4ad9864645aa56bc6790ce24622565c6730ce22f742f68bd88bc70d342f14ac3979214345d14abb8ce619d4560850d1575089621781670a52150c11243279a1e09ec68342258ce619c433a8ac1179208941938d6c955319c48de474b8e961f0c3a949b39a8a47ac63148b998da47ac6b64751810e4464071474f89ae151a37fc6730ce20faa367c9af0bda26ca365c6cb0bce2b72365c67522822b6235dc2e119751a461708d668be30c6433886751b12055c68a834107b30ccc54f43d385c23362005c3d3001635ca1e9c38b08460f4a1ebc27504fe351a1e9c00b1aed0f2e6a282e119890f262b38ad686a315b456b434f845e001c08843498b5e417a190c6710bc2179c8a0810d12550a4e0e78dae8443007c034410f98ee09ac04ec2470851013e33a86710482006433983ea8017190431c867107aa460a004c671013a00240498089012a) (ReplayFast.packedGroup 6 0x75c0c78d2f04d2055c12281f7127236b20f7c00906a230ca0e9c00b044a074c07681ee844f481466c41ef95b2055c0f741d383a60cf2112c22705f6074c00580090ce619d4617833d044a0cbc54b4225801241ca0e9c09d001608941ea83d3041e074c33c83d7117e09b21ebc20f02f20a8a1e9c009189e055c1eb4227801602741ea8009185603b465841ef85b210720f4c20f00a9079e00c838683a7083c3d741178402002461d8aa907523112087c0cb2385002e04e83d5222a002433c8671022e002c6198da31b0635b408782930b62074c02a8033006a00c489f826918c2314c46241d385260f546b68d83001230cc33c8671041a186c69782690c12091450b410f9b06343c04b800918660f540fa8671040231d46ce804b0bfe18141d18d9b006e01540f0820d03cd002e08b8341013a0f5400486790ce219d40058c411b1634646bb810f06660bec54f89c703a637842f0861b1541074e01883d50cf219c41008ad70bfe109402a820d04d1002e08b8341013a0f5433c8675044e002c0e982fb03d20154106826903de13a46918d43048a10a217cc0e909650a560c781c883a70d041ea81f5222a19e46b48d7d1a0e109c04b833303a600c402a81e1041a186c304885503cd074e6838c0b0ce619c433a814b05f2319a005c09d022e0d0411383d503ea445433c867104020f4c2ff860503a6002c17d81e900aa07841068ad904d210ac2f18425052a17c4685808d18b917c604b808b18d1178e21183d10be110ae33a804b105e446c6c444258ce618e4321914300ee0524874844501ee10aa14ac0870d6e1f0435682951a1634ac634813100520924032429598c2456a0f4c6730cf219c433a8033006244fc01b8c53082e237447183cf11b5002e6b48d07001635cc04b804b010e1adc3e0871b241207840fd91271a51074e33885ff0c0a08041a083d503ea44540f4805f02ca2b6427381d31a4237446488333012e012c14a824322a10f4e08b8ad6844f0f5400486730ce219d46158c2f184222d417d82270666080454f8a9715ae30ec1e78a9108160e8c61b4117813a00243208639022e08941e98c33041e178c1e98da3013a0f546b68225052616c40048c33041e343c45f8b2a87a7089408b809d0012190431c83d31882083c21285e38d26178a212c3d30012310404e8225084910ae259852087a7027408b822507a6083c2158693041e1a42349c67900aa004c0188037072e105c28e84488d23190431c85e38af622e40ec442b813a08941e984258cf21864107833f05510f4e0048c4f00120f54615833f09d1089604e8201155208941a8c20f064f22e40eb4225801231141d48c3a822f02741ea9115001219cc33881171866368c6b68d0f1b5a083c21284e7044a0a4c4e285b1110e344c6ce85e30ea61f0c35c8087011622fc63642259b5a10940048c331a1e0f5455482011b4a32846ce82250a52012c04386bd0f5a1e1428b8499092633340788da8822f02741ea81171bbe35dc17d842b001231046ef8d190ce618e433a8643155208042a18dd70a522b042898abd095a03c425b4117813a0f5408b833f064e34846bd82fb06621afa193d0fd05f619fc35f83311a45045e04e83d5222a18c433986390cea2aa41a8820107a61a44193820f067e0a8c121866b0d26045c04c8d071a420bec2738ac5152e0bcc4ac46938ce619d468e8de51af2139c17d8331152d045e04386b90f861c1c36b81170752374208bc4e7022e0ea46b9411785f647740038116864f09ec1938d7b1af2139c1124691884644c21e9c5430cea012c6b98dd11b96345417d852910750d460048c2b05f60d421e5c0ed0961027604e919f19e107462b2893c813b02740e88d4b001230cc16d80ed1999074604e8d4b03a2360c139804900b2343c04b83cb052646ac04386b70f821bac38d833503d60a5c302860b1b4a0f4c22743cb9b06343c6a5833503d645ec04b8049210102761e58157013913a6338867505f63152140c4e920bd027604e8daf05010f5e0048d388797027434981d10682027433886751b5e0584348823d0796096c35d824315b20f5c02c8add0666025c8cb83d10e021c8c66180470e051c8e8cb80490e07178414a47019ace350c02481e383c64362348c34103de1a4435dc6bb1a091a46199919718121a442d889b28d7f19cc3388675152e2a7c27383d98b6237c21e9c52302e10be609888e911b20be447643cb8cf219c433a90f10479089e00486710cea313c6158c210b620bec1ec41ef8ce219d460891e523e90276338809d0cea09040f780190c8218e4321815302ae180c1138c870b01089e0a98ca883df0744338809d0cea09040c881850022180c0f7816115ba089c10a8054844f00246138c21223e45dc0248333210107be00c86410c7205942c080e5072d02760e8809d1ab207bc0a983d283df35dc0c480491b163464199809703de420204ec09d02a6055c6cb409d8ce217fc30286030aca07441eb80590cea0d046d7816115b2027411382fb195200c402a81e115ba0f2c682915919860ccc9048047153e1c8c1e890da87970bec02c8049031244d438187010f0e1ef435f8709045e0f4404380970d75089e0b083ca813b07441a086710c0636bc0b08ad90aca0f5c02c86790cea09ac1e582fb15ba089c682809d18c5089e024822703de))) (q (ReplayFast.packedGroup 6 0x1246cf841d1c9607b42148f2100720cd42198243064201cc353812d0f7a1bbc0b54433a0fe08a2214c1ed012e062402c827300920284097802121f21a8c3e086890daa1bf40068693022644d42a8845d0bd510767fb81ef1f26025c7bc8fe50312016413980e91e420cd4097816b0de21eb4385822905ab090c0a4914283df3f940c48f7900b23fdc13980e71e4207bc76d808d048e009c09991ce83df3de40738f2101423f940c480591fee09cc0248d9f01da392c04981ed004243e435186a50f821f0c34486fd0e0a1b0c00691350452154416a8243048a3ecc01d8073025a02ec22b905e810f080420e86310be209d404381ef1eca386c7518f6b1eba07b402b8247031208a4215844283df0b5c0f74225a2e601420f7c05904ea3f1471d8f8b1d820bec0498131003e091c2144087844a3dac76580e71e3a04cc7e28e4303da024c0248059004209d487c86a30d4a1a9c3e087c30f7a1adc357871f010e019c21981ef052d10ce1f686050866112c7f8422581ce09d402d82251e0a3d9470d8ea30312091c11487090f7a1a9c335422581ce09d417d82d7044908ae70581331c01089602d8ec11e36091c05081330456089408846318c6217c2349c059014204bc08846318c621a4a35dc55900351ae6205844a8d6b024c097917321f11a4e16b8fc48d23174433e466d8f621c52318c41d040218c416b82751c763d947c5809305f60ccc3368f1b01d60f147ed466d825e13a2318c2d70c6119ae04990f88c83103433e463180b609d420e82011c763d94022809305f6039c78d82030042028402886a30f821b543828111025a0a4a20ec41d0be30b5c7e3441d84020b5c20e45e38bb209a22efc5df026204bc74245df9d6604cc788444384ea025c1998290844f016c17d82270221107613a8fc51eca016c17d80ed1f16025c2218ec1048e04c4115870d0f0e1ad436e841c88870ccc04b82fb04ea110c1219143025a13a60b5834f80b61bc437687ad0f861c2c36b834e888709d417d80970666016c11587070f861bb4074816b025e3c6a215c71d0e0d10a68e6822a883b0194001811087b3016c377870902d608a41e4c12d0486450a100c1d104010c860498051004a3ffc121807707da102c809832107560f0480b9009202a12841e443d1803207321e4c051004a48347ff4321952a107c29486b70f821bac3b08171051a110a149c05b045e08ac0c3824322a63eaa113c22f044b474436d42019f9e07d616d8f4283df0cbc7f041d185ae0b6479d409d8016056c00581550ce219d4195809d23d6439c0a5829f0bfe073c86281d1052619b20e8c00b0cea19c4195809d21ce0a7c2ff90c5039e080400586750656027487383d700220a6c0b1800900aa41b204ec00b0cea0cac33986410c7219c404e81d103de07d415085ff17ba15f411381ce83eb002c0af88bf064107be04e83c90cd9074604e866d0016058c0af8155063219cc31c86710c86052c0e883c9122e314c21480f70962150456141d1801241b40f7409d801619d40b1815f06560c64338832103a200c40fa809d0e9217fc150805483eb002c33a832b0c8218e433882250016057c19088bf03a1027604e805d0ce20f4427391e71ac635ec1ec827903122aa43018de50aca329a0e8c00b02be02740b181550ce207d46748ce519fa33b43a48c5904f2177c301808b03e607420fac00b0cea0cac32086390ce20f240fa8225854217fc11241f5801605540a583c90cea057c190816306560c64339867103ea16c487a8aa90bfe150c14f841d11ba088c460441d8c72190c6298429083a03dc25841f583ea341a214d1e70262320a20ec6731576088c4fe83d58a1a27d21e4c00b02c6057c20e84e705b6358a190c00918360b6c61342938ce619c414983c90ce204341908930879319c433a86ca85272b2c113c5e717ad08962be81cf0403178456541f58ce63514633813103e622da0f7c009184219b43398671029630540988916822f1f0436a400b80160564113800b02a2017400581070cda045c214822503c207bc5688d0f1b06011c8d98d4b07aa08340fa8d6d1a5e16c4122829318ea44720f7c22503c2002c08b8429020e19b419e8ad907a207bc1ea820d03ea0b6402e8159197633241e483330401089600584290016089402a442982b2002461982d918350f260ac8cbb199232fc04b833321b2090c12290e7198908061ea86710096214466a82011811045e0058107079210a40f089cb041e045a214c3c90016041c33681d71172045e1e483d50012310461581170b62313a1ecc3d91af5109600b800f07090f5e338867504810f2600581ef020e0f2456843d38cd2410a166c0a90035089601986730cea46ea0f7c00b02b233ca0e9c03520e1027602380491985002e04e83d5001633e43a4820119ea108c0e981ef0012307467880ed05b232da0f7ccef040233d40258cf107aa33b413d8009183a44546728097066607bc0f0820d233243620f7ccf119ca33bc19983410f5e33bc1ea8ced0cf2339c134824503f624da0e9c00b013a0f543a4820119ea2aa41d48cfa801702741ea80090c6219cc32286390cf2002c0e98c331b4635b40f78d83044a0834335833d1a5e09a4166824507a6139c0ab8dac87a726ec50182ef13a508960e9809d001607bc0048c3301da360c1ea8d6d0cf2) (q (ReplayFast.packedGroup 6 0x1eb60b680670de7457437646d7805a0b1c05c41eb8f660e120c6c18d03d610cc04346b5803e04c4112466b8d420bfa219c2db02be3cf21a9c3530dad09ce2a985808403173c2e541ed85b603b479e41eb831a062413981ed048e08a43849171011a017c02d820103d610cc19a82db1eba3cbc073866b01da386a100c18d031209cc0f6824704521c2c378808d040204c419a816a83db06340f680870bd30b6c0af8f2e886f12ac1cd43d985b603b479741ed831a021c0f6815f107507b6100818d010e0f6435785e903da025c0c4805b0d6a0cd42198243066a00e40f6809704e601240398077025a43b40b582250dde1bcc01291790d36452c14b838d0aca10dc3d6840b081a36d433e47ada04e41ac81846b583da1eb404b818900b6012419a86b508663c5c121803b066a01cc03b812d21da089449c802508163c922f4c09703d60cd43db8e310076062402d843304861f0c19a81eb012e09cc02490ed02d61bbc37991790d36452c14b85650bd218143008e6887b308040c68aa1122e2aa40f58031012e06241398049127a03a412182451e72450c03b833521da032c1ec816b22f21bcc8a5869b0aca0a5c30285e91ea624dc2fe4aa985b60632550c201031a04b48a1824303d624f248bc18d03d6245a248c24909212a5615882fe831b3d940c68fc495231ccc2754a1786aa12841cb49cb86aa0e024e3c019070527160c981c8926f174449b49b38cb219f24acc527092a05b48e980e2922f08040c6818902ce00c44ac8243122d24f604b81891279256604b893d80b60cd4219450b8a16141c07191f7022524e6794841f02c63caa363c6c7001924de2e5855b039919ae049866b00a2007c7424917829201ca46ec1930399236e076883a8403063404382010fa12366121864100ed230620680768f930b6c3e448b980ea22de16d8776916b0b6c7a748878ba609a242ac7430ced20ee16d8e92905f039c16d8e0e8fab09c48b082288fa3057c3e7c2db1e611f361cc8f4c8f93335c66c867c8f4341e42b1477799b2335c3208f4e84070b6c77e41f781da3bf20c6c18d040607840fb91271f551ae684d850709d506361008f8b012e063471d8777012e0cd43db8fab00761f0478d87a104861f240128fd30f860cd404b827102d61bcc34d82970c0a00ec3de86b88f9308943e1c12d00e51e86138805b052210cc38f80050f411f06097802104491efe1aa83828f7b0f041d58fdb1fae120c3ddc35507091ae635c8fd88f4f061c01187a6831b08047c58097010e06343bbcec102620cd4123827100b61ddc00284328a23174c13544918052061c03291cb045106367c580971aaa0cd43dd80b301ee03a47ed8f3b014606341219143025a05ac37690f70a22044a0c6c0a3012e0cd43db827100b60a44219871f0e42062c0c691210e621bc407181710922130c34a82f50e4a0b223ddcf8b066a025c1388f1b025e05ac379869b05aa0a42288c097066a05ac3779121008e038c87685110f73058c7ee47b780b609140c384328407080c71d426584ca19f23d9c35b06b21932132c03b04ca103c03b47b184ca19f23d6c09304e2008c12281870f4f08a438487a1a2e201423cdc187058e08a40d986f90e111e663e986808f2704cc3c04791803e08923c4c73f0a591e1e1fa87858e2a1b723c0c0a1044d10ce138843287a3004c1e8477780ae44923bac0571a65042e02d810a895f12bc258476d819e41ba113c27b044d1d8e02d91dc8ec3140c899475d84ea4822110c05704411d6e004906c80a3011402845638ca6158a088c059022101a602b8068845b016c116422980b608a2089c0590225019602b80648727012c1c9411580b20452071c04701c5019e02b80668593195c164447d8caa11f2240c655090111fe32a847e88f7195423d422f80b608ba1edc05d07b511e632a84788ea71efc3db47498f7e1dd23a3c7bf0f311c463e487108dc31f24370445f8f7a117a398c7bd0e611be63de86f88d8b1ef436247458f82325a344c7c10d111d0e3a287428e7b1d1439e472d8e8a1cb238cc7450e311ba63a286e88e7f1e4c3c847338f261e02391c7930eed1c763c9876c8e2b1e4c3ae46e78f261b9a1a9c7b106a51c363d887a68e0f1ec43ad47058f621e6a34ac7d50d291c0e3ea87a08e031cfc3c446fb8f0e1bea37ec7ad0e651bc63d686f08d1b1f0c34646f78f861bda33bc7d10ced1b763e786768db71f3433b462d8f7618b236bc7b90c591a563d9862c88bf1d8c22f43538e8e0d4a006c69500191a36346800c8d131a2400642258122011411246d58cc24302168c65d05a1171e33885c6862319d418844878cb6121a27dc67309f5172e33885ca89fb19cc27e44ff8ce613fa27cc67309f1123632d848c8913196c24444858cb61212245c65b0915172633885c88b9b19c42e645c58ce21712167c65d059d0b4e32e82d2862f19d418b43138cea0c4a187c675061d14063398500813b0f1c04e46cb801245ba361c65f21451afe32e907a8d7b0d741cb46b780123112357c00918811a9e0048c3a8c63002461b45f1801230ba2f5c009184d10a60048c24883b002460e4321801230ca100c155010d07be17180b8810f08040438fcf1fee3de47f2827300b206240f78f93012e0c8476d824703d60cd421943219fee07bc7c980971ef23f940c4805904e6) (ReplayFast.packedGroup 6 0x3c840738f930262019c0b683ed0a4610c4809844d0c2a15a480c40bb822e02ea085c27900b60124384914f22e245e48f480512296009400f838d0aca3b8c8358eea800b021c00380a505aa042c0048279000a368413e81531f2607bc7908039122e01da0f7c0a10f82008409780510d4a201c0f741138ba2172a085c32d02a6042c16b8edb0d6a3e4a085c32d04f200147c987c11e4209f4085400584f2062402d804905f60014117812d0e12453c8e3917122f247a49078051229600941c685651f7641ac7df40bb814204cc344811300ce02ec2a8839108ba0db41a942d584f2062416d8f4305f60014117812d0e1245c490780511e72007c8e38e9284fb090c13087a71f65042e6d08009007201cc03b812d044a19f4012840f1ffd02960038087014a17a4085821f85b6057c707410b8216057c0aa8279043e12440e9826585b63ce210fc1310f9d042e0aa815f021620ea0c6c1e51f1104560f28f38821709e40c4805b0092042c16d8f31022a441c2f791f30de208bc0b582f70d1504560b18f51085a107c7a988b50c2a1ddc225410b8216098c3e440a5800e0294088c2d71ef1029600382790312016c02480870222063410f8265187a392c71382fb044e0d3c11780a502da1c2c8a7910923d21f1435c811484cb09e4248826503a63eca132c1890f260b8413e421f80be04c42ef8e271f260b840748f30831b06240c68e4b0f260b84132418d843e06243c9818c8457017c09981d11c9608ac17080e71c1d07460c680f31e41063617080ed01e63bf2088c00704f2062402d804903a204440c68e4b1c4e0bec170834f045e383c0b6870b229e44248f481150a0e0584733418d85aa3b6c0c68eb285ab001c043851701d213a47c9827903123c84050869305aa08a2349c7090e161b1437886d702d63ecc19689368a2f07d4274c189044e0b84050827d84fa03a40c68f1084fb0634798411183a2001c0c481111c96089c17080a104cb383c0738e0a83ef07dc10fc0ed03e907de0c4822705c202840fb41d1810e001c13c818900b601240e8821f1c96380417d810b045e098c8a791e905c2383c0b08e67083e10b47328e690c2a0f2210fc2d71f2604bc79081fd81d207d20e8c0070222392c17081531c1d044600380ed03a207d2085c12d228601cc7138039025e382a042c2d71c95001e0438f651f8a021471d810b1d82001c0fe84e91f16145c349827d1fbe022400f8d5504ca1a8c35286a9022e4574378806502da090c10f82a7022204543e28615014a426c7ec852909d51a4e0438f65010a38ec0858ec1000e07f404484e91f16007c02280590d261a8c35286a90e8a4574378806702da0fb4291843108923f62349c51703fa022400f804500b2014413281e11fbe0a8c12180650d5a1d1421687b88a2f07f400f832d04120892274c155000d099602881e1055218541e18fd883fb04c40aa8f8a838b09f489d4007810a38ec7e28fcf04f6042c760808903fa12447d5801f1eca001c00281e10d5a019c0328243038a3c6c1328fd907da35646ab808708960a4e30b867c84cb00fc1db87bd1fa5071600386c101421e4c05c80bb030a0b0c1b881c500863f4a0fec10b1eca3b040988f8b02663c6c7e780e703a1042e0428e3b1ab2355c043810b03c207f47d5803b0da5042e04380851c763d946ac8fc51aae042c7c58091052600147e784e9004600947d582651fa513a604880510d461aa488881170de205b40af8f3b01461d3408985050f71001600386a300a2000c0028226800f0bec13d811722ea145c003822e852704b40978f1b007201cc1318d591aae19f2085c087010a3f147b284e9052638ec08581451e36028401082270a2e061c36c8fab22e200ec130805100ee02547ec840b077a3f4a28bc2fb022113a604380851f8a3d94096810b052705547e7410b9c76471c7d58d591aae09ec17d810b1e36444c131867c82170a4c38486f90046061c05082c70f36042c0da824306d601cc01e8fd2810b021c04281ff1271063613d82fb066213a2042cf651f8a1edc7c580851d82021c49c808b0262061c014824900ca1ac435986f90de206cc171816a810b021c7b28fc50f6e3e2c0c68fcf1ab2355c01886ed1f56061c042807f01323f640b18fdd0a2e03a407b8f3b1fb6028c24a80e30d9a453c46c82288a2f355c6ac86ed1f563c6c016822d85aa1e6a042cd571ab21bb47d58085045a145c0c380a1005a0b1c36b86c10d92045c37d8693043e06ca376c03104221b4e13082a50f8601da116c085045a145e78d80e901ee3cec7ed80a312b21ee2116c18700623554050802d058e1b5c3cd86c10d92201c1219111022e1bec3768077022606d40b687c5213641142b080e31fa63cec20580f11fb214ac7ed4085825a04bc8a191c71e36090c7d580e901ee061c79d8fdb01462a8404287b90146125429380e30d9a1b4c8a78701045a043428b4aa184521c2489080e3092a1ee21e4c6010bfe154c2e5418d84f60bec198818d1d8204c404584e8831b2aa4550803105f6028434983c9044e1b647d58185000a1b14108818c955304bc550cf1b127b03a40e847b782aa1eda49cc1d31f5524de10891c8922f0a9c3e1c5d50cf91ede7e780ed03a10f260c3827b014200b411383c90f35063605c826105860712043c18d010e3f1c16d815f1e7d))))) (q (q (q (ReplayFast.packedGroup 6 0x17402b87a70702010c1c48403081e3bd23d3c8990f9221c40fb8891101a131c45a81af0f4d22d602e80571d7e20bc7e048858f561c6482043818f9221c40fb8891098e1a2c452865900ae010c1c086ed080a20ee63f867c8ddb1a2c452865900ba1bb21c0c7c910e207dc44884c700ba015c1c0835700ee3bd2417c03d080a0d5c1c041f78f9221c434588a50cb2016402e882f03a2221433981f70cf908be38e86dc83ef1f24438805d00b220bc0e888850caa015c117886306e20fec3ac87570ed21c0c84881f710f61464225853e845f142c117482f8f9221c43e7877d0ed21a2c4528807a1221f5643d87d18cc2428a3e7c37511311f3638383f88f93121c31e868b214622923e0c70707f51ef6284852e8f73118c24347b787c202823d3c2d3104913ce28984f28f371d9c23c479388c6122a3c0c31f06051dde339867c8e9b19c433e4735856e0b3a385c5dd0d0116de3e287030b6d1c26150861a8e03118424446fba0b2094237cc6db0de71c342dc46ed9bb219f236cc461090d1b5e381870e8da708bc33e46d184562282364c65d0cf91b1611a83148d8317842db46bb8c6e19f235cc181067d1ad618c83108d670f8427c46b18e061d5a356c7670a1a1e342964693824613ea345c59f1131190628484ee88bb016402e845108c611722f7c1d10bd311542efc77d0adf1da423d455185420d0a28bc6e90ced142e38187c48a0f132423d847901660da40a7841902ce10bc29a44e988c613e2248c62f0cf911762788884886703641684431819a121a1ecc28d049d0e4605a813a871b1d7c1b6c71904a10dae21d83f886a70a7c1a1434f860a45a436f4347846a171a183c73309e10bf63e282b122d20c1216ac43907f109f6383877e84cb0adc187426385620c12117c5d1114208ac44c422d80ba015c113422b80ba016c0fa422981b20b4a113c43d07f1087e02c8057040705a409c41fd8a0a476c3bd878d238214ba0fbc05d00b6173c44c88a103eb15342dc41f1835e20920f7c80d0ba619f20f6c2b3064a0c1a0e8c45509e105ae0b586f300c906d601e8074831b0fa48b383ea831319740e541458aa6171208bc1171c4e022475941178122022c7004115806201d2088c5d9082d029603286f302d90286234851909f1021e0e381c905720b3a042c245030e1f5200ec55b0d7500262b785730c99001e1b0835f0c99001600380050012007472180911f1e0554052401d80120014043801d1f1e02647f8808b1d9635d401881171aee19f200ec00703da00260028007003a02440048f5d02aa044203fc3bb1f010026002801d0112024400380091d660b5c0aa8eda8013001400e809501220024003808700fe00e40428d1703a23e82042c039028a039c45c407f800a0074003807f012205543e8407f803a001c0f88005003a025403e807f000e021c042811501420b5c01081890092063401d803d1f663ffc163879b048607bc09681b50dad07be6d080090c8201e20dac6c10d921a2437d836b0369063608b8da1001219f208ac2d71e41021616b9012803b00140038087003a386c0428ea301160f647ae408599ee33e4018808501e63d7404c81d11f09021616b8f79006205546818cf919ee1bb47b18f05005a01fc116401d800a001c0438085003a063408a8e01011620bc713411581e603a408a41e588c212120c6c01d031a30fc357803905b6383c0738e27013239940e8c1170cf90636074815500721f3c04c88b50f92045e13188c0803b00740aa815f022b20ec04587ce803b007410f410b8ea61df4275401d8062340c0aa815f031201f403f804903a6099408582db1dfa0074050802d0d821d54344914b068a15942b587cc82170b6c0f74085800e042c042893d03f9042e0038189000a01f403f80870216045408b818d05ae3c847c980a10132404c0e98fb303ca00c40c48049005a1e6c36b82430d8201dc3aa86890816452c1a28fff0aca0e641a39008831b063405082271db6022c7c9418d9e22022c7424117800e0624043800500fe042c0fb81159c961e04705410b825a042c08a85df238e045c097818c822f079478b4115821604b41158115022e03b47004117a38e03b40f28e30822b045c8e381f505c2045208bcedb05c23a4a085c12d010a045c115810b238e236a08bc2d703a1042e042812d0456042c0768265022e20ec016914304861e6a0f7cf31025e3bf20e8cf21025e3e4a08bce4b05c2383a085c1d11c15029616b8fe4800b00140038433000a3f9416b8006803b028436b4005800e021c052801d0009019e1598734803b17a40f8801d02aa062413c810b0452057c03340bb8e4e0b22033c279048602ec351875522961aa437886a522ba012402d874510761f3c00f86b502620cb40b68067054e10c445a861505b615a47a940bb80a2009400f8ee310760ec41e28eeb0da23bd200ec15503e209e4024805b003a1a8c3a2815f031245d411482430d521bc400487cf017607bc10140bb82be00e4039812d02d60cb415381630072434c03b812d0baa19f468b8cd71bba05b4051850a803b07c49078051003a02ec13080770786057c45b40bb82be0992002c0050222001a002c0a5000e07c40438007014a0b5413c818900b60124002810b045e0bec17e8d9f1db6007c02886a30d4a1aa43aa874522ba201c378914b0176) (ReplayFast.packedGroup 6 0x110a2fec5c10bf9375e1bb8ad09bab166c6e34dd18b3616442d28bfa9aa7420c1d88d529b9702d441d4dc78b5216944d64dc5972a0ddc5b04065803e01926e0c191039136f623184fa9b6f155c00d4065811201940284db3812201426d7c5d10ab20f7c2e24dad831e077a6d4c03d00e5369600983969b470abc82f4da18c6a18bc25b4d97873e39b26cac14100e935e622a8478804f009c6bc4d8ba16e14d20b5c08b02d5362624c80e29b070ef41e190209afb0ef46d84d79826a1eb26bac5831ca20ed472e45838752160a034c24b00d135ce111904a9adb179c6b4c3230d05359e3258d638c7e12da6aec3ad077239426acc3bd078a408a13cc2792295355e2eb867c9aab02743574d5387860f148194583874639522bfc5830c7615fa6a7cd4f1eb604cc7584d4f826a04bc7504d4b8c56126a6a3c3e10b8935162ec80710831350e6a18e091be604c47034d439a8637e40998e129a8704d40978df69a830c6c0b480b51e1534e622984789a6f1a143c4c7890fb934ce12a82a28f8f114c3e3852d0ee21e2a697c18904d9170e2e085c30af534ae2028d2986ae0f92693c33121d5066e0cd81d69a470cbc1028296808f011c8834d21828201ca68ec3650c99346612b8d17832e08ea68ac65d20a9344e26b853e9a1f05dc2a14d0b8db61c342d94d078e1a1dfa682c6750cf9340e232838299ff11a427c81f1096d33f62848cfd0c4e17ee2d990df0d01073e33885fb039d33f6284893919dd11d631384750ac533ee0a5814919ef00e403b4cf58e2a1e72679c06319e31b6c38383fc99df14242754ce98bb201c41354ce789b61ee2672c03d00f53386079834299bf0b647d34cdb8a9e417a64bc655192d33660d58f3705b63ea266ac6dd0e7e333621c852c9993137c85144d589aa1f42661c1af059132fe0c180fe99770a848614cb783060cfa65ac325209e1a0a46dc32511b532c63288c90995318b4653c71d08f1328638e862c99370a843104c9785663246192866a991b17743414c8b864a1a0a643c5f70c35320e1ba847898ff0434625cc4b0ced31d6382872898db02cc0a64c69899e1b62631c6770dd204ea630c3cf09d5317622a847a98b31cb43b74c5588c613fa629c01f00a1313e28184ec984b1b6c34f860e984330946108f0b02663ab2612cc251ead312e39e9190988b074c1a14c418a1213b261ecf7d1f2a04c476f4c3b82fa0cfa61bc17f029530ce3a987d8985f0a143074c2b88aa309e2b787ca845f08bc23c4c259dfe04d474e4c21825e04c473f4c1d831e082c0ec4c1b807a01da4b8c97f06e625c260ac627093530462f6874b8d3a431a335c2230cd5067e0ce819f0c990f6e326819f06290e4e82284c30a0a1dec3c6852e869b108c1a683930e960f6a051c0a30ea1303e7c881311eed303606782d2981700e45eb4c09981214942958f9e981340bc2948f9c97af095c03b4b2b880619f256ec23b054a173c2e24ad984aa064411c4ad788d21a4a568c54d0ac52b2e02181ea958b1da43d24ac38aee077a032d1df00c92b062e885c69577027c0518e728ea3011c3a8442b830e09248ec429184e20a4421591d89553182c14b4aa189420e6a4acc5b5127b0c6410e830e92731ccc3ee89378bc21a0246dc2230bc23fb2460c071029d22e645c88c112aa23662ce8a829183169c2cc894c91732a3c4a985a1150122de8d287dd0e7e130429748b586324702452c4dd0cdd228e0c181f6914314343e3489988a612ec23d489189be19ba41dc453107521ee28691a510e314bc431c73f0fb920ee25d91a508f61da43ec482589be1502406c0cb059d201e06982ce8fab18fc16747cf88d213ea345c5e10d0507be3ea81ef0e7e1c8c38e868b114a12e4403889109ba13643e78870900f1a2c26f88a48f9f21ec286845321221f3c29647eb8dc21e323eac6dd0ca622623e7c4b9073e126a3e4c70d0d811c4e231848488bb173c33e41f186ba0e620f7c1f103de20321c0c18103ef15040b1833e83e3226434588a50cb2017402b81f70cfa17642eb85d310c6228c4508373070107be0f7868b114a226432981f110e20dd43e741f180ae016c242864b08ba1dfc336871303e209421c4c6550db507de34590c9114907be0f781f7101a176434588a50cb2432433e41f783ee07bc1c487c910e11f3e11788068f930da434588a50f9212f43ea47c983ee02cc1fbc65507ed1b4632a84c707ef08bc240438980820da4059837b11320e2441280c700360ae4389870f07ee1c0c33886d08e27015c02d82510da7068c84243f78d16229432c870f0e061b4a1c4c05700b606bc1288713212a1d1c16486290ac50e0621d83f683df07dc431838106d21a2c452865900ba015c1fd87570ebe1c0c3748719113208ac450867103de02cc02c805700b604ec12887eb035e0e22376c04107050e2606c88248703423c0fbc7c907021f3c0fb85d906ff0dfc009838883ef1f3c3e4887103ee2244263868b114a196402b86ed105e20ea376c7c910e207dc44884c70dd91f3e3e488710f9e1f2443881f711220e04263868b114a196402b805b1b7a3b9c7f7825f0cf91e9e200844687031f2443881f71122131c34588a50cb2017402b805b11320dd41c08dbd20523b9c7f7867d00ba015c20385bf10c6228421c83f787ee1ac411543818f9221c40fb8891098e)) (q (ReplayFast.packedGroup 6 0x238e79b8af880df01bc09388df0a5619cc1e3821d020e3d4c0ad85ff11c619f255ac2e31609239649a80b51735238e32b88e31dfa3c2464f80b511c9238e32b88e3193e02d417e8ab4993f32bc64f867f19653d7615787530f493d6e0c1854280df041c10e83c7024e469c0374f578ca2195452b4eff8bce1a0a037ceff0caa01ba7a9c4451ea305442a147c99dfa1b6c3e48be69e9f0bbc5f44f4d97e60bbc58c4f3f9e7e3d0e5f482ef16293cfe32b8efc9e7b0b9c5f94f3b82d2362a79cc2ef171d3cde1778b989e6329fc2cf8a8c9e5f3bf44bf82f1171d3cb647782f111653cae3f58ee69e533bf42858b209e170dd45684f0985fa2382471c2fd11c51b8e05a81250dc61202092c169026d01260248673024e237c0928491192b237c29581590ce626cc0a8844f192a1384878829d00aa03f23f5c0b50fd537be1738b2299ff0bac46b4c958ce619f4319910319fe43c430a857c992728bc2cf8a3695630a7c19e47eb82d214d43f58136944302d40b48f09065e3c2a46fc011048114ae05480dc869f05a4597427f946a0bac54741e395162a14530843f206d0496024841907ba0e12037c6db0f8a1c348b48def144228ca024c3dd04b6095c200806f024a012204cc27f0cae078c32b8c63013109fe5398d2f14ed01260838673043a0f1c121867d0c9e049c1a7804903c70bf45584049820e193c10e8049016a026617e88de8093056c1208015032e054406e8c95191e324c6578cab193e3274024827f0132107c19981e2869f29cc77e8a76824b095c02f81250a560d3a790c5ed20713c168ea8682869f08741e3834f1dfd239632b87c505fa1c0c3608ab6869f195c0ad8107043a0f1c19e834f0c4219dc47282fd0dd2080c549434f956a240457c82b1069e080a77fca4f14a634be3298efc8a5704a4118801a824b095c02f852b024a34ba472c2fd0f8a239438186c09a5f03746974efd8a9a1be2773c2ef125135661778932953f23b454f80b505620d3c09d4d2f82b619540838673043a0f1c33e86591a5e049c0a88d590f8a318c8b487030b7218a42a6830511c1399e360870d1c95318e32a80b518c535668d682ef15be35044994d2f82b60cf2295c6731ab1149625c8d2f0a4a14ac60484771e2934be697902d0a4e3e6a6f7c5b90c5215341828a1e9ab3095c6f78d5894431e045104df1899212ec5324d598cfa18740a8865902b6195410e83c7068237c41758d589be328dc5178599146937be12b91889ab32a3c546850b8a161b02697c4771e5a149c78940a581160292013c08b004d348e33d8d2e99fb09d46914aa981362aa267cc09721e501a601480688b070ec42c14ced87623562412c5e119f920460bf882489e7116c279476384f61d8a3b0c0df0ec11d7604b875c901f0c8c342422181120882027c05900ba33e402d804f19d9201633986750256005c33883eb0f9b056c00545bd8b7e101c12f8f1c800300042e787cd113a206c402805700ba016c2e98df110210db601d81cc80031f3440d880f0002015c02e8ee7100900060008def06da017402b8ef700ae01742eb805b1d96206c2de908b1d7516f602b805d00b23a8c2de8ef902b619fc76d45bd8bae016402b805d1d46016c76586130b7a0c340a88e669deb0fa41f3846306ae122a721c3e907ce00641b18693047d37be40d88050cae017402b8def1c8610bc6fc4e438002206c40283ed1c853b361c184849c87015c02d8ecd07ce0d5c1ae8ec7073e3b226f7c81b0f9a3bf440283ed1bdd05b62a785b88003206c3e6836d1e42203c77a880507da01dc01d803100f204b432b807d0002016402e805700b63c147f98f6b1f5e390c0a08eff1f1e014435486f102da14a46fc4f25824613f2790c81b0f9a20141f68efd1e3b01dc00983e69e37048c788c4fb0c960c5277fc1ad0352202277ecef5101f201402e805700b6203a131c05900b6098a6f7c23b00320f9a1b6c7cd1036201402e805700b60db4407c80f1be2226a1b6c81b0f9a195c02b805b1dfe3c4477e81a30cee0db46f74efd80b601747d780571d96195c4028efd07da3c7403d80391e353c7602e805b00b23dac02b8ecb02863c6e1638f1c9e23206c32b87cd1dfa3bfc7888f1780ae017402c815d1d45399e02e80571db63b5475983410666399c4014f11900a3c161f68077002208ea77fc81b0f9a195c4028efd07da016402b805b07ce0fa400c801309ee08ec03b8e9a9dfb175c44e850b045537be402805d00ae3bd46f788089deb201402e80570bae3b9e6f7889c901f229c2eb880e9dc70c6434247cd8f9a206a756ce0f109d1f36402865700ba015c36d87cd08762012734c4db0a7d399e0d7884e9c97195c36d4e31850a0d02709c1830a81383e0d782509c170ddc704c78507f537c60d782511bd21c5a1b5c05d00ae37c43d4871506d5381e0c085429c03048c6de4df98f9a1b6a430d059049d2016402865710c217542e8889d1136142c6f8c05d00b61b02402c05700b6166c6f888050baa174445388111bef08ac0d7836d0f5520166f8805700b6219c40285cf035e219412886d7045537c62eb85d910cd37860b382850685206e02e80571bc220a42e785d5104e206c4118def84561ea46f4c7151bcb0dcc1fd4de19046161c2cc81ef214220b20edc18f03b5377e32485809bbb0adc1884dd9848a) (q (ReplayFast.packedGroup 6 0x24c47ec80b51f8e11543e587c50ed2426c23d81d10972041c2a08f2f82aa0c42498cbdf1266115405a87cb0f8a1da484d847b09d612e428984ad17811f261738c068bd316dc7dd456f9e5e195c4988f8f0cae1f242f4856f1f4a20942cc89129f4b209448d456f8cae02d47c986f90f961324313856e8bd33e9432b80b51f263bf426485e917a524c64988fd7972e2e642cc8b8a926324c45f98be50b322fc2498c9311fae24cc7ecc59912493f5e32b80b51f8a13246158fc78b322f427e2cf3f17bd24c65ee8931180e177e6f784550992177a797cfbb1e5e3f145398a7b0b3229e27e2cfc51f8e16644128a689f8f20945384fc594de2a04379c6f31bdd3eee5468a7f0b322a2a7d2c6571dfa249a562cac508f53e5e77e8a809ec7041c1884f618a2e04f27a7c4c70bd317a46f74f4d887e362a79fd0611bdd3ce615683109e6f179c3404f2f949629544128a4c9e5b29d42c58a729e5711546d14f278cb2341278ccbe50b362fc278ac65f0af524c649880b5172d3c1e17182e512d93b9e0bc833e9d6f14242868b669bdf11546774dcb88f2126c6acc39f0a59327e00d82bf175711b43264a2188aa07444b5d09d08f123b62898baa919f246c6e58ba68727010c1c242f180920bc446783928f371e6c5f948eb8e661f7440748cf87d60d5c12b829d002e004c06e867508320a4c31b80550622232e0aa85ef82be03ea1c9c04905e20e4c2f786751e0d17be12d8fdd07d6004c33a89b3002e03741ab8fb3043a0f1c2f786571196233c77e8f4f078e087432b8efd07d6005c00980dd11d623f45ba81690a123adc7b081331e2923ae1e3821d0cae3bf41f58357210e23ac175892891d705a405a8f0f07463c32467c21d1bdd232e1718f268f3714245ef45ef9fba19d44d98fb30bde0f1c10e8fb31eae3cac7ab83c7043a327a2f7ca5314da23545198a7714fe2a3422a81690992188421785350f1a0dd43cd43938cea01241f589b305e20d8c7d99087043a0f1c13784011e2617bc0b3815502a60c4431f84b70726195c8d788cb1dfa3b9c7a748cb9ab23cfa1c9cf571442233c4658a2b146e0e4c51445ef878e01248438fb307d60d8c1b28357002e004c06e82f10cea26cc13784011e2608742f7830902be23ac32b88ed1bde3bf47a7896b1e7123b68d68f4d11da3cda67fd04f101d23b647682eb126523ae10e8f571e323cac475864d1f8a3d5c67f821d1fbe05a477e866314d2180c53e85090bda3e9278cca5314da23545198a770a4a1b8e2848169217117be10e81651e32195c2f78def1dfa1b8c5bf832301ca3d0a371c6e311fa3e5c5ba4def8cae3bf46f745efa35a17bc5c1832301ca3d8a2f7c5ef16f23e5c4804f199eae3c647958c9f9dfa327a795cefd145d3c6653688d514663e5c53b4f138cea150c783c67d02aa3eea773c2e31ab3195c77e8b0d16460e4c58048cf919e3f7c51648cb9fbe233446b8393119528865368a77151a0e4c530496b9dce23b605a81691e1e3c341cf8f1291d708747f246e394423b9a2f7ca211ab10bc602483eb002e004c06e835706c63ecc33a9087043a0f1c083830d02b20544475825704aa0a747ee89b31e560bc414980550c5e12dc27080fc85e3195c10e88ed1e5e23b432b80170026037410e85ef1dfa1b8c4ce82f117d11b8e3718ee68bdf3cfc29285ef1e5923b600b801301ba238c4768d590dc63d32476c8ed16322c7c587896b0a1202d40d68f188dc7149405a81690dc6049478385611fad3cae1e38fc71e6122be17688ae91d701240838fb30cea3f64299cfdb0a66195c7ee821d078e26cc4758efd0c4210bc79c8f2b178a2fa448e81d108aa132c05a85de9e57131c79548eb9366195c7ee821d078e3cfc4758efd15e923ae26385ef0fd723bc2cf88ea8bdf195c05a8efd0bde2c32299cfdb020e3ecc33a8fdd07d6005c00980dd06ae0f1c310842f13663c9c3f58b7912022e0c5cc81690a121904266853321361e2a3f5cf271e9a131c3f58d589e4f23b458c8b1f15f22c3c05a850906ea3c9a7edcfdd02a20c340838fb30cea08741e38fdb13663f1e7ab8fc71fde3fce46b8ff18b3e23427f7cefd14d229cc7cbc50902d20c8c7cb4fe59eae18bc25b84e11fbe233c46888c9098e3f861ba8dba9fbf3bf45348a73150629740b483929f8f3f1c5134fdb9fba0fac1ab83c714a629b446a8a3314ee07443bd878d1fb53f76222818c9fb705a420c842f20e93f6620086209faf1b7c84d81d105de2f527e7cb1511d62bd47e78b0c9fa723b458c8af9161e3f3e32087798ef20e427e3ca2b145e0744379c54d0de61dfa7e2cefd14e53ece14f8fb31f7d3f0619483109f7f19d433e83291f7718dc1884fb3861a46e2024cfaf00910bf632b82fc9f5f01c408e8fab82e6052a7c4c44f1a89215642a83369ea73e245c745b79dfa3d4c2db4fa9816a22627d3c375212101260248f9c9f3f0e5c2c24f9d89f618d43bb4f298cae3ca41778f939dfa142c6004f8f9dfa142c5c64f8b9dfa142c5db4f8985de2bd27c0c657016a309a7bec2e316453de61718b2c9e873d0c7bc8f7d05d623aa7bec0b510760bbc5804f799252372c5dc4f659ec62be41758b989ec73d347b18f6505d623b27b2c0b510760bbc5824f639266372c5e04f538bc22a02784c70d195f1f6c3414c9f85d62a0a024c06f0091) (ReplayFast.packedGroup 6 0x43768508b8892570fe4129842f050a187a485c1af06ee242c49986550dba1f2c38e87470ac6189c2a58479125612e4361490b8caa1b743e5871d0e8e16242b1892b0c4e242c23c50db8bba1c2286cc63f2175433e1bb86550dba1f2c77e87150e8e0fec1248dd6a10302d432a87e9078e278c8679080a1a3114c23d4d1d8caa382a4fcc3631a39278e32a89e3141e28641bb86dd0e3a120423f84b908a2114c7ae89f8a10342045ad50cf80c6423a864c6db0e1a42a2863c2e519762502862c0b507f61d643af87690dd211fc1c88451020e13ea860cb5f21422d6285bc1af20df0b24315906ea153153c2f685b2a13b018c1fd508f8dba1c541b883faa107323430c508193c641fe0d7907b855e02ea839c2af059141c60d78dd6a0df132c23d46fb80c61bea7a1c0631e8641b627d836307cd3f4e32a89c114fe290c7e7c3771c13018c7044faf9f5e295a7ddc2e71f753e767c58f9d1f5f0b8c57d4f9d85de3e4e2cf8af49f17295c2cf8a4e98eb31d41644f658f3a1e7c396871d1ea30b24315847e9e87041c6314f138b3e28ba6b1c5dd2151350651f8a411a4717b4037494585da2512685c21b022a09ba64ac2e71731242e25c84bf121611a47c54c85853e0d4c635c15506792bfe18c833c945b2f8c25d8bb292a31f5c40748e388a6309a467c4391b1523361bb8d3890e729fc2d08950904f05a43f6c50d21711fa61ae83e68ef32a0c6978a8c8dc7048c27d86351a0914ae17489548133012404c8445119a150a04cc6751366012429585b7210e0f1c1f583630132149432b88e30fd21b8c5b98b7f16d21534157845b20bd1b8e32b87790dc51fa63f4815b02be358c18a47e9861e0c4c31f8159096d1de619188728dc72bc4413850906321b741898733020e13ba292ca4b144e293452b85090646455a04cc0490a560fac1ab80990832017c0098363003219d44d985b7210e0f1c32a85250dc61de43f4831902b6057c18a82ad0c7e12dc3f688cf08aa3d0c46fc54d20bd233e1778bcc919b05440aa83128133004c00c8401013209ac14e8d228ef319d44d9841900be1de43f4831902b6057c18a863f096e195436e87331bde0bac46747e98626041c3f447798ef2041c18983150632057c31f84b70caa1b743e28733209e37bc8d28afc8fd319543bc8c630dba1ccc0e882eb12351de632a87e91f9e177403746e3809214ac1f583630cea26cc2db90870dc60c640ad815f062a18fc25b8f648dc716dc1f58357078e0c3c1898637020e026420c805f05c63f4a292c52b07d6005c00980dd06ae0d8c33a89b3009216dc84388cd063205540ad815f062a18dc31f8099096e149453d8a6711be296a292c5250ef2195417586e2919b19541f5835706c616dc84383c7061e0c4c31b863f020e056404c84b70832017c4668a2d14ce296c54fc3232051233632a86770dba1ba439981d1119a080c51548e98c6e341246fc51322ad21ce32b882705de17a45be48278bd22bc23f6cb0b20522bfa3f4c6550c3e0a740e5826d00be1b74631873303a223a2371c8d70dc629c23bcc655145617a628491548b6f19d414f826904d61ec431b856f862a14ce0ad830e813319d404c452b8092049c788409988020a4c135406f8a9a342a024c06f05e23e4c024406f9f5e0126024853305e10126037804900b214cc02b8099080219cc33e862f192a315a04cc06f0ce6012410e83c7013214ac2b789b30b6d15be32b8efd0a162272295c05900ae209c3f68c6310e5026602485330ade3e741e3821d00b2015c04c88df0a5605440ad85e90ef21fa432b8efd10dd1fa632a8efd0fd2213c6a0883c8ef334bc41145e980b2015c41387ed10e62a7c6a0883e8adf0a7c3104533809208741e386750a6626cc037856f080211142ff8c6b0bd21de2635c67500ae19f41948c81190a31aa3bcc05900ae222441387ed10e61de40e8456f8ade3c4c299456f9ea214ca037c06f1f3914ce33a804900b2015c83684010a66315c33e4533a0ae41b42b783eb002610041ff86750092015c7d98533053a0a4c02a8c6f077a304a836d05720da15be10e83c70add14ce33a804900b214ca836d05707d60d5c20c82570c4115be793856e990b19fc6425057824e3e72821c5ab0b26269a81cc6630b0940de32d8d04a063144c27550298a26455280cc2e71ef90b36242848706ae0b3280bc50d173d16de2db8d2f0ca22a0a80ac4dd09093f16328865315050bce7e28bf282db0bcc4a34049809205b417850138bda2f3a804c01303953ffe1758b209fdf167c5e94fe588a61d4a7efcbd51fb7166c5f04fd988d6006a7ebc48108f20b1c23a416d9f2605b27e3c2eb14613eee1758a269f4b0bac5174f9785d628b2379ca830de629ea7c9c67500e219f408d86371e5f3cbc0a5450788aa37bc3be877b0ed21e342834f8f8e661f74340416d809205b41784f8b8cc612b27aec66109593ca61ba847e9ccf427c0e847c98e3a1e72178c24100320faa0b6cf2705e2012484383c70bfe05b22f4c5e91cce3d5c2db45e99e523d5c7cb416d843a15bc33a90570cfa193c31b862f0c6617a43e4816d0c9e142a48cc4d7095905b610e8f931f1e08740b689271232153422a8f5d0b7124c6157875282db02d477e893117a6115423d876b0e1a05b42bd8bf8926312e425f84ad1f151f267eb90570f92)))) (q (q (ReplayFast.packedGroup 6 0x242e2ea890a93c701240b6806113c60b9c57d49e38cae0bbc5be8b8712571424492ccff0f891c0e14e826e8a4b01247a9816d8092295c03085251202289c47885d50a8605b4495452580920184292416d8092175c381829d02d9231685490df11e9177e653879c8abb11542298ba68093018402485d507d1141e32a8bd11e7e2f92179c63f0af5012679380488133162c542404985e6141c0248061120202644808d0f0b3e249204ccd0f12650126283806100920f1c04c855d118a2fca2aec55d0b3e2f922aecdef0a121324399877b0fba1e34162c6811ac614b204cc655140229b45e88bdf179206bc26485df0dba1b6c38e8705058a3f5c23a855d20bd012603083e900920264682863702360c524dcc377045d248e2638c828a0f3c9c03085071202248c2a1892b87d60634009817700e5248e283806107d21114485c049013235140388357072609b247ac5ed0d011a6622a822e8a0f0bcc32a8061210e0f1c28382e711ea1534795869891f31534385c733055e18b234cc65500de17742f6909317b63414317857a8a0f19541e38507150629c453d86f30a9a11546f78509043a1df439987dd0d0a0c6434c87528a0f0fa42cf83c711a229a45398def0a12141c39984010fba1c2c30c48f385da2532462c6551e7d1c0e04c804919d11a66156830e85e723cc34c8061025a195448580b505e6199c84088c50e0641fc1e388f88e072f945e883c71e9d0bce48580b5025a0f1c17988c507d10bce32a870305e6177e32a85df035e1f2c84a876920dd1c0e3818bfe921704b432a83c714da3f4c46287c514ee426c6f74901888a0fa247cca011e9e28222efca010bbe2822479c061025a02641f4470397a2177c5f2469991e604b447880990d3202d432a80610cea0f1c38184450a7e12e44d988f900de1f2c2ee87470ed2447c87848f98caa30ac5ea4703816a19541e3870300de1f2c2ee85ed0ed223e40d788ff86ea10aa47cd087078e43c41f583651e2a281c7a789fe8e07195484383c711ea0fac1b287cb0f8a1da438190a911f217742d9862708f612e43e886c3145923e678a8bcf1e9e2f8a47bca031bde282a47ac65517d23cfc5ea48f385ce1a62478c06107d123161f5801300e63f7234cc061210e231434c8655078e01bc2ee8d0521d2232631786330af523162cf869890170ab418a469980c20fa432a83c70f8a426c53484551bde13ac5398513088a344c52e406180c2415c2ea85d7078e449434c880b167224044f78063171606bc32b86db0dba19b438386e704a2094c1fc821d050a10bc78881070272059c2a18b8304060d0c57c480b8d32415c2eb85d5224a018440588fd078e2314481865700de42ec2f6865f11fd2316333911a91871264745480b91861a6432b905700c20f1c46288c9035e202c2ea8b3d0cae01bc85d85ed0cbe2cda464c6570bae0f1c4f990a12231231632b8b8f0f8a1c0c85490dc91870b9c34c480b80c61b6c037866d0e0e17744954699a0ae175c2ea912500c226e451c88c900c6293c32985d514720f1c6f445f3843a07d2030d0570baa1fa42eb83c7224a01842f9892511aa231448588f88be717542eb86550be63f4c05a8699035e347436e87cb0e3a4254164862b08f612e4334866f16c51a6605a82e713c517ce32a8b5b14fe283c03180b518c61b6c36e81070e0e1b9c38e87cf07f204f45da842f02ce22642a18be480c30f1c03085f3219e415c2eb85d5224a1a646a08655078e1b6c38690a912460b9c85089288d3317cc6a0806120ae17547a145f39a82415c2eb85d5224a17cc2ea88f50caa0f1c34c82e711f61b0c26c84b909be23c44798dcb0db91a6632a8d2311ed17ce6a0806120ae17541e385f3035e02d432a8efd0dba1f2c10e86e70e3a425478890b70592041c31582ad026e11ec187816709720c64337854122aa149c5ab45f38caa0f1c36d870d21520b9c860442b816a3d9456840619a82415c2eb85d5224a018421590570bae0b9c85088c6885710ac2f98d41078e02d41bb86550db61b74383871d07ea0efc24045f3a0ae175c2ea91251a82018417390a113c910ae82b85d70baa44946a0806105ce428450940618002175c1e3908f219201842c588c280c30ddc2eb82f7078e02d4862806106ee195403786db1dfa1b742f985ed0e0a1c744058dd708fe069c215845708b21a62864c6550baa175c69189e0a11f19542eb90c91419350682b85d70baa44941e3912b211e433c1e38d410baa167c8508a46a11f28fc46880630caa423a6a0cd41219e44b26a0c6550baa3502896c655219229f2895d0570bae44ac89690570bae167c4de512da142270a895c5d7137a162c4df51298a1a1a02892ce431e3544861578694a23f06bc87d511d9506162c544511b85ce240a88cc9eb1a4627b288bc42f1b1544562668b7ea2270a8419e510f87722b42884c4cd13d1372e39f87230e3a372a881c50d22a9372e229850d1b95440631e90baa1ff0b6424e422f8caa08ba87ec6550db61c1478550fb8a9a2b441b484190c32188402f85dd050a16cc36b8252a1f3017c09e50f785420ca419e50f5888a150a879c1af1e1543c61ba8481098e18642228a0aa1db041c18c8316a1d33c9c87450eb888a14fa874c5ed151129d62f68a7499eb0fec67a85629a3b018c68e4de99bd21b72870c03b00f5) (q (ReplayFast.packedGroup 6 0x25ca89bc03d029944d61b8822ea2670c440aa8cfaa26309241fd512f863230ea896c5e10f311a1e34e87d70d0d44ae05981488d8f0dc484842b5816643c205cc2b50d8e02e2892c2e31611202e10e880aa23f05f42a8511b9732415c59e511988aa13b2878c077029943a622a905298831154620494585d6251286ec4cd15e543268648a7b098e295a864c4cd09962932863c2e305ca25ba860c453045d42de86084c7099a42da862cfdd061d430686284cb218143165b484c5170d430625e8bb0a16f13045b84f53819a13747a98486a15314245365093819a306e60d814ca11f17fc2bd5081856e41fe06c82cea0df14342848a588a5714ac51b5057879e2ed281ac155029140c60ac80faa02f3f7418850159406476c4fd4fdd857a0afc00d4fd38f8a426c8ed84f115ca0f3c5824fb38f8a426c8294f5d86ae0f9a4acc3cf1049153e2a785ed12b21a0a7a7c65f217d3cfe2868afc985f30bc1a04f1985ce3502700c3970b0131b60b19096976b1f1484d86db0e1a14243208cef020e189c2dc9155043a2ed25c8c525234a1a2c5dd4b8386461a2a55ac45b2061240626e89009403195c3e586db212a19b416482510d6b017c636450789b21b0a201cb83080627bc283812315ae13ec3258311063205540a48329016620ec55a4507878e23542018b8313de1ad41e3859b0a0d1ad632b8a0102462b5c3e284fb177e413c32586b5234927be46a8657172e27bc5c581af1c020f1c8438b790f8a1b74284904f21361cfc5c884eb208a11445b686810cc612b430384b90a5938064f788d5172e048c56b8f1b09f62db410e864b06220c648d287d70e220ca48208af897d7161c8508bea97bb197c0918ad71e360f7427d8d170bfe191c7cf4a018cae28025c8cb791e9e2e42500cb971e7e2f72201c65b11aa100c50085db1a09280632d8a008807100c231848b0166380480a8c838cae286483f8bfe9707235478c44d181ea0cfa201c3e909a2100c46a8e010cea26cc548cc070b362ffa268ce0109a22a442458485170613745ef4b8381660f1c26e865714322ffc0d787cb0f8a425484d8c8305912a461e3863d152242fc5ef4a9188a2195c5c144d19c02421c32b83c717922fcc7ae84d115222eb27aece0117e63d4e31e90be9e9f142479b4f438e921df2548c45b0dba144c5484e0191aa37a62d2859f17f92e0e36e873319dd290e1718b0e9403100c68248d591aa37a24e0d02d206a0e947364901819a123246ac0491202012423184fb020e3804166865b078e2e0c68285d71e86235452189c11f8a28027a1c65708c613ec32d8d050bae041c70083c705ce2d8c4998a0114313c862eb8d04859b01241668b5b07d127b60d789ec9cd3142480b42cd80920b34480cb8309ba24026fcc323234913462688f5c859b0b346f4cb8307d1358e1918b129a8b14244074d4185c62c6a691c5130a122ec268ec2e316250bce1798ca784760c5264ac0cd0915320e3158cee927706bc49d4c2b820e2ed618c8312970701245adc65b141f175468249e3877e0ee41d690209217144c5d447878c920c3a166c0490cb60f1c2318e0109f6041c68285d70baa242c1668fc511ae291c50089c2859b242c02484630cb634142eb8e010cae0b344638929035e153450742cd9216012416689e316b6196c68285d70baa279432b83c706e6431c50584390f0d2d6e024890b13c606bc2a6865708c6283e3e582af13cd27b63e589e7a12a1d1c16489e70ac5278e32b865b1a0a17542eb8a1316be018c5af83c71202136c5f484391bf1242e0248e0105ce3fc417383c70092118c27d81070cb634142eb85d50b3e19444f1890b147d27a6059813a92171b6c33b87070dd227a2480c463141d1de626d88a2859b0124700890b08c613ec516877916b60b3423189ed0cae0b8c58d89dd035e1f2c36e87470e7e2b441b483b9076a1214296850d09a62c22166cb5b00923804485846309f628b43bc8657059a23ec46381af0f961d1c1b98ad0859b01242318e0109f62d6c2a6890b145a1de41e382cd15da2e0c4ee42cd8092118c70084fb059a2d6c2a6890b145a1de41e3890114162d5c5c1c1af00c60dcc67a490188c613ec083890096b70124700890b08c613ec51687790cae284c5ad89ed16463804494865708c613ec0838be90dba05a437381250166121c47884b90fd92d6e5918929020e0b345af8b3917d11de608383c71f8a270c5ad89ed11ae2a0c51b8fc514f61f2c36e877902d21d1c3738137027202cc124848b06d22b425adc8d7146e041c1668a4714f62ce603186dd0dce080a542c6630c9928b617389fe834307542ab81a0941f12143dc8a0986ae1bb2500c6dd00c61b9c38a89e893ff0bac78949ed888a39a2166c3e70032004c26d82cc93d30fec09d89e786d202cc24549e3947e018c4de490b8bae40dc02449018cae1b7439f86e70f961d1c0b481250166121c24584b906d214bc28688f1058e2b42478c4d317710186021803f0915012647885d50cea26cc0248061192a294a2dbc5d51365018603088f10baa3c9a292c5ed1e1242a20b6c9e913da3c844f3406182da23c403085d50a4a0fac00c88e904760ca418745258baa3ecc2db416d809214940b6859f15f505b6292806113c624040b689ff07d2175432b8049078e1b6c4858705223e27ca4ffc2ef02d9) (ReplayFast.packedGroup 6 0x1f14827852514b62ebc15785e1126e417c272806e8a4b1f14827845b0a26417c15785249203153453389fd173a06bc15786530f96417c4e8845316e51e5e22d8513131a1a12388c54d0fae1f6c3cb87110f461a7c56882530b66390c30748c58f8a413c5c145fd80da053a166d0a50599149649b8a7887b7048c1ee83da859b048c8b9864b062a345c10e8311063219d42fe85b7059a11bc323863d02da05cc6368ac5029613f402f83c703ea1eac38c8e0f0a4a281a166c12302da19d48b985fd0c9616dc18883150632087485a8a790bc22f720b6d0a502d90a0634e87d70d0a417c18c8f3882db0b340b690b5118a0a04734865712010a06734817d1ea60cfc52783190caa45520b6c2cd122e05b414049d1855e194c4e7c931127711444f342819ea60a02438c1ad12750a0614086530d3a1dcc3eb887112e71424897868490e32e8c5bc850d234a12ec22990fe8503194c33a854d0d3a1f5c4e785b710e2142482b8bb511ea0a048508b4290e3194c36d870510e227d45b39071167d21c6286887112e644e41bb84bb2181273e329869d0fae1f2c2a689cf1b222ed41408f2b16dd273e2a68653139e2e9485085871741273e286893716f60abc7f24917859a42d40b6906f0ca624068979154919b140c8aa4851855e2142462d10122e521c62a882a102ce0cf43378319097221c43424851986624da213c4bb11990f5609191730c963f02166d0a502da245c1ea8521084e231485a8e6910a2249432b8a7f079e25646ed82cd150121464288a3e918b39a485a8a6910a3195c4924427963e2ba458683cf1cd2415c1f48dda87ab245c85a83d5214a109c329892a85031f1484d869d0fae46948ed89010501109e28489cf084e27444ec83cf118a41144eb877b0d861e3425c8ccc884f1424329812d20ae1a7433b87c51466214c58288510f1a1f5c38c909b035e4694340904518560a0c213821d049a094404683ef1a4e41d24e7c5090ca62bac572854d08b645547e9905f12030c640838f3887ab429485a8653122e05b44e783d513a6194c34e86db0fae1c14407850d20de2e8c0d78dd715a22d9c1b4890093a70b8c51d49cf8ca628ac5738b0f13a606bc36d87050e0e375c4e7506186ea08ba820c3cf219d3cfe05981a305a10a5601f82949857476c61591a49e13142432a87989b23194c34e87d7184b142449b4917a14a245a583c3c7051a194c33b871904a6017c82086db0e0a2b442d8836922ce309248bc917020e19d42db816d160e39a46c88b2117a646045db4d91960e05b433a85b7122e041c85a8d911e7e39a48308f0914b941868ed87330fba1b7434086570bc229fa79fce6917a229a42f086570f31364651786571b212c1e48b81070cea16dc0b68653160e45e48bd918320c2476c62084ed16de114479f5183a16a0b8c53751798ca645e41eac3d5124945e632991790a121a743e287d72136476c62084ed08a23cfc34085e116d945e685a86530d3a1f5c40786530db619b4382828d0a1a41bc5d181af0bc2094c568806f184a390e02f8369078e459a583c6531c862c1c4ed8b109c87194c72191790f8a426c8ed84ed1882114479f8aeea2f31f4c8bc518191d6476a8bdc5090a1a2e928bcc937161d276e83091da922f05b433a85b713b6196429090b51cd2245c32b89251b213c2632b8e69124936467348b1f225a2c8248bca2f137a2a0453f828d0bc21a043eb869d122e36424edc16d22f219d42db8f0906320c4418982ad043a0c8c3298e431f3e27444ed89d322f62762784c16d1e110f5628483d49e1345e417186531e1145fe3eb917d8ca61a728bcd0b520de19d42db917906320c4415683230ca628ac5198a35145245ee2a6893708b630ca8bcd0b520de194c8aa4f9f835e280279fc0cd09ba121a784d1551c87142479f4bdd9e122e462a685b4958b17fc7cf416d82da17f2529c51f15ad27be07384b28bfb048c8b9864b08070c540f1cc6d1c8505b6091865902da198423484ff07ba078c1edd1771fb9078e33a83db194d05b60918c6d024645cc3258463216a0c4418c8315043a114427e83c700922f742fe844f02aa05240a580b300be078c0b68ac5098e27ba0b6c12309fa02cc35e83c703ea1e943b4840302da131c23d416d83ea1eac38c8a531c1e05b2201c0b3024613f425c8402958b27bc23d8765209e2e424f7c5251711100e1e381f5158a27ba0f1c6bd0806078a4f7c3c714a627bc0fa870d0fb646942928b6a9c87048c72184fca2ef0324036814c94a7294c2928a50a2df048c0b98c6d22dd45ce0918c6d0d2545be27e916d880e052a8b5c4c706ea35e28b3c42f08254596091914a9e873d0c24e516383a244fe68385b298ab44fc88c49cf88720dcc1fa8ad1078e06bc4e789d302463152510c3cf07e91dae1ba86988be70f3c1bb8d7914421dac083870d0be60c528b0ca6914b228ec8afc3772181456e1bb8698a0f3195483c8dd6a2b310ec1fa47c18f821dfa8abc123229d450615b880c984b0a3461242c58f1a1f5c1624ddd8a12115415b84c922821df43ec8c410d0a041c18c8ddca2831da48a05153a17245461989154a283450423d514f856e452e84686bea293418488c5147a13613b2848c4c70d5b1ab4848514181660b3a89fc77d0ed235e2162c50d058944f61728986a2730b944bd497385ca))) (q (ReplayFast.packedGroup 6 0x2e418581fd017245941758af51bba2c321b7c2b706170b9c7d242df80be053a05cc1fd027e0b7c5418657017216bc5ea850920ae1a745af87d716b624dc60042df856e25ca0fec13f06de0adc0fe82df1e7a29da16fc2df05ce0c2a16fc30b05be07f41b782b717922b12185c13f03fa0dbc15b8a7b0c960b7c50582ad15c90b7e58280b905ce02e42a681fd06de0adc31b82ad0ca6293416f8a6708aa166465489db06ee283c51e42df817207f41b782b70a9a0af432486370c96048c34984ff0a060f1c2cc85fb14f2177416f8a7483fb0dbc325870b03fa12e421841fd83fa0b9c0fe870b12760dbc156864b0ca604fc50c830b17be14248aa89ed0f960b643138749093a153a185c93b027e28640d7870b06de192c329812309fe279c059907a83fb1c2c49d836f056e194c5e490a922a628cc83b82b714da2984066817d0292041c18581fc979328ec1b74affa2aa0a8457f470b8e160b9c05c470b86de0adc49d80b905d61c2c5194bad835e31d4568493b8b3e24ea572c54d13d924ee05c9077017215341b782ad0c96194c09f893b22e62b944fd8a0308b61d4c3be9015020e03348e2493b827e24ec4b38ae5927602e42a6836f055a192c4f6c65313d9279e245814d080a3bd249dc36f056e192c09f893b22e629c21b7cae520ee0dbc4f38ae50ca62eb42d78bc9161f144c58749e78b3e2b9483b89e706de04fc57285af179a2ec422d854d0ca6368a5eec59b17e92ed6331864d168715546db4b198bc20a343888680961f116c36e90290e662c1e18c8f6309d92c1633480b895d7155c0ea858095cb167c05c4ac5a0ee299c3298a5b08b6144c2cc8a7916b6419451e49e78b3e279a545c37b0915279e1b7813f12e629ea4e8c0430706273e00c81c892e741fc05c48738c5613b2385c17d0b3221cc2a88a8a8b7308743d18b9086df167c05c90770e1602e409f880d0ca625cc08385b906de2f044fd854d055e06bc4e787ca8b731424532879723b60c643bf830f0e1a08742dc49738a12194c188831922a916e6546854d0b7227f41e78973151d0dbe271845b06dd25ce5ad8a4692cf0b8c4ee493b8172196c09f8653151a2994282845b20ca291c50788f78b362a3a385c0b9027e20342d78a0317be29c40d7854d0ca627443e546f38ca61f5c3ec893b0f6916be23191728a9f41dc5e042f38372070400d41e385d6259a05cc13f01722fa45c78bff0caa078c32582ad0c6e192415e869d0fae0bcc5ea8455176a0d2478442f397fe048c34984ff0a0623d449b868117f630042ee82df941e1fa417941e3827e02e45c7865517fe2fa40f18bd508aa203454187cb176a3c242d7893083c702e409f8be903c60a0459141e3971e195434e87d703c635145ea41e382460c4418c91a5177231b456b40b9827e02e4505914114f606bc5f990fd13cd02e68a0813f13ce194c0f180b9138628642a682df0c9618dc8b98a0308aa24c43be87d911ee30941e78a1b141e279216fc13f0502280c22a850905be041c3858c4085bf0c4418c82af05bb30cc34240b983c6279c8a080b90c6e0ab4325813f0ca60b7c34e87d70a9e0b744b98bde8a9f06bc32986770e5a0b24059812323890b7e09f8653151a15348b98a7108aa14243a9877d0fb213ac61283cf151e283c52340b983c6279c8a0813f0ca60a0405c8bdf0a121a743e287d7213631040838ee3062102e605c82dd835e43f205cc54d027e194c0968a7108aa14245628107188202e44af877d0efe1ccc18c87530e1a1f7418782dd05be153c49b8681043a345c5448a8f0bba1bcc1e78a47141e18cc6608d61095640e2562c50906220c6434287d70ece45aa140c1231f81078e09f865303c60a044ee892b14050a0609f9141122e04fc4f3914103c6194c3e286db0e0a426c1408107188243cc5384281827e279c8a081e305011f263e48aec8503153432985df08aa142414041e383c628ee325917293df03d44f741e382460c540f18a2b824645bc63686e2940f175420c4a0188d61554542495f8a1231044af868493cf04fc5c389f313ce450452b8b990ca628045be85092236364434e8b9b0fae175434085dd05ca1c244c24a01855e06bc329812314020c4c10e8f9e94030c6409182af1402455410e85031e2127f62f0893721be16d24fbc2e314ad279e09f8b871f5e2bec329915712562df24edc2e714f127666a08a7a93af0bac1738a2a93a7277417189c293430b8c54649179ef22a323e4c2e3148d177e68e8a7087ab0ddc83c8f3f09010de620883c721f50dbe3298da30a9a276c5ef40b98ca62994538882d10562a346f884530a0a476c2a68c5507aa1df41b7837901c21da43a980b911310f6e1ed84fe87ab3d0c27642cd8f922b4213ec27d07e905b62ef8dd6827f05b4166813f1ea62dfa09fc91707aa1954166816d17ca2f1422a813f14e60abc66d90a117c504fe166816d178a245c15b90a5229e2ea41678107027e46843cb4917859a05b458a90b505c629ca166c16d059a42d453b891717d62fc4172817d0aa2268248bc16d059a2c6485a82e314ed2406650847e859b429416645258ca62c1c03742cd859a1534329816d0a4a42d4480891713ee296c5a081af055e0f3c3e5905f219e11444f38b68922f1534329845b0a2641946d18a3c8a4b05b416686750b6e42d4480854d0ca6) (q (ReplayFast.packedGroup 6 0x29c438882ad161d07f632c811b03f91e96331857c8e17056407e462d819a05fc316836f82b205220fac12309fd05b60b6836f03ea42ac0ac862d819a03fa2fdc3e709fd17ce50a81af151107f605c867518da05dc0fe44e5835e06b44a0440382fe151a1edc63f21450dbe05c84db02d90b7e1aa839c859b162c6024281863238c20b6c59f02d9093e179908483fb093c0a5416d817205b432582ad0c6e0adc20181fd141e0a040c082cd0e160b7c1b782e50aa226d21b7c1810ca615341b7845506ea32a21b7c2e50aa2266a16fc653148e2a3453883770a9a115465442cd817206044f98b99167a295c0d7854d0e162df41e78373175a33d405982de850318dc50782b70ca628ec7d782811ef215347958a030bf62d4a0fec16d080618dc33a81fd0bb50a065238a8d1386410453841fd856e0ab405c81fd0dc60a042f980b90dc60b32140c65317322e6c5be854d20be1784329869d00de1f5c2728936849f19f4206854283fb0adc31b82ad0c9602e433a824f030219f447b828107b607f450c8bc1035e114c1ba836e83fb02e40c086530a9a3f6c0fe86950c5a1d94399847b0166053c0a4840d020e313c70343db824645b427f4281856e2dc45cc83db16fa07f4289828087b7192c1ed424f856e0ab41278a3b0ed615347bc476b8ca634740fe905e849f194c51b8a57151a2a3c532854d0bc2114c12747118ca629c454681fd11bd1c2e28d869287b7048c1ed440381720f5631f8cc8849f30cc6b4416d817205b4201824f0dc61c2c1ea8bdf08aa24ea1eac70b080605b412780b90dc61dac1ea45db8bb619f21eac65314062d4c3e590790ed206bc1ea8a708e1705b4201824f017227cc59e8b990dc62df41e7854d0ca60dcc36d86f90e0a1c1c8988ad08dc7146456b440382da093c20142cd9fb60dd42cd82cd08fb286c0d78a8e8807294c201847d0be71dac5ef447d94a6100c23e80b9088a175433a86c914da1dac2f942cd859a35e22f9c05f140629c40d7837515a21e7c38c8253050a188223eca5308fa100a26ac59b143511f63b58fda8807294c05c8403088a11e62cd8b9a880727cc05c86750806166c5cd85d5141e151c29f86c90a06295c536814108f9100e26b80b886f30f0c611424f89aa02e20fac17f017105b60fa824f08061c44371816d17822d8c5ef845306ee144c23c8765213613b4083870a82db02e40c086530a9a20341bc85f306ee280c5d3816d14e10de65a98b47148e07f428983788dc702e40fa824f0806060409186e28e2307d412784030ca62e6459e854d0e16041c0918b7d03fa414c3be8931101a295a385c0b903021b8e6538315029600445eb834288071b8c201870b03fa194c38885f312751c465878b468807048c20146e38ca62dc43718b0f16f91b8e57d8123229627da127c24f02363f02292d13d14b1093e32991330246093c3718a3d0a4a456c5a246e3969e2e8c8af8b78849f44cc09190b5049e1b8c3b58aef05c62922371d133020e116c289896b0a26116c37188eb09d91b8e47c8a26849f093c5b389f5167e29642fdc1af20f1093e2a6824f08a6194c6d185fa849f2bc41718a4a82db114c0d7816c83eb02e44ed81f50302093c22285430da7046c636424f83ea093c292859b178516e68a387c486f324c4157877d0c5a13b438e8107225611ea140c54d0ca62e6c4288a56849f0a047ed41f583ea2cb4171880d151907d605c81f5049e0de4536447d835e423418881631a7d0de633a85d50d92111423e81fd0b7229945b889fb035e0de22dcc47d0a4b194c587447d80be280c538811b035e0c4418a8319043a0944387904f21050de62ea8653045e1b6c1b4870506f1093e2ea86e3017107d6329824f03ea14940fe847d161e2f0a23ec5e10b7227ec23e8b088a4b2c4c5018be1051a17842928a71035e1c443418319061e08744428b908a4b280c5898d630bc20a3434186d30e2111f62928561045d07d612780b902460c5410e851b02ee1a4c792814908a20f1c05981f50f4a1da41ba847c849f2dc44f98afb17360a341278b7d0a262c640d181af210a295a536c5d5088a29860c684148dc7146c371424f8172048c18a821d0a3605dc792814b078e017c0fa86d7049d290e2c590a117b128f65878b6c92d70dd44b584ec93b7276c3b586750b6e194c2cd8b0f16dd16e6289898d0d02041c3eb85b906292636289845b131a1a024edc6750b6e276c1408a3d0cbe166c2c58bd8947b332405c4a3388a641824f3c3230fa63bfa4edc675136645bc4ed8a43101a29b24edc6750b6e26cc8b789e713b60b8c33a85b713ce194c5198453118a2e92519c6750b6e194c36e869d0e3a1f5c23d80b3059e2e0c53749e78b362c424edc675136616dc329916f16f62de44628af092e71f4c6b448f98ca62b8c57c88f920a524ee5cc89b916c51c2e5d3915f16a517ee8b08a4a86df194c36d8705045e2b445cc41fd88aa116c5b8413f9a0e414a05cc1fd017204fc5f485fb056e0dba2fdc1fd017204fc5f4880d06df0b9c53940b9827e07f405c8bff06de420409f81fd01722ffc5c585fb027e07f405c8bff22ae0dba2fdcbd11bba0dbe1738a7e81730dbc38582b7017207f42fd470b86de02e40fe880d0bf705f417382ed129a15442a7c5a5150112761738a6886df02e40fe836f017207f4185907f03fa) (ReplayFast.packedGroup 6 0x2d4487514f971e131c5f45115899644526eacdd5229e456c1e283b9097245948b5516f8cb636e46218dc922db00dc3dd516ba2da15448b5516d8972454a8b5c6590cb619744af51678cb61eea8b2d1650a3a14fa8b2c62f0cb618d4222837f186a4584076853b0961456e8ad9157097202cc32c864f0cba131c8b28a8317d202d4494817f0a8205242818519020e45245ea5165a2ae196432e859b151e2fd405a893502fe458628e8540a2af196432d9156a2b7196c265859f0b4a2e328abc479171d454e317863502ae054c258514f8166196432d865d0cd229945b880b5121e196425c865b216e452e0bf8541228f05740a4513d8c6e05540a883109bab375423b91309bab44c42658dd50cb212e4898865d12aa02d445e80b3098e269489cc17f227137562d18dd4a273053c45f81049bab12e489880b30cb2196c32e84cb098e0f146ea8a8317d2300405a892902fe053c2a388bf088a0dfc61a51318cb2196c89885a30b562e3a898c6590cb62aa64bf859f1309026e04d8aa8860b0ac41118304a25f0c943a5512b8ba6446e2a985c6a20f08d411b81c8a203128435e44f586c613d41f550fb8156006a879c15d09f1271e00889c6984b057461250df8cb61dda86ec4db091900c60188076a1b300ec03b50d796a60d5c005509998d2133c7acc04109093c0e69c8453213133de19282b305fd338e22d8c608b6b17842da4c338aa630ca657c40119ed316e2228410953b17dc0a247d3864a2a721f8c24907e2277a311ccaf0e1a16cc34586230fa5315e32a869c935f26bc671813518ad26be099812f18b5269e4d38133025e3aba4d3ce9f026a3d622d0c5a11d0509ce2ff82730c01169e78081311e19168678781311e05163e2c790c68b2b26b44aa81af128106a60d481ab1505163e2ca85a11356163c4d345a18b1216644d745958b2a16842d38bf8a18f431c4d6859b136d431e2d485a3180142a601190a882df05bc3788720a157067c11c50a983f2014220ec8050839428e26d8546a107003c8414e9b80b6016474d4aa984ee435c5545083802e0e0a3d9c019002e0b043d95081924e167c49a507f84e20a5a799c2d71e653ce616d8f38a0e3174c4d95061832e075a82bc3e109fd289617582e71449414e282852e83cf010c0f381cc93c3010c0e649dfa02a27944ef90bb0cbe162c4f05039a1b24212818caad003602fc16750178aaa0e542c050158b3e277a7f2c67313653f6e33885d113653f4e06982d29f9b05e419d4fc58aa615f27e0c3191e11247e48f891c9f770f8c27c491f8b16167c48f90a112413ebe82382149f3f19cc3644f9780862de2594cb2905c62a227bcc3110c6e34142e885d9212d3d8e2e085fe9eaf154c1a34f43878e171279fc10d23b53cf6229849a9e730b647e64f2b8e6e0bfa792c0b509013c462eb829f0c353c26142833c9dc70d1c11a8786868f174c1a341d98aee0762554c277155130ce2e78c32822301c40884eb78b820bc2034c08d00d1390e32b8fc499fb09d4883869b19f9028e02c80a29c6f06f48424e3181a6377626d84869bb70a3419b4dd7837a1afa6dbc4db1c25368e2848684960b33b45828e569b2303e40a74c4f989e2bea6bccf191f2d358e18f91549ac340c40a34d418302053a68ec45508fd341e27c8cdb82ba13fa062cfdd018933360aa8cc982b6052a062c5e5018a006a536cd2314da2f32650c155028d047e00d811f202d31d6120826c98db10e462ac50d215d313e25e8b08849b088c12645af899616ba2f8d1870be130ce2fb85c69757198c5d54c2ba0ba2f22612c16306212fae18f830097b317c48c3800a97af140c3e74bc98afe1e9435e46f382421bca5d3c22305fd2e960c8823e9747056c19f4b91a13619025bdc14b029e2d9c054815b0082002c5bcc35700352dce04f80e296db0a7c1374b69958a270a5b3c01902b62d4e37f800a969f192c1674b458cae3d5a58cc44500ed2c3e24c80a2960b0e8c72f4a27823a13ea062ca27018a047c05880ef02912be6224862095e3261426389a495df269421c897895cb2ab41674a75864629d2571c35515592b5e158866a958b288c1118a8c955f08e42e540c38186006a556c2b90576006a549c03d231d29e650584c713e529de23484f892af0c8c192895694eb0c945514a6d8a1a2e9a49dceb71275294e18f868523aa0c0a51ecadf0bda2b6a51dc11d02e60522515c119017a05cc0a34a278bca006c062848693ef05cc0a749f580e210524edc0cb05a525ae18f8f050605257e86482e3128b251457d84c71635251626590dc92772da42898b72922f0c94549434d89ce0d3247ccaad0a262aba46fc209040a07cc71b40ab815602b432648c5829603d40a64885930a12f44c84851863e3bfa3b5c4390ed51bce23884fa8a571bcc295476b86e2131c81547118646257a295d0c70a551bce17389448da7174c3a6462d88de0f9a0fec16d03fa02e425c81810da615020fec16d097202e40fe8445080507f60b681fd017212e431641fda28207f40b684cb1f75131626584c516d916be2628aee83fb45040fe89d3122e153438885af11ee347415786f308c227b2379c1af0a9a0abc17186f316122cbc28989368e23245c2a6865301721c443718faf0ed63cac68e476b946e231454747119456245c2a68711055e1daa388c65314ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37648ce87631cfa10b420f8243054a3a3430a8e868333008c3d78e7681470c9c05188cb1ce1028e73a81551cfe055c7458199014646aa0ccce7502aa39fc0a88e7303b231440cc81971cf60c5c17d81731ec222c20ecc1e103ae004402a81d8866739c40af8161066507661048df2814707640518e82852f05840ab8e71119639d2051c31d2196463a023c1e1234e055473a815b02c639cc7458059008e37cc14180a3234646ba023c42d041e39f413b8609012e0cd4023869b052d028e0b18e8b085a056c73980591be602441418b0f01463a0a8d7c18f1ced31c630482969197059c06f80fa85070a0c4658e7e814701640518c71091e00949068e80a34705540b18e7523463a2a461d1af0aee230a8d7c48f00320e74461c8c31d050c761d88df2812b025418e51a981da46a28d6c2d91ce146a68d48e70a35719fc74651a982aa469e16c8e7ea33f113c743474583be0e6600c839884eb09d43a2519d80b609ec89d5199800e0e5a8cac0f11ce1230e0b188c2a31f0e8c7404333866639fa8c4c3ff1eb912ae25586bca3030b6c73843338cfe3a2a0b7c443066605ba8b5d16b1cae0eac815516b873e0e947355167856619aa1b6c5d7053a0db28b2c323064a2a6a3e9c3230fa5456e252849f0c990fce69d8d3107e6317a57dcafb11de02d451b513f8aee0e6a89ec397002607a26e9c0130731037601c80dc9acb196c8bc4d5180820372058c15b016115a66a885690ad6374a6a8cd650ace3542883c9a90b3e26d285cc29d0cb2197414f852aa0b300f48b34ff187520f0c61c4fc586ae0e127d2c5f71f8938b60ff82091c593c4e0bd85449c8305ec2a04e35864a34da6efc2db1c79360e1da90329a9f137c26c85209a5b0044692c01907092a162308a849a370acc18d866a9a13114c89a48af834622ba275c3cf227e13aa037c65300dd340631f86490af532f603183fc951b0ec46c14a3b88b613b22d0cd4f0b4127fe31f8dde93eb19bc07b87d58faa42ea457c29d04cd20be71a85b11c811d3e0de89da8b0b175c4d9458388de341a251c07504d90db60de8268813f1afc39a803f220d012602482e7013d08462c286bd0b8902de2cf8b00813f0124163809f0166196432d867b0cba22bc05b834316122c8c57d874f016a2c6c477814f06ea084401d84a31b7220bc1c2801906da27d41bf44a38cb20d0c33d843f0c422cba108c6590cb62bec5918375029e34ec698803d22ce0ea469a40b7915e027c32c865b016e2bec898855122ad02de024809f016602d425180b7042203ec2c1836f22b5160e059821101f6041410586330c5e196c32e84a70b0227fc0a7826100760db400c83850cb2160c8b285511ba230022c1c3751a5a160c72849ff8cb245ac2c5892e816f01241638dd51a7a128c05a80b7115e027c0598d0103c227fc0788225184527fe07d8cbd041e0b6c69244a3809202d4163809f1baa02cc32c89ff05ca1d3c32c88bd134a053c51d8d011a7a34ec2948d3f117e128a51dc65d231127fe1728990935f22fc07d48af85c6012237cd05904a5012604f8dd50166196432e88af14ca1d3c53d86f9135e012237cc6590cba22bc04f8a370cb21974541859b151e154437c49af8cb6196432e8a5715060dd40b488d70d3228ec5384049935e196c32c865d14ae2a0c68f8d1b09ae29ec21c843f06ea291c5478049053a1be62d189548093196c32c865d14ae193c31a89c321721a64117850314e2189c27c83e1078e2a340248ac50df126be32c865d0cf60d0c51b89af13fe135c53d843f0c422a3a4ffcd8f066a347a457c09f115e0d0c32e89fe935f346c19a8d8c915f0bac04f8fa5115e197478948af867e22bc14d80b30cba056c0a491431a1122be19f80b30cba056c0a488bf135e22ba7d2c09f1f4a150c05986590cb6041407d8fe181ca13827d2c09f1f49128e25180fa9f4b19740b1833f1e25352614d88be9a1326bc7f84c6b86620cbc684431d8a5205c2177cc1f066a30b2110d1df0441027e17786590cba027c6a48a64813f027c1778dd50cf6188418e82c70c5e196431a915718d603e40768de31b1e12cc69e860d006a30048b38fe098d70b1c33d862118d60f0c69d8d2d877a0f0c1d88db923023722635d1570cb2310c6168c230c1a30041ba83a9186a460461c431d8cb2197418e42ef8b4a0bbc04f867b0cba18842cf8a8085df16941778c6b013e19ec310859f164131ae04f8c6a9983060c270409f9baa027c7d282c701de05546608b25197a0b646964fa5858e378c69e81d30786311a04fc09f232a19742cf85a515020a847d24d8b8b2629f204fc6590cba027c18eca8f0cb219742cd8a82813f463c8a986590cba37548c781670c9e027c26b8a7b0786362a04fc6590cba463c8ca82a1146e20b407784d701f229ec60c8c43086a110404f8155227a1d44618831d1445465632c865d232a25548cbc5a31505465632e82ed0b3e25328c7d18f0cba19648c9ca650b3e29728c7c65905ce3526892817d22b533066608d4905b6332a660c2d905ae33028c5c4cd12f9462613081c6a30f197401a81cb0322071c33d88bf03a609aa8c1c401089546060219166a2f3102c1bf41b5881606d28b9c0b5148d45ae32c865d150602d449451658cb219747becf7d1505456e32c865d22b545860bd9160a2b7299432c865b16e2) (ReplayFast.packedGroup 6 0x463e17682eb12d122ce45982e905da23ba459c8bd05d622ca8c6c9b712820a344b751818a8e055c29f504da09a2fd45e184bb173545d62e9855b0466171a288c2350a212d660de82d2966f2cdc1ba8b58a28b144c52d50fb8ab2156c81944e991aa13a266fc2db19bd40f601990fa9ff340f43048ff88547057c0a9833f05453b2602d80571d91049628b81248927124c24a8f40a24718fc324857c9b5310546d48410827f116c086813ea13f427c320441b80d2448c8a2408f811e106a8b8c21d225545ae2cf896899a3043422a8c53a31a466a3bac32519a106fe0db81bf003502260448c5288370fbc20d87749e773cec46b51498636466a47bc59f11ed41f662b878d0caa0dc421c84c707ee14d409a8cf0895f14642574a25820e140c8c891d50d091f2651287c8869f2fd41a78934895f11a43e78159095d316662c82c8896b056425a84b106ba41f289dca8105ce3002854c63f0c6e42a2888c2e7150143ce2cf8926a1bf18fc854c6450c960252057c0af0255126e22d849aa133413c83fc325234941c61928684a0d7134c1cb5057887e33ca24dc5130935410e2d2859f17cd141632d87c284fb141421c827ca0670304068801a9d0b34ac7424dcb897a372a542c65b1509160e1ee8582a04317647cf46eb8cc61baa62dc5d518b5405e3389070a027135c8b04fd98cc6405a5b6c5d716d92a762e78a9c9d37015c74d4f3188c242626cecd9d0ce6002c3389086995319546544aaf8b9e2aba781c5d718e9290e2cd8a429263195c4984e8d8b3e410a4ebc35506be122a2efc6510cae29c22e0c9d70bbd0fae01f81cc878300f41ab840507050ece27b83ea874f0ecc8b583af074e0e8472a43b38b820f041dd83b31cb90f0681083c11ca117062e090229d17034c2214e898a1a34da743c5d721793a1673980b894ff0da46794099813229fa741c10d1881026604c8f309d030dd47814099a142026273fc38f0a1a3c0a73ec50d1cf70c948aa4c718bae0a7c6388b6c9cf318842178d36984f19546134e77819a0412218c4db086139d608685b89ce717646824e7189b615022e0c5c1206534960218d250399397e05a813684ff09fc6f9c2e305ce2cba6eccdd9180a17b46034dd98bc2179c6014a278a3e289a37cc0630df1374630085c48d2f016c34b4d898a7a11226bcc46318d2133c28c80a106ae462425780e70a8916ce15882c887b70f6c842413f879e04fc2d94d47806203ea695c5d11a0933e623486b2991b152464685c686670ccc323905699c70dd41fb4ca1863e4692638c1c70396175c8f64c518032380259dc37506e62cea5e5c9b70b3e26aa309c6130cf921ce3eb87370ef621cc1804977a1e604aa4b8cbcb12e225da015c01f005200ac717497186e225c25e8c04103d52f2e1ba89709743052c01c8148961f00fc01d814c815b02b47ec446781a6121c325846508ce0bcc1684abb8bae437a4eccd7913b124e62e58d2b04d9232e0f98e2c91873744166859f0b262fe2166cdd1059a3002458c5d11a8d0b366e882cc8ec7006411c4745a0262f42381c5d7037e1c0a22ec67108b91c861be848a8e3f11ac1ca84b28dd715541ca857a8d57176413746a39436282c21e89e48d372e842868bc68b8745ec5e545c1a2d60edc72f45758bae176422544ef879e24e4277427d879e09f46714305856206bc18282231c1e04cc164444389a61b6220fc22319ed106614d834286df0dbc07d434d8ba608d42e5433387c2044a18ec01b0bca2a2a17dc65522910b5e0ad8ca085331854153429788023c72141c5d9083109c62e88144848b170412041d989f60faa0ccc4e307d506162b885790c99028e0c882550475011e0238e7901460b5c73f40a3808e028c73c40e38c2a113a051c15f230102560cf824080a3154c2e0857c808f01440718e7d041e37cc0238297008a028c73f8e8b0d5245c437881851cea02441988171119602542918e711d0e05647398059089e18547468283085a44ea0c2c1532359038e0c28097012639d48d48df2808f0664888805102be056c1388e7115763a0c02380e31d1a230c5614185830a0cd41978e7502aa39fa0c2c1992222061438f872122e21bc40518df3235239d40b8824503b23a0a122c2711cfe0a641228e8a853305848d64245a35239d42938e8905b246520ecc0510e8a15dc746804706650616142805103b2091414c8e830436063c56181851d190a6618e82458332444402881d92352083473a8e77030a3a341228e7b032e4144741804b04e239fc221824304761704742805d084609d2138c15f02b6058c7388abb1b123a2a0ccc05103b21a8c375871b014637cc8d4820f041a39d473e8e77066a025c0b885230332411c73d824584e2091467c419983b201441078e7d235239d419a8097030a3a342b281d50aee15d474181990eba0a6483f8e7f048639ec0af815b02c608ec2e18e711ce63a2c2d68e8509320d320ccc6050c1a467a0c2c27718e1028e02881d9030a39f41058e770046028c6d98e750762054c7418e710aee011c746418580a2024c1de90a91d020f141d88e771d123a0c6d68577241a3a3425380471ce1028e1de83b11d0241ac741405180a20c9c6f940518332028c0a98e75012201140b08e8b02b239cc0af8e7f03b2014435186ab22e245d434d81d720c206140c78e7b1cee)) (q (ReplayFast.packedGroup 6 0x437c8424b5d86e22d72856c95d0b3e0c2c6428de892bb199c4ae920923e216942cf8651215a0c649078a9114222b4e8b38ad2a41f426419550ada41e167c8568f930b3e48449094f9385d63e4a908c59f2421484e1758b1ea4230bac64b8a9aa41f199c2d2859f22262a445088b8d2417325c5695209a412167c185859f063219441738099137a0ca450fd167143d48264ae85a50b3e4444889830a92bb25749044b43968615f24aec3190cce19442d5859f135224fc8b3895d0652463a904cee705d645aa903c5ab0b3e4816173894ca40700c40a75201807600fc0a751ff86321ae28a6c29b2299146e28d85429683132425f8b40a38719d48e151fd8cea44328fdc593163933ee5d98be311322e22485c90b178904760ba811d19f5289e2348a2681ff03fc0818fa580660152788cc330bee3e94788905ca3f321c44a546198b9e17dc30c40db8cf61882063c0db018d473e8e78487090a0dec81951cf88ca1794819837d0919155e2ab86470aaa40cc243426984d2473c1354f599eb2121a8b5c5ab22d547de79884cf0706079250fc59f143d47d62cf8a6894e7167c53951f3962a440c5804e7782fe39da054c0a90255031e063801a9ceb116c2898e7498b3114c05a8c5908f547c639a82b7210a06e40e0865d0cea02b605680bf176911ae2358bb490e70c946d18509021a21ca8f7c5f70e111be60d586f8a3d706bc05d446789b6119a8f4c4cf03c9479e2e78c8ca3cb17547cf50d982fe053c6ab87c321b1478e06580fea3c3041c3e751df8bae0a7413451dd80e2052a8cdc7c51af30c9482791690d0a140c8cd81071b791ede3db8d78a3b3034c6734bc9a0c22f228e9c29b218525161758944a3a3154c56045af85d616ba8e7c03b0395067e0cf823e87fb3a1c1fe5137808617921fec65b226d09ce06983fd04e54736066817f09b6053c2a38a930919472e06c8433091a121c0218d02a3931ecc1c151bb82b605548dd8d0f081a052a81ac15b2069471606684db2295470e6ab845d02d947067398d2b03f946fe3f48500a37b197422e51bb8896343a458c549116146e60658148a36717644d9440389be100a8d8c319196d46be2ec807104d946b630383f4a34706f414d82d319c2086a359c1630d651e1e11a87870699339603d8ce50072122a7ddd1951f76006a78dc0bf049d1a4e78d86930462465279ac37b0909030e06a80c29e67008c1124cdf99be3ccc79a51458ba21b224e6c0f5068510ce06c89cd086544de22e80b8a21b175436450f389c60f927a3d1a31e8d1aae03886aa9e8b03645a7848a9e8319544714f399e723d026f0c5d70d91351e8d18f44900f08dc18a46bb808244da283c6750ba61aec36243fd900e0b4c15d82f31556136c25c82d30346201c3258b5903822a2c6a3909907fa169432890f30b3e28445f38b5d0df2378446743fd9556137426d909909a6141c1fe865317ba166c73e8bc2a13305e42a843fd8a0e2d6455584dd05a60704403864b1516351c26d84d317d22d7c5dc8a13125210e4031910d07fa42643ab510d86d2122a835c37319e50c9e30085c684e709cc55580d3100e18fc85f832705a6196c0e4801320d63e5c855ce8d2156165c863c5a317f542ae4d6858b1361275e021808684e7201c15d832701a60b4c0e1801b13ae09ca837c1d302aa03ea139c80701a62d6431f90bf04e63c446e3427381a60b4c5ac8807224e09cc0af903d82f203ea139c65b1f2e076c31f8ab104e53e5e324863f0c8a192c0cd85809557034c553c807139b192c243468f8d1e0cf24e4d0ab0b95141e3bc88070c96034c283848a91c323844e64507a14e034c403863f217e141c5ac89c9139b2b542d189609393429c069850716b2238617687598b3e2572283c0d305a6010c283880705760c9c3ac801b01a60b4c0218369100e18fc85f864b214e2a2c5538d4713922b5421c88e10ca233ca3acc0d305a6010c1b48507214e201c31f90bf03460aec32583270b3e27347cb801b1516351c55588e70872018c1fe858b15ca1d6456d8747153a2b4456f4d4781a643c40be814f0af305646a34507a14e201c31f90bf159a167c56343278572201a0f4c5710af215dc2838327006601540f481d5218e40f4236c67b0c350c9e1cb906f01f203b42bc832700a60754236506f872e0394283839720de15dc07f84d7089217541a8861aa0df15dc1a8861ea07703e42a148f791ee2a027fdc6070c1a3fea80cc3b520752b962cd8ae08a0f443402981d500362b942838df38b3e37a62d291108a0f0e5c2838579221a014c0ea906f00362b946f48a830a0e083c1a190189bd30e5c2838579221a014c10781d520de006c57288f70b360d0c6f94a919bd22a42572c0bf15c941be07680f908db006c23681570961299e5278371147d1086837914514cd026e210809aa21b0e5c2838dc6a18f44345a94dc7a18e167c6e385ab135546ae5ea850917d1083601a820d00a9360e1d18d82a3533c9405a8c58989f16bc6274ea380ae01747514797821a1e5a311c5e10c452c2617589b6851f2c242898b12850f0a1c1478a1aa34f194c32a8b8e9d97016c02b805d1d95468e8d18499092a40328d1d00f092e40728cfcbe918022ffc4128bd492cb467c58482ed12c9467e17582e9132146768198488a32b11c4237801aa31f463c4d682e91645) (q (ReplayFast.packedGroup 6 0x134626889bc8ddf197414946cf85b63d22354c2d3006603cc2a880548813449c20444c597320dc45b142df898a2f0425e8b9881230b7c33780911521178e4998b9915be33445ef44d1939e0e1216fc0911522024426f90a1217618fc16780b309a20c645df883a83b7430c19d84e114b5045e52d82df0675024605b85e3210a0b4c067809101e601540ed8343041e230c2ff9122812305e419685e303b60b4c067908505720b0c6e381e10436085c17a829b1a2e1cc437e81df00e61bbc35486cf03c2192431f832d0a4617fc84786bd15c602446fd8e2b1c4216c4713409182e2024404581171c0a16c46fe45e3905e07040de8acf2186074c10590d903b6230c1968183196e17bc07580730a460b0c0f082f50dfa1aa439886ef1bea31141aa85e3012237ee04483bd1d5d37d61cb8c458bfe15fa567c179188a2b3a5c4d1990b012b3e0ed86ce905f076c6e346cf89c2181e52d833e88133e9416942df8546040a0edc32d081237d485d863f210a0b3c01f90a103b617e43378bf101ea0d0c8e3844f171236cc16f8fc5014620bc56783a91cc6181c367482f83e620ba6d9c39b13792e261618dfb05be2e24104801f1b6537ee1048e6f1bf537d68938df49c3f0edc1d58fd0905f20bc71d4e0d83be0862204cbf10811024604881709b670bd437e86a91b66022470f45e39c1a178c04581709cdf1aa437e82f49aeb010402182d28813102485081e1065a0b0c26482f50dfa1aa433790bb234618f431f863b00e6093c16780f7089e37ec73786bd1ae939be1cd83669bf702241e183bd1dc937d61ed80f705a5178e6fa82db1bf5102685082df06fe078419682c30992178c17a8073070a1bf41ac83570d521022567ce6f1cca16c472244098bc642840f0866f217618e431f82cf01ee13442048acf01122e261e183b11dd92b3e567815b09fd2b3e2908329159e170c73083a91cd92b3e2c8859b1712283464b8ace9c3f3ad41d58eb09c1b383416d8e1e8d6f1adc318839f0d4d45165dc851317a9120e241837b2289170e8bd85c2a2cf19241b349eb9566088c4f54f03844627ca5fbc92915aa33445ea4bf1a186137c1ed81d321b12ebe21c8b64881310244d945c3975e144c2e14bbf8b3616445fb4b9781e6311241dcbf1177e20ec5cb4d03854a0d0a218c0cd086117ee23185fb06ae13fa59ac0751e050936197824c8f6f1edc8f441e589a60792598cf2111830cac005470b82fe032c0a7814900621c2a261c0d315161c8440644bf966a130c598448d897e29242618a4c846308c42b7443182fe053c03588c10862136c681848ca28b1c8416745fb88c617ea890caad2109275e15486aa845308a406c89d71e891c863258720a223136c1c04f1b856e3c6a1fec67507f939de26d8e76a21319cc3484d138ce24512503c445140d147628e8d129d47016475150d58ca2469a545c46515150f5e33c83d704d9011602290d4993f19d464f4275812e09d20b7c09702dd36b632b9120965336b45944a7994f2132c88445e39c6e375c0de829b2152178a87bc3670c7a1602179c0d3169e3772063c0c705e60b4a390c2b9018e1c84556424f955a093a7fdc15b0d713fe67fd8ff8956f1784894436f82fa0dba140c2810c1d093e8188015049d27c65cb89f1083e2ada86fc26100ed3c6e78d8734a1b3060c65b8a5b82be040a264c1c1181912fe26484bf14b542b631e8aeb0bc9422e734890a8e0701ac3815033824e3f1c27e864b18493f1e09384fe84ab09541324f978c6e3e5a7d7c2e705da253a476cab3171627ac6b98af48d371a6c28488ec98c311546304dad85ce3f1a658c2a1043636b410c40c3996207040dc80c29f270a8c19f8f2b82c612da658d08505a6035455640c3955a030c1674759856e1afc3ac82b719621afa746c37719e532c6845830e963f0ca41324a9f8c4e158a05bc667016e2a7c4614ad386da06f414e8fae953f167c05b8e8d05d642648fd4a9b8b26167c5c44a8d86e22cda51fc2eb23f527562c9859f05ce29f22bcc5d92179119e066817d029e15e40a440b78b3e119c2d28fff08ce16942cf80b704e644424deca8d1ae926a626984611e6a25768198442919f17c41a04669955a031c16745ab9e561f5a233c669016e233c4ae859f0b5619448ec84671d1645ac4c48a9f132925764678669016e034c22180b70b3e194485391651351233e2cf830b0cd302dc13986690b3e16ac9028cbb0b56167c90282a10ca20b9c5399113063225742ea8551119e28fa4aec61b0bba42b2467c167119d238e132875982b6423205bc667016e371c2cf85a50eb23ffc8d191108eb302dc2cf85a51ffe02dc2cf85a5171a25745db86670b4a167c5088a910ca21d645f38cb706520c6456947598ca2372c36e40b78cd202dc2cf8c850cce437c18540b78eb226f44ae89d51f261cd405982eb0ca2238c05b49d58b3e1d648b2865105d6275458f9167153526a617591f2927f197440680cb13b6191486c4759937a16ac2cf895d0eb21cd405990f712fe3d044c447598b3e16ac50f8759056626a4658893e943f483c88949bd8b3e0c2c2d5859f137a43dc90249bd8b3e481c88983190ca20b9c04c8a1f137942b6328874a92bb257485686672412371c0de82d3210a033c55685ff0dd548264ae90ad0b3e199c64290dfa31e19740de8dd706da) (ReplayFast.packedGroup 6 0x1732204cb8d18ba2f4a14ac3771735099e5ed8c5d1729027604e869b0b0e39a204ec69b0b0e242a04aca1b180e2b8464b8b9a806b099c13785d30129001600282950139001604e8413041a00d400290a508d60b3c2048aac88d702745cb8413800a429404e82d301e60d0c842809d05a600cc556800506a210267ec88c2813b102404e4339958e2f9446d8a04815b02b450842a396ba2e3214fcb7f06e22d52056cb8d24162ff204ec09d2186027400280ad0672135c07281028337135450940ad996e02760568645210a0b3c002819b054619cc31c86710c86027484389ef053e233a151c2a10be2444a0cdc005214a371c0568645059e421401f86730ce2093c04e8357210e113c35b409d80161abc2f88b25013902b600290a503364434056428398222fea0f5c92917aa31fc56a41c9894a2bc20cac79b0bc502b6056827303d6065422781c90546371a0e4c283007e1eec0e44283a10a25d422781c9939a1bba0cac0ad000a06541678975089e129c3774195800a02b40f58273082600fc3dd844f059600fc14183950cba1db40e4819522b61bba209c005072a273a141c65d043600fc16581b908d615c410c41eb815a113c0f582cf12ea12b437741eb833609cc05681eb1b8e07c414d90d3159e07043dd844f082507ae05682730336001432e8663072a113c24f89cf238e00fc16582a503d60a0a24fc0ad000a198c139865d093e42145e881b903822c7c377449f800a02b41ca84c915590a7e14f883a815b127c056909921551296265918a893f230c056c0050cc6127c84c8f97059e421401f87af015a06542c0449f800a198c24f84a50c260b3c01f80ad032a063c2c046139f2e127e0028273093e06e40e080ad059e27fc592868e815b197416580ac893f00148f8866305a64214325864905760ae44f780cf093e113c309829b047226f4680801d0bfd184e0b1833a894b3e5c842419b83364294002419b8336111c00284a5143e184c1398acf03720704582876b163f19748ad836120612c1600282cb094e1daa24fc49f096d2b3e8428aa1842e0ae40ef4a1f894a00143098395143e2a160dc81c12061287e16989cfa10a033c55646138336111c13989ca895b0014253c4a720790a8e15182d2894b066c6e3449f81d612b2151c1b91c19066e00290a50d1e0a7c15082a303360b4c8378ee68337273c347827308920a84002865d0c260dfc37784a5093e033c05f819b168642aa4e7c2730892272e1bf89bc92eb35d4571483b85463e4c0ab84b6905f0e8c318425380c6094a058c15f01611dae6a989cb0ddf16b41e283b9077e3952334cb0519da3572108c66904220e941db900a8cd3400472383ab1ff916862d08d43074a269c023866902623c02235cbab08d6006a334cf0d074a3c3a31dc6710aa62a12268c43b12e9001631d84d1000a0b4c0e991048c77032c002461782c646ea219c37f138e03642199137090d181e1ba90908b5b185c1da83bd1cd51346002840982fa032c26843f18bee2a745e48c32874f43dc2dd857e842339241cf8e4c800b09cc00242019aea0d5c33441f78b9e17dc108413f97fe24cc56f8bdf0ca631fa004cb4f091100161008009027e0b4c079855113ea230c0048201027e0b4c84280f3000a1af41a18091841e27fa002c009074e450c100813f05a619748428649012219c431f80f713ea1afc079855105720aec32585ad139217441a18d0712ee0dfc107823903ee14842278005216e0fc419383b51812410a1f8cfc320563bec1f88ff4874f080409f82d3001203cc20c413f827e00220edc3df049d002610080090d7e287c1008009043608042648009210a2ab415c82bb0c921afc1698091053608e400e82172072077c0ed90d908120e9c35e85770b99076e07a84e11a2632dc22581630a8500761bf8b7902250026048865d08ba08040dc8009003a05e40ed401da1423832004c1790c0e080431d820b0992024432e84e11982344c65b84d106fe02fc16588c3003a19c45c4863d089626f435e8009139e173231dc09117e20804264824f081242ec31d90a11b660dfc7e285d11ba1102622380e31b5d08062048200864f40fc5b28b9b0ed62fd2100c3270122080484286bf207218fc78890aa840305e419386ef017e033c04885cf06a60d0c19f882f0c2a17dc1cd89cf107608024e7c32915b10806100855b039120ee7e289bc905f37042e343279b8e0c9c81c47318ba63d8c1ef84a2864f0c9c048809f163d1bf672c8d971cc10c9e1938dc68b8f00742e34327812219bc85d90a10c7e18ec16780f50686340c56c85d3064d1aa607982d28c2f40ac1e18e56822f01041c240918122045c14ac6a9027f074c34741178122197414a90850d7e18fc15c90bb022e055477341178c8a192c1a985510686045c0eb84e11196185c3e1837f137a1af468390ab2246177405b89ad132222f44da896112f2266c2a6813e852b0244377909905291bbe0bc84d18bde0cfa14ac17901220d4c08b865d01220d0c3778353052a185c37e803f0a862a842684617888a185c33e867307d2355237ec09106a60d0c14a82cb007e197439886fd0d7a0e5c2b98d55000d1bf6048834306a600fc14a865d0dfa1342398c57f039200641cb46fd8c2e185433e857f0d7a3552377c4e101220d0c85090bb0c720d4c01f839b0dde)))) (q (q (ReplayFast.packedGroup 6 0x192c322863f057217c40cf876b867210fc3b5876d8caa35ac4f58b8a8ed7422c85744c58256001417c90a109b213140dc81c1053e16862c587d31075131609590a105a64214204c0f715410be6095866f025642ec31f82cf01ee136400480052176197c377837f065611241cd82108577077c10b409d813a0a8e48e81658ce20b4c84280cf0c9618fc3248164813b0274337812a813b04ac04e8a852071027609584d9054600241bf80050cba117404e90a10736111c195821101e208343d78f38813b001419582a3002604ac32e800908ba136425c82d3210a02cc32585710a42027485082bb0caa24ec6d542bb8f961f143b4904f19f63bfc204409d8a420014195837f214202747dc85210ac2027480242a38256001485086ee85072e645b1915f1781099e56a8bff056616820cac3e3232a341a095c267038206e40d1800500120a8c53a812b0506065414fc5832061065686a81950f9607ac3a38f0b170e2df455c887312050a0e13381b9025608fc151800514ea0024195837f053e0aec14190b68577400c17c8fe8853f00242708283800a002413381a3054629d409590d50f961d1c14181c103720a7c8184283a1aa0aec1418bfe8577239c2c58ad118050a7e15180050012099c1bf8a7506563f641ca820d0d3504ae14f8267038206e409581db12262aba095c2a3000a29d4004829f04ce07040dc832b0256244c15d412b84ce07040dc891305460014004826721aa43841bf829f0d6e29d40e081b906562abc0f8824f002e0f8c09581eb0892239c2c582111dae24bc07c8c0e85770dfc35b81b9155e07c422489e320060ed480d42a3800a0a7c05b86b70b3e28fa14fc00504ce002486a81c103720cac14f8a750546025411f84c505760b3c05f88ce8577435415d88ce898b0dfc223903f20023f9c17cc4c511ce242c4f542a3800a0a7c53a826700120cac48e837f088e0a8c193901b2002239c8a742a38012099c0dc81c1053e2474489844706fe1384338800514ea0cac32e876d04ce001453a81c10656192c2b882f9049e08347ec82cc853f00141338009065602dc26a891d0ed6111c1bf89452006406c2cf82a3087e0a7a48ec1c10372076c46d89138ab240c246dc23902251dae00484e1000a02dc26a837f088e1dac2a988c28ed7001405b8671065619743b5876d859e456c07b82108ed7099c8708009000a02dc86a81c10656192c1658571015e167c34e87d705f203e461089131b46247217cc1c103720844844824f0472104c1ca860084cf099c84282b90c9218fc15686450c960b4c06780bf01660014004832b0ed643543b68a7505f208fc18088db0be206542d08ce30cee29e4263873d083e2b3246dc37f00f6242c7d88ed72006236c7f1490b86e20dd45af42f9800a29d486a80cf017e0cac55781650ae242245bc81eb11ce3ff480183af216e0be472348e786e60dd459e476d800a0cac05b8aaf02ca15c48448b7909aa251480683a320051dae13390850572192431f86450c960b4c06780bf016600243b5800514ea0cac86a876d012a08fc47388cf8be2233a473c44700f640fc7da901b1dba3f9c46dc24914f11db600290d514ea0cac0b2857106fe111c0f583271f6a1584800476b800a02dc2b88945018d194664b8bfe8ae3341c1f1824e84cf12e484282b90c9218fc15686450c960b4c06780bf01660014004857121aa194453a82670be205940ca830119c6168656a866b14250c063b689f284cf002400282d3210a192c322863f0c920ae427085710ca229d486a80f7055a02cc195865d06fe19dc39e88db04ce0c0408385a1094246fa180c301159a239c0928aa28b431dac1084267a10a0ae4002832b05a6192c31f864901ee002427085710c8a194453a837f11b643543e587690d3a1f5c25c80cf016619740ca876b0422168434185ed04cd236e55786b703e21a6a328c0f7019e02fc002832b016e2abc35b816503e22de426a869a8ae3002416980b3017e033c842864b0c8a18fc32482b901ee15c40028a750656435432885f102ca0254467c59b03d5194627082d301ee421415c80cf06fe111c10882cd0b430e548184571816e05942238005016e138425c832b06fe031c26a821109423eea26ac59f22c9059632e81db0ba22722063c6510f961da42cf85a508110026002832b01a63f4c16781b90382192c31f82bb02ca42fc53a80c71516135487080af001229b42908dab1efe3c8c7708133121e40a448d400989a6002457180e50965135654584d51dea341a100c1331269059606982cf057619243258fd3038206e4002832b016e233c0578aa709a614842b886b7155e076c10086bd21c216840b291650b121f4a0b2c16501f21a6a2d0c0ef01e211242d048cf89aa031a2b8c6510d3a167c2b887d722ca1a120ecc1d90a0120ee329809d22a91ebe1d483a320011dd634887588edb2e643358ab88d2319c434845638ca6166c36d8b3b0e0a158a3b5c29304351bbe3e9858b22c91ade6198553153a17dc61546af8ce242f234dc4490421168619585a10eea0842321cbf7171d184e5f9850d178117c62c1801a8bc70adc188815902a2040a04ec09d0b8515c62e18599211513561f18d06895b2e6c49a8be119a22b82253c3f716e2240c5be8e75157112964fd8e891415127e0af8f2a88d70f7c08944138ab2) (q (ReplayFast.packedGroup 6 0x5cc07d41158c92192c057c367018502460038091015b032c3ea4091800e030c1ab80ad000e030c1ab8f4509c20014003880d0c7e032c3a780c306ae0d8c195807b0d3600be01880f901e2051c0ae84b6801344548a740078012001c6eb865d0ee9001e01780091bae3c6c85382b70cea1974057835d06be001c048866f022a061c3328185153a02dc09582b70d7e42340ac90d506fe068c0c682df0db61c145688bb9097a2e3a0c6cf4b05b63f520c3c4a91c8105162c58af6822b00240178091056e112c08a4091805e02bc00482b70cea197478d800706be0d7439a8dd7000a03dc0a2818504320244153414589ae137c33240af815e002435f8f1b0032375c15b865d08ba08ec4714115984a3c4a057c009214e0dfc39a80af089602a2057c0f7089626f2017c0091bae1974017845d0eb102b622480a881232a743ac402f80123c6c39a90a7056e19d432e802f012202b40038661073502b622389cb01ee111c1bf80a993c6360c81583a920450246461802f8012429c39a8f1b056e19d432e802f0cbe1b0c1bf8447000e01d607b89bc805f002478d91f11bae1afc853837f088e138485b802f0b5a083403a86bd08de3f1a03ac555056e43dc2bf83e31ec6238a017c009214e47c485b84e1088e0dfc0028f1b0aaa1afc6eb82b70cea19742ed8521054e19f4017820d17120e9c2b98ff90b864064817402f8bc6055452d4009801206f401783db001206f45ac8e37005e428420440358bc22e6a017c0091c6e191468a8009037a00bc14e85d71a1500be00481bd1fa60014195837f00f600bc05b812b118638dc15c863f0c8a192c0de84c90cba0b0c2b2803500ea3ec201ac115006901d612181e100ea090476b8fe30052061c0d986f50dee1d54352827901123f2c1a88e46805f001400481bd1fa62d640568e37057213242e9824f032a230c68580a9005e174c03d837f0c92192c19580af028a0d74048844b042102be2e984a300f60dfc39883670896414410b80f71e26140c0578642822b045410d402f8ba61924325802f028a05961ae8d00805f01d42e984a300f60dfc291824306561cc41b3844b02f61474828821701ee16bc8018edf1f6e30f47ca802f014902b60048e370c8a3454056413f89c242dc2908a6d203902be2cd84ac815b00240de8fd31c6e0ae45ac80050656132405680b7166a29d41bf8447015e04ae473890b171d02be8008327207e03d41a78f90815b002471b85d30c8a1b2203dc4d514e900260048891015a0024002832b0cba01ec3e1844505461754339800b016e063453a9143064101ee00284c900120bcc057837f00f64354195813f016e031c53a812a827f46f4056412b8b3e162c4738ed716c22854031892e815f001400482f321aa02b435b80c706fe02ba063c0b714ea099a057c005016e29d4264807b00120bcc19581e111ce3b5c1278019068a08fc7f180af03461f2c3a38ad114322d8c0318932815f02dc02b8a7506560b0c8428fb1055a157c0148249030e0c0440981b30dea417c22c8688815b002405682a305e6031c4488005016e435405740c78012031c00280ad017e02dc00482f321aa29d413382f321aa19dc39e87cb0ed21d1c05b8a750256068c0b2813f1732160c0cd8fa71781066e26b84ae82cb3c2c2cd89f08257435484282ad15222b94335819a817f13240ed855302ca06e446d40ad8012224405f8005015a459400482f321aa1f14827812b15aa3004591885117f504ae1758b211dfe2c7205fc009017e031e26f86c2817f0014056916500120bcc86a80bf016e099a05fc4c9015a002417980bf0372065486a800503d616947ff40bf80120bcc86a84c9015a0b4c84280b30c9618fc05f80c7156623f463f8b74818f435400291650f961da406384bd09960a7c5dc40c7818e31745ea40af9bb229d43a540ad815a19bc46180ad099201ec00482f3000a02bc3618653016e1f2c3a38a7506560dfc4738ed70256068c0cfcad1152104ae6cd865d210a3ec4325863f033e3f8c124819a815b002417980050972135c26f80ad0ca602dc14186770e7a166c572819b1ae62cba057c0ad15561b0c264837f025606e40578195832a093a05fc64b0ae102be0d18005099201ec004832b017e070419c82cf0c9602bc100863f05f1080626583751dae3c7c7bb859b04010ce60d185630c4e194c3e5876901663ca419c412b800a02b436180091556194c26482d3210a02cc325863f0ae21f2c3b4812b03820be4265837508fe0a7c2ae42f9800a070432982f88673167c23c42f98cee1cf40029155053e313c47c82eb22922df40868902853f45542818919072a093a0e0ca7509960bac48b412b86fe0cac0638a7511ce400a056c00909be136c25c80ad034602fe2cf856311ce189c1178478815b002426f84db09ae12e432984c905a64214059864b0ae2031c47384a6801304ac17c8009013b42ec2ea863913650026004812b013a0704056800522ca132417c80bf0d8617e419583db03722e9414f876d067219dc21f873d11da131c80f90af0a121d120e0c4c9000a04ac17c80bf0d860f6c0dc829f0fa2168205fc0090256027426280ad000a459417c90a10bf2136425c832b017e06e40e08ba5053e1daa05fc0090256027426280ad000a459417c90a10bf2136425c832b0cba0b4c84280bf019e) (ReplayFast.packedGroup 6 0xedc81246af8a1a22da2fac50d087e1aba2d5c5ab0d0515965de8b950d8e2d82220c4c118d910d6263850d1b9615943e387dd0ee61d242208435225246943b3878f0bea226429780b51a4d1ace28686af8a5a218c79b443b88762f9a352c6550cae293a34dcb79082912a64da90fd130902a62eb91c502fe01c422284a90152281a344c0b50cee1f2c396876906ea3d42332c6530f8919463ef91a48c8724cc05a8b988c072e5405a892e8bfb02d44c245f993e602d4463443384460ac4329866b1f8210ca2f8c16721f115c625d85708bc714343f688b522a9061e32981868bb747e443881ab137516be3298375030d16b606b86bb0915169e1ba8a388b430dd42b94599897a43022c9c17d09511566223837f09c215622c4c4c7030d160e2298ca88ae7131c73f44178d7a483420b45718a1a45443f64565898e158e22988a08abb29ec6f88a568ab304ac85b902b0aab40fc5d78bf48a3b1f1482788f489d701cc20b44bf968212fa26ac12f23b5132e0bf80cd240639da25bc233096d12063388578817b0b1c240400f801e048405e90f089930d6485544c581161eb20fac5d10ce2419c0fa44b78de63eea257c29b220912b60128224892318e424844a9819217f20fac3e103e9129e1f09032890701c40c08ffb029511e60c090f50542058c8db44098032402208fc409023d11ae32d910888bf146415c44338ca606bc82d44138a9636b2204c23721890fc6228848687b70f841a687870c8e1aca1d3c2b703190e564e389e086cf0f1c6774295852a167c333836706db001c8c74367852a28b217cc51305f10d961bb847e86c706ac1284361843a41221a7c2e705d628a21a5c5cf190d0a561a58295000a0d3a14ac00506960a542cc8296852b0d2c14a80b706b3154c1f8429586960a542c48fae8697001c6f9834b06b10d7e2e791ee86bb0dcc59b4359854202dc2e78af886a306bc0318eb885130a2437c434b800a0d2c6f9434f85ce23ca1a5c0b70696154c65d83f08697275414ac66705290ce62328f34864f1954746423f847e2372180c21d1c1d0be622d84ea85e70f941a642df8cb61b4a15cc4d71c250ad606684db22710a8e2ee8f42853f1184269919c830b03dc0c2429785da0b9c4a9422181e6110a044c22101110406082815302010a5600280070b3e463a143c377078e3822141cb3d00c627ca13cc3f11b8d099e192810d18a5093e4878873157d09161198938836706cc8c6423f800e19744e24229974a0b4a0d9c287165e0a1c0d9421996be2f541e78bfe813f001c04f4211856e15ba100caed165a0f3c58941eb961e43c20edc9790b3a2d920e0c985171e16745cd403b8076437a0dec107056906e6003822883670a244ee4195832a2d5a0cdcbe9125205a4591419589762d1a0c6c2350add059632987a0828f0a545b24047934e169c023413f82b6058c27d40d98ba21aba063c34b08bd030e2428f590f7d02fe0318860815f154c560905d0af902a67e28414805f04ac54d85931519001e003802f127e02a2056d19509f502a6054802f000e032c26f914a8153230c0039141000e203401780070e9e032c4ed817f029e05240ac80fb041a00c489180bf0bfd00be0039141005d0246091846f07c613fa017c007018600bc04880c7015238dc854836c81530014003802f015a024406380b714ea0064195823f028e0d541ac80a901b206340b28fed0b1602bc0d98ada81b303642438483059e0ab40c28195027e28f4329858b142a19ac6014195a0220ec47274147803208fc00280b706563d140568a75031a06540a386eb02cb28f40cd858b0365051e85b84e12006051c7f440c78b9e156406385c51c6e059456941b3942a325c601419b973217b45ca4195a00e3fb40a3c375015d04fe5fd85ed17fd031e00980170032173c11c85c6805f001c01780ad118502be5cc8f03157100be048802f000e36bc05b90a1015202bc1aa81111e8a02542cd818c81533404406402f815200bc1cd90a5118502a6017836106aa001c7a280af012200141958395088e031c05b90a1216e138453a8327203500be00380a9000a0cac017800b027e19740a3413f805e001c09f880c828f0dfc06c8b590bb504fe3259166805f02441b2802e815302442ac80a9018f17142e98763082502a60488559005f00bc78a8357088e001419586ef0f5e3ff41da900a805f0d5c1b180071e8a111c4e580a909c203dc406874f0c7e00ba048c0050656001c04880af0016031c06183551e8a051c8868005016e0d7c19585f9072a428453a813e818f001c0618007012202bc00c835506c23d140638195033642ec32f86028337001405b8a7506be0cac09f83950c0506563a78aae818f024406390a1214a0e6a09fcd07027d031e00380cb00261d3c04890f106aa3d14461839509c205640b991e2815f0d740614091800a0cac04880af00164434063418d95aa284c3288b8e830f1b6c1fb822f0e0a11d20a3c111018604562ac876308d5031e00380910cba1a442fc880d0c7e192484740af812202bc04e8007018600641228091015e0db400283df016e0d5c7a2832b14ea203406582ad21aa27dc18080c7052e0dd43d78ffc815f001c06183df0bfd02460488007101a192c3248115086602ba08ac00701961d3c4068091022a0dfc8498159028e06160188d90828f))) (q (ReplayFast.packedGroup 6 0x2843db85d923d206341e083ff14c2133c05083390f6e3cc463491e908c2196c33881f10cc6154c31d88f30156327c39082c083e347a4050818d07fe0f0426787b70bb231a40f88d5321f626a447181d304890636050857901a319d446040a18886034c72187c90142276447a86dd0e2a10e41b983f5078e1184683844301a602844ec85c10a1223d483b84d30766162c0c680d1165106361a6864903190ece4ec87c90872390c05b82010dba23b438a837307e9034633184610cb60cac00583b30909028622180d30f92390c068865b23d247dc1b48a0906b60284480827f0dba1c542c89159165208043318671069a4722480c65b16623a1a47ec8fb15da05a45ab48f99652162c47ac30b1ef923ce0c9855b048923b65f4819b0a61239e0d1816491c747b413748dd97d22f5406c8ad491b725bc45e81691349233e85c80da892f3a5c24b8eee907720ec84148b7897a3d02450c4bd21a1221e25e8f80910b001c4b240a395b2027c051423f808608fa3c4c4c10f1121c63298e7c90c710fc428c4c118a920ee00a91cf0849135626a90528d0f14243434297905e1f544a982971346195c17389b7214a263c2f187d512a60b9c4db829713464294260898e905f1f5478389528fab1f5405980d313060a5c4d184c719c626aa3eac7d5136e0a5c4d182d3059e068c31f90bf1306131c2d789aa902705240a78159135d1f56175800512d90bfe33982fe83972d9c8eb81ca803b109400e42458ba6091214bc29712da2244584429783060a5c07fc4df0a82058407f4297800a0a5c4db410f821e16da1b0c31f06c113262648dc68d2f3cb453990a114f514562f08098831719dc39e8d6317d61e0428a862b03163ecc34b46ed8cae1b722f6cb2f04fe001c17489b687bb17b450e83dd0dda256a2f6c5ed07bb001c50e83dd05ce2b321eec7d507ba19ba3eac007143a0b8c54c46ed800a0ba454c43dda14a2af426e8575000a28748508ac90dda1d941ee46ed957a15d42298dad0a962b1a2f6c2e512b50f767d38ac687671ecc37642838506018c8b9434185ca29c2100c0b7040217043e483cf13410cce2f6809884eb0ca41a041d980ba108c13a419d8baa067419988130ce61b2446a83dd07660762199c12706650766398867c833b175440983e1033a19cc27b867d0cba23520cec7d510260f842ea83dd03b208ec0ce8c2483b319cc83381d890271754339867d0c6a3f1a3eac7d50baa19cc33e863718491f563ea84f90c6a17543bb47d587b6408446a47d188a624023aec14b1742157237ac6f520160ec4726471b8ca6418a355cd33042109ae035826a8b13255c2d191648aeb1c6c526875d0aea2e142c4858716fd15d62ba8af30d56001c526875d0aa342842a8475d85ce2e1a355c97d0d561c6e2ba800515e51aae1728a4c8aeb0b8c1748a4d000e25f2186c30d04811576206857500ed09d63ae82750e35148666d8520891b12342ae4603849602222f9c6591d0916268508b808a0f048c283456583ea02e225bc2e3128d129e2e9826f110e01ac25b44798d5643bc674443391ca2a3a17fc67505e102ee05d8b29218e001c4d840bb85fe301464280ba85ff166c5fd40d9864a17a205dc0d9125e0bfc5f780bb118610cc5b08b5b15b611e4544865710e61f146bc8bda88f302ec461843316c22d6c56d82ff17de036449791e510e62f6a219c47917f60bfc5f784390cae0dcc50a80d919e624ba144c653051102ee23c8bfb01b2180c15782c3172a19542f980ba85ff03640028a890cae0abc5fd85f30ef2180c05d40d988f210cc16184a717f617cc2b2872522d20bfc06c90350d710bfe2198a1518061f4417f8ada8acb0abc0c082c9016640d419f44a7886615941c084db094d159632b87ca894f1da41c084d70ac910ce2198bfa854714246f782a30f3110ce2538b95000a2a2432b843317de17cc6e28588894f119c219c00508662a2432b8bef0faa1f1456d904f094e2f6c6d1850906321e642ee8daf0b26047a3eace7d064a17a48aa8bbd17b6140c67c4433942a300c05c8adb08f210cc5fd4479800a2a2217fc2b1044647fc17f42cd83022db49008c7081b3120c6898bfb0be602cc3ea811501b22e54348811706ea34c40e3847905991f566898a8917f617cc06c8b9503ea2f6c15782c90e561c743e9c3751a391f460fe8bfa8d53001c89386a88927124c6a347898a1a1e24894434f869e449453246a58ca61a923e3c59b0b2229f20e2c05b03891ebe0b18c3a89c7138c290459596c23cdc5b244e58bf2270a0d4c5950f5e06a427289c28f5f26b40d48a128d97004c00c805503ae1b2c6aa8bd88d97004c00b8019078e2de441786ca8f5b43943ad47a1850a430a3cfc6550ae11dd626f83808edb116c289810a8aa319bc2a880f91961107e20f83251e091dae0f982091c7106560ca8b3c8ec70b8c4a4475992de0c7c4b04755817208f237bca6d0b3e422a0e6c6f707460ef47124191832207340038dc08e9f1b14324834c86c318a41b08c8c8e8b114c25e91348e6318dc18a46fd8a9a0592126c1af0562088c56887950f3e45a438c824d05fd1be60bf814e852709bc149844e8927124c7a346f79f320ec471146f587860ea472443e593f20f92379c65715ad1bbe0038dc6843308648cf46c7910a25e44c28d0913211aee4e086fd0756) (q (ReplayFast.packedGroup 6 0x1ac03f81231f5501fe33991b300fe19cc2c2806b00b2015c0418143015a333474e816f099e016402b843d089a3a92056c6730b0a01fc04180ad028505be18f88408287016402d83dd0aea1e0432a86a0827f0c7c1ee40ad8ce6161480b81428107215c0f6884c8103212418f883680ff19cc2c2806b0102405c03f40818296055c6de407f82860962035c07f009e01c402c805d00d6175c7438fe50102217c42280ad10b90206040805900ba015c041887f0aea07441bb87c08107194c02e80570106382c436408380b2017402b86410a121dfc39987070fba0fec1bb880f108d02064478263109d01f602c805d00b6213443f83dd0aea399c3c0406b80e2090c03e80810106016402e805b00d604fc0b78227109a217c43f83dd0f02062c39d8625060d089e02c805d00ae016c1f28757044e0fe4422416f80fe01ac09f807100b2017402d816f109a21fc1d9889306c61b04289830d0f510ece36282b7045b0b8c34b416f80b2016c0b7874f046a1e9c7b6831302aa058c7aa85291ee105be02e83b310ba2094432413f80b2017444a8857111602b6320850911d501ae03f8071015a113409f885710ce10e41918071089a01ac02c805b1eda3dec12d825702de058c349416f82de058c253413f80d601c402c805d00b60fd40f6822d087e3e147b68f7b04b6095c0b1813f094e18b2116c071045a10f4267c31f106508b602c805b1eda095c1978f7483db016402d8845106208b43ab916903d90fd628386930a06133c42283f510a5133e02e805b099e08a443244cf845a33fc3ab40ad80fe01ac02e805b109a225405685070452224a056c84d00b2017402d83dd0f021ce439e870d0fbe1b0444984cf015a140c83844cf80b2016c1198ceb0ced0fe6419885d213e1e021f2c05900b645a41f2884b0f0220e21f2d09b0783016402e86408767016402e8057044e0fd43ab8b9111110d8e02c885f11262254277887e861b1ccc43c81d10daa15d20a1c12302850bfe39e865085fb056484486590cc2359c1f2426380b221bc388888284b3017402d884d11262254114c6c10e1a1f6c5c14143828610e40b7c05900ba015c02d816f10ae21043c083f90e2a1cea0b7c05900ba015c02d82270eae45a41fa883f0f02214a0a1c05900ba016c422886710ca1b0441287ab10ba1cf40918781106501fe0a186590da601fc33e87b105a60002036c65900b2017402d806d202e01fc4d9816f0f62097c1148f6b0286405c03f82628453405c03f85852306100a0b7c659202e01fc82a816f1d363b2c11483e91d9505be02b805d05fa3a8c80b807f1366097475d82591daa090c291812d02b63b6c0fd816f02fe3aca17ed01700fe196482a805900ae1fa417e814b1d420bfc29c8f5d1d4e0e8474f42ffa02e196403f905520da0fa217ed01700fe196482a82fd02460fa2131c2d304c50bf680b82f1045313dc408407f80ba015c02d807f18ce0bfc63b407f809e2d9c339807102a201fc18683e9001501fe027815900b633143b0815d1af501b602e805700b601b402790e718ce35dc0a890e502ba150a036c65901ba098c00389b306c60f042e885d505fa470426f82290766101c20688bf081e01b403f8d210a8d0ece0a786a91d962cac1d943c189be098c4d9805900b6472c1bf84cf00620f0403f85bd1ede3da41dd8e14878300c41e081410d8619a42a38dd31631133e1b186f88783050422585468767015c02d8dfd1d9e0eec763407f80b201747c3807f1c350d8e065826285fb017402b805b1012213c44e889b07b21b5c36042fb90620ba43fa40dd85f6224406e42df900a013a131c0011365037644f84cf01ba22a411587ab0f521cf413183b3108640dc43a412984561eac38c83c1025220b400387fc8253015c02d836281bb0bf43f780dd102a0b7c41680071a261ff443481290b9e22b4144889e85bf0b0c000812981ba20543a6805700b6197433d865b105a21d444f83b30e2e383a06ec2fd0fde015c02d82df0ba621d41d9873b04c6210c11a84f30eee19743988c65105a04a406e80b5193113ce3f7805900ba015c44681d10f061ba41c883a710590ece17e87ef00b2017402b86e70e660e440e8882d1f3e223217ec05900b60ecc002882d06520bf21e0c05700b637da1d9c6b905f70ecc279850b111a1c8443a878500b20bea131c26307811e161d984f30a1614244464721876613cc2858273105a223402c805d0c821ccc376450b800a000428588210cde137443690a510ee19646e5873b04c6341441c450b8cde137400090a50cb2142c3c1873d0f0a098c68287208f0b142c3be8769103e207422d892310451c86285877d0ed220d422a89231079142e02c805d03a2411443544f38766225c43f84f3214a21e2279c66f00b20174279877d0ed213742ba8fa7111d0ece28583b28d630004793450b8cb21ddc267c00500010ece00283b30fde133c00081231f7d133e44f8005105a210c13191690cc90fd602e805700b6089c35886c087670ecc1e0c00510590ece32b83c1102a19dc38c83b28783195c1fa88750f0a0f021fac05900ae318a1e0c657112e017402b805b157622b411388690782142c45443c180b2016c1ed82fd85fa210a1d9c05700b6383c44f434d800e23da160ccab193a182c65942458a961f420f8c5d52369063610f87e28157) (ReplayFast.packedGroup 6 0x428400285970b522a1a019c03302e700140b9418d92522fa44398ad48147028c19e417385da0ba40b985a3164505ce2d1817283171aac195417385d242842cb8b1c82df027c132413f86e6169a019c2e505da00cc8509196806707840ee81e102de175c0e388cb00aa00cc86585d505ca0bb409f87930b2e02ec53e866f137e0d740788cd882df0b94176813f1fca4472051c6bf014609920abc005240d050617f8a94827f0bb409f866f0281050e45a8530827f0784903813f02830b948cb413fa14a137c8508d4f028207840ee813e82830b94210413f83e607fc10482051f5a38fc0e98fc88253000421a41198b46162c4cb4111855e2eb207fca6905ca265206ec43f0a6902b612e8190815717f44aa40838682266a03fc2e5135901f647b82e5052d01b647a83751f3901ae1508b2880bb0ca408d82750292052c7bc8c0b0625016e49a85e11265016632a867680af0014050404f948e235c03189c280030004175804f000a00042cf82e71045013e000804f10320bb400387f6809f0b9c000c059009e000405688a500d9000606e804f00b22064000880300ae016c03586e480b3013c06e80011006016402b805b00ba1b9436f866d22d2464441881190d7d017603e80dd009e016402b805d109a27a4055806c80bb0374027806d00fa016402b805b027602cc859883100fe33dc39e87df234a020a027c04f00020b8c3ff800705d21fc2027c07d00da016402b805b01fe001c02e804f07b21c3c38b904f0dce087c34b83910aea3d3c6b681ee809f017407f800700da013c171881b0d2e20a40c6866f0dc2429425c82c5103d03fe03e82e90222059c0b487f901fe01b2088c07d00b2015c09c805700b61b9433681110233068c128411185d2016c36f916920961fd417186bf0fe501f606e804f0fca01f402780dd05c61f92056c04f01ba016402b87e510320e4442340ab87aa0b3a041d0a510910206329867680fb1f8c00382e90fc1000600085d300da013c16f89b280bb2244036400180da013c16f807d010201744d98001000e0ba43fd405d80ba016c114408180da013c16f80810b0a229a040c06d009e0b7c2c2805d00b634bc44e407d80fa01b402782df01ba214c422836b0b0a215a03ec06d009e0b7c8d9406d80da194c44f406d8a2e01b406e885b009e1fbc02c80570276087c059889719ce21d41c8808080db013c3f780dd10b6016402b888d00da04e410f889702ce04ec059807d010621d203ec05900ba074484d8665113d01b603688ad01ba216c02c805d00ae016c37286df0cda426c1ec81d109e2205443a845b078221f4055889680db227c03e88750cb602b44548129045620543d58f210e7a01b442140ad80fa21d432d845c80fb013c3f7805900ae01f4631882c80fb037403e885a8107428c26d90dd036a41a478b854080db037442d805900b61e02027c0dd009e216c0368081905a01f600382e90ff901b606e804f05c6216a027c0dd00da01f4358804e80fb42d4027406b8cda3ab2027c04f00d60174195807d010220041918d9f0106210414682a71fed020e32c805d00b6117441e8efd107d0206027807d0656017418f8d9f00b2016c056407d80b20174418884d064a464439d873d0e661f7c320868520fe212c2818a771091013e02c804f0a0601f4418919123aa41c203ec04f0a06016402d807d000e294c17d407d809e140c02c805b05c6294c40b404f80b601f4027808110620cac1918fea8103016c027807d06560c947f5404fa14a013a03fc3230799013e027807f00b2016c286883712d62122027c07d009e020c0a0832b0cfe016c7c68d6b01023f9c29481108107015c02d867f02b63b1203ec06b0eaa01ac2df90e71365013e035807d047a01f42df804f136501f602c805b1ee201f4041411180b2016c42683dd015b1a843c0408380b601647b9867f06563d9a03ec04f00d6196403e85bb0cf90206200844880ff016402d884d12d60f7203ece9b009e19f42038f1c80d701ac08c8ea300ae017403e815b1db501f602e811900ae01ac03e80831df101f6088807f015a01ac08c8ea302ae017402b8ef701021b540a884491d663bcc294807c810301ac02b805d023202b4751815b1db6056474981571dee020424c8eeb0736015c02e857705c23b02088c05d0232015c03580ad1d46056474981571dee31dc2ec85b7082a04446668edb027e3be430081430102483424c8eea8287197c02e80571d2631dc32c86d505c23b042bb8d6715960a4a09fc06b00ba015c08c8ccd1db6020e0ab80828233055c056807f00d604fc0a18e9b00ae016c633815b1d8a05cc2db91af19d217fc08c816e82e7016c02b8e9b02b23a3c7688c6721120bf47648499010105be2db83df037e0aa20a1c0ad065601ac0ab8142827f02b403f8eb705e219c409f816f02e647720b7c6710b6e36bc8ba806b02a204640a7801b00823e2209fc157015a01fc0358057211234a40b7815902b60bf40c5808103da3bbc7748497044e04fc426422787ca1e2c6ac41ed8102015c33f8ef109323a620c5c0571dc23b64748849910f2142443b416f82ae02b4035805900ae3aa4755867f06563a720abc06b02ba055c0a540ad8be602b403f816f046a0fa20b7c06b02363a6a0a1c05700b63b4c768867f1d8902b6035811b1d45020e33f8ef680ff))))) (q (q (q (ReplayFast.packedGroup 6 0x30fc32c90591a3230d461485610b622ffa012c06b04b219ec02684170d7a009432e8135053618dc12b856f0c6a341c31985cb0cb2193c05b8a75069e40a42e0402580d6096433d86bd009a105c82c8411072e017c09a865d07a20092026c65b06fe01340cb844b0786075e14a8db8832f196c1e2825900d61af400e865921720e6c54e8197016e27cc68489fa826b01ac12c86330c5e04d41cb839b003208e4225861503ae15f211cc06b04b2196435e865b241a0f1415484e118b6371a09ac25900d61af433d8135047e105a09ac135003a19646e390b913bd04d632c81352172371a09ac65b0cb20fb41bf865d038e04d402f825507e5065e00e865900e740544f2406b806600bc32d837f07da00741e183b11b92102c0448c72805f013414c401d84b218cc317865b0cba090c00e83d1038e074c1c9820b1c020e7414c401d8486096400e802f00d6065c11c83970d7a483400980251826308c61a82590cb2196c32e86350ac20ee462384e10a6e2c6427c8c491bd24512012c25904720e5c009920d03c200941de865b04b219641e282a909c214f46378d1100e62c6409682a7065a0892154c3bd1b75009601280231a6108e60cb823915260a6614c8d7d18710a661d183b1186908e663983b11825065e319862f0cb2083c0b985811186196432e82a10c2a15a45944173841e0964319862f0cf60e5c35e839b003215f430a829901c632dc1e48329047101ae017801d0486096433d8173032e0b4c10780310552356c319862f0cb219746e485810ad601ac46142d3832e00740b9824305a6310c16fc3b11b91065e00e802f02e6090c0cb8ff105a7096433d86bd20b210446d28076832f096433d8031032e0aa635e823fa0b210420cbc20f030b18cc31786590cba160446182a111f105ce12c865b0cf631ec1da8c6f06fe105c20a8c7306ae0eac1c28037182500be00e8243005e04d632c865d1b8e04d40b980b70352317c69d88bf06f100be12182590c6618bc32c865d005e06146e381730c2a02dc464857d0352483489e82a8830b1964855402f8cb242ac152861504b218cc31788c90afa1af40cb8adc803b090c32c805f003a00bc0c282e9054a185446490aa830b090c00e802f026b0964319862f0cb2371c85586190476345c628402f803a017c12182590cb619ec09a802f05a6105c1bf8185052a08fc61a4295877a0a0e1da8c42830b196c12c867b00be090c00e8135005e0b4c20b837f0d7a196417082430cb2196c32e8db91b6a0efc1f78dbb030a03dc14a88fb0506328a169c65b0cf637241da83c31b620b7c61c402f84b218cc31786590cb60ba41698db1077a0ee461c8dcd041e13842c088c3140e00ba174c2590cf6105c1cb86bd073600642258a9d047504d61d8805f0cb619ec1d183a9026a36e462182df86fe109469680370d3504d61d683a30716017c12c86330c5e196432d865d05a630d46988dbb041e138407b853d0b023534651814f1a2215ac09a88d285a718cc32d867b06fe34b41ff82390476171414c80e3065232da00ec05f04b218cc31786590cb619ec169837f084a105c16f83b11a5a0ba4865820f006e160400e8b79118602dc20a80bb0c2a15a2174cc290492308a169c05f04b219ec16982e9082e0e8c16f42e98cb2196c170c29502550b7e69a82491ae10b4e69882491add0b3e0d48d3c858b196432e89d90cb21974286834e84f3196437b425984b2094415086590cba09e42cf85a5227509e6162825904a20a84167827922ad0b3e12c8659063209743278be90bd245545ea850302b61f3a13cc25904a20a6c32c82a104ba19741ba8bdd0b36131c23e818684a31964019865d240e26b489882510c660dd46e38279217226d40d486fc858b3b9c12c42a998460ef46984259891e196432d864f0cba23d47ce8259202627644af837507ee16bc34c8049058e17042178a37144e3cea149c6590cba274a13ac8f504cb166c13f42638cba196413f86590cba166c47a425d89ae228a128c65904a2230a12cc6590cba167c47a42518cb2094415090aa84ab481c0d442518cb2197447c423f878636e2115c0410f7508a606886cb0dfd089e2fd8c94843f0af44034209980224d423e8c58840b00cc4d64195897e06520ffcad5035e288a0fbc4cd098e2df20f9c1f303ee2c0c00382e314bd07de5d981f7121205f41a185a30b36262c1508bba83ef08145b581ff14be02d40fb866f0972338a102c8a503ef07dc52f81ff800e07ca0fbc2e7017507ce019898a828b051457a41938d3a0b120a2c1450326001c0198962832742847ce40458cb6064c11f83eb0911000600080448137000404d41ef800233f20f6c0010ea10036000800c83bb000434641d18aa607da0b9cc33215500ce0b980328317446c05d403383c2062c0ee82e5006616a485088f68377070c89081bb2061070e0e18c0c831707cc01982ed05ca062c0e8820503a20014176803305d216a459741d180660ba417281d103de07440ff81ed0d7e0cac66f80e905a507b60f091268317237c0f6818a83df16a451a418b83161dac0f088df1c5a00cc17682e905ca07bc1558a3704aa29d20f7c00500660bb41728204831700cc17682e503de062c102c8d911ed062e46f81e105ca0ba41768e2d03de00140c58a3683df237c0f6c03303c20aa40e8c03305ca) (q (ReplayFast.packedGroup 6 0xa46a640258002007431786590cb6197431a8025216e257c19e834302c60f2a012c6590cba00942cf802711e900960128027009a01a46dd8a9320b2378c1d48dcc80d3196432d865d009a23d46dd859b06fe09fc20588ce804b0074000802500a618cc31786590cb619ec32e8c7d00d209bc1068027009a23d46dd858b0f76160405d4069803a363c00086590cba01a469e824b13860a4c163834301e632b2034c65b0cba0f441c28dbb005f009c02640258066000400e86590cb619ec32e88bf230e481c1378af1059d000e000865b22d9000600183c5000604d432c865b0cba06a40128c19000211140c78c17030a257a000c0251832000c00081350cb2196c1bf8c35074204ac61c843709562a7405b40258352037c00184b90206000432c865b0a76454c85b40038006311c01282990006196c33d837f188e009461c804b003a30b400081350c0a18841ff840b187e304c0b18423011a07bc6184003803a196c00183bd004a363c6dd837f20b20d541f68c7d0726081c3018d3c804b000409a801d004214dc06d40218cb2196c25084e08007196c001837f005d000e01783ed003a196c32e83b11b0e06a42058c7300060224121824b1a4a34d2001c01d1b0e07840fc80a51a69000601386590cba196c7ce80690002000c012837f004203bc073806d9b76328c25e8dd4804300746c286590cb6197468883350042328c075854112be36ea010c65d0cb223d4019865b0042089409681d6804b04d40d48001003a196432d865d088a257c0128fe11b1d009632d86590cba06a409a844512be01a400080030066054c01280a701d636ec68f840b1aa20cd463e812d0f2100960d48001026a111432d865902a63f840824003809a00740a9834280030074000868f009900060d480690c5e18d401284b11b4201b4247801d01ea36140498033199e0b6c6a681731b8609dc21681ed0006000207ac0251b42007432c865b0cba0d541c98117043603ec0bc852a80db007432d8d93006601b41f683bd1b7e41641aa83931902180c69f406d803a196c1bf8d8900da36fa012c069035204d401280f51bd604046e786590cb613841d2844506fe36fa080c6590cb648341cd84e10d7a36fc54e8445016e04aa07ac02500d20ebc6e7920d077636fa012c06901ea009408083af19a5040690683bb199d009607a8069035204d432c865b19ba009427083a5088a0dfc66740f5835204d400e867b01ea125424c80251b9a0b6c6af913f0c35009632c865b09c2007432c865b0cba18d422290c30a7a0dfc01288f51b62361468886bd066a167c27c828e81eb03d400e86590cba18d41a7834304f2054427d40f5803a430c32c865d069d01a631786590cb6197431a8c49020230640348c470962125485b854103060d3a034c1a900d204d400e86590cb61384222853d06fe30d4036c343004901a608081a91b42135c2478c190cb2196c32e81d1183e03d42248c1707da2dcc366915d00d230d40bc806c80d30074616865b20b20d541c98c1300d2308a0e8c01d185a196432d865d02ce0cd41a180fb028a23d41ba822b1869040662481a90cb219740e88c470202123c6ea8c17030a039c60f85410a4e2762080c1a903a231240808c17030a3904162410183a202cc08041d1803a03ac077834303a1075e2cf8afa83a3197432c88f50cb63e7400e82ef182e167c1ba8afb186a45e40a741a9826a007406d418f8cb2196c6ea848f216d061600e80e7068504d60c78185003a084c32d81a903a230d409a8c4307260d541d48c3883a304d414181a9826a0f0c0eb813507860b7c32d8185031e00741aa83930425063e32c8dc6830b19640c2858f003a086c0c78185003a38320cbc59f08f906260198296830b04d400e8185185a0f0c6c64185826a06140c486090c1a379c2bb82de8313061409a82070cb60a541d883c31b9236e43dd857706fe41640218de707da31ec0c48d3a830b04d432d8c430c1a06140f08295075230d461c837f20b21eec2bb83ed1826010c6268c23031309dc20d4185826a310c306801d0cf6197414b81fb1846063c0e3906104d105ce2bb8399158500d601a8b98826b196432e806b04e9038e32c88c2814b010c00e865b0cf619740e3840903120e1c20588e280d70074861844e809b196432d865d00d9009e00e868e804b196432d865d11ea3e741bb87c8803b19ec32e8259004a0134128801d004e0e5c906806b186a0a5430a844b082e085c13083d080d70944013806b02e60a6c026861504c501ae12881d3004e0964906839b0d7a0e2c00e80250cb2196c33d865d082202948b78d3b0ac204ac0358de8814b0964013920d003a0efc1da8dbb1a9a03c4014c2db199d009e00e818504a10076128804d004a007412c865b0cba44fc107820b18720a6461183a9075a0dfc2128c43188e0fb420580e30a7a304c2918c1f00520294013812d1aa2305a035c01d04b218bc85c82a103a202dc149404d8cb201ac855806b0cb604d460e820f009a0a6469682ba826b01ac12c839b00d6007432c88c30ad242e405d859f141901ae01282590c6618bc32c867b0cba15f446486bd0b8a01340358dc7016e42e40e381a9184501ae02a801303d1013633d863304b21af42e280250cb2196c107820b189a308c05b804d082e0dfc0958c34809b02dc01282590d7a) (ReplayFast.packedGroup 6 0x43e140e180022ed206fc00108b9036e00087b2816f000482a40a780023c82052c0011a09025e000867c81270004326408d8abe24c2041c69711ae288c79f8a6480eb0ca4093909680db29b45ff804da25a3002017c0010cfa1ae40c087771992058c0ad800d206a150c07b87ac803b167c00e866706da0c2a014cdb702c2136c65f4025a23e1ebc2258f5a803b0b9c2cf80050a9e055c002859f016e0d7c6c5400d800200a4012801d161a0034017842f08062c2c21f8b1108722b9c2ea8d05152e21c4036402f804a00745868029004a007444890a5114a2c2c57e8607028900960148025005e42845e98591179d00be0128033005215444ca4025805e00cc02680250052020c2a88993087201d2041ca43005101d6014803312f642943038986809b00a43ba800c804b00a40068775004a00a400690bb214219bc330849102fa30ec2c98cc9073615742078075206900960128b510b362d2a012c029214a001401780290d4a0094337800d223e05f41a981c701fe14942ed804d102616dc07b8428809b2a9473e8b48804b00040178029001a3a145a48b3316960dd40418b3f0ae642845a6401d803a009400e82e314d10076046800705c6013400e408d80660134196859b105d0136014804d0b0a0134196800d0cea19c4068808d053a11e41f4408d865a00a402682290b090136014865305c60034026808300663d4c4c3808d0ae225ea046c029001a252c4c9810f09be1c2a041d0a50051013601482e3000e224445290a50d2e292c3cf8a58805f2294014c029009a00bc003859f093900be01982e7000a252a014cfdf005e00342e0911f010500862ee85e7031500360068021005222442e040898462473a034c001141d0036006806880db429457e40698042013601485c080930004739402180420134024859b17a901362cf80290939008602480211fde2f82010c04d005201242ef802100d2246c5ea8b7d055e02d40368bcd0112280c0fb83751e4a46a4041876f0346106437485f116d9022605a91ea80db0124157891b16fa02d42d1858b06ea266c05d82a106962f7c5d691d3140501ae1bb8a9f06c901a6173804c80430134173804d00922f546428049140606bc15780290bbe008436d87cb0e0a425416480b300d22f7c1af858b017501a62a68ad120be0da4228848a809b00a402491f514e1012633784df001b00a445290a50092003452c8a4b214229a42d08a6a801b0124006804d214a2e7c44090a102522f3a026c8a516e90036452800d2142162c5bb400d80920dd4852804b0fce2414094800c809719bc25c80b507ed012645290a500521a5c4888575173a195c15780b521422f1c5e28375048900be0038020805300a40038021000e00948508118804b001c0124027800e009a014c005000e00cc0f1402780661f52012c03313290086019899a803b166c537400da1422452001c237057a14cc10f4001801a000400e86590cb619ec001861d005e008401b87bb1192230a010c00d003a19ec001861d0cb219746dc8dc31b0a008430590c304fd000e00184b90cb2196c32e802512be3e7425e9161069d0096006801d0cf6186c03540218006000400e86590cb619740c7895f19c2328a001c00d003a19ec30d8021000203c40068001003a18cc31786590cba37b40018d8e80430034000801d0c6618bc32c865d004237b46c780250007230c304857b0afa000c1068dbb1a7a158489d4025801a0074236402180420034464801d0cf6186c0714021804a008450b91010a7214dc00e90c30cf6104400686330b8a196432d865d016e04ac6da851b04010096006801d0cf6186c01280010cb2197401380f91bda363c304806b04fd009e006801d0cf6186c32c865d068609d2012c00d0002007432c867b0cba18740138025091e03e407b834300920b0413f4027804e003400e867b0c3a18bc31a8ded1b1e12c429f8deb1bc6373430585c30d7a13e2013c00d0716368446480271bda33746f584990ace07ca013c38b1b42009600086590cb640ec270400d803a196432e8025218623d42cf8001003a0094861804d001a05fc01380f701d2151c2a08163005235940ae814a804f0094006817f003a430c000804d029e009c078804b0a86359481a802880970094006817f228d009e012914b001b009432c865d0cb600748618f9d000214ac029862f0c6a009c3dd800d01f203b4259834f097a373466e849905b237ac0b18da6801b196c32e8659003a0094861800d15f631ac025854102c602246c0404b8cb2197432d801d004a430c7ce804d0bba12e426b834f1a721d948278d68801b196c000865d0cb2007401290c30a56014c0138385068a10946a887bb1f3a23d40268523193a323c6528097066a012c51b88ef055e01a425c84d701e246a41a78c890362069c07081710de20032034c3ad1959009e01286590cba196c00e90c31f3a00040268d85004e344419a8afb194603dc074854102c600a2013c00101f203cc03640258cb6196401284e1000203c40138da10a06197400e80f9068623d44ec859b04fe167c2958053009a12e40b18029070a0d5c0468069198d023632e865904fe00cc044885900d2334c6658cd703b232e2044c32f066a3432034c01d0cf60b6473c4029999e0b646cc4027803a000401280f906860134078800302e6))) (q (ReplayFast.packedGroup 6 0x1c74792805700b5047600e8a1b0bc22862087c01d000e0a6c15081050cae1f2c3a380350012043c08e801d0b3611f42d7411d88ee29e40d7819e821f007400486570f961da484a829b021e00746718008821f29e41ba81af1ea1041628a88f681eb118c00640f38f260032078c00b1d0d03b61ce86bd15390396038814d0bb2025c5b383d6819f043c00640bf89f20032054cdbd0019028e1a6882e8123293c003897e801744140488673001a19c40be80a300e202a405f800b07d21d6a05fc17d0122352405140a982fa2e8a051c6790ce219d463a8b6702950246322817d095e203488282610396052a005c67307d2058c005407fa22212bc241807f006625c203fd11109060dfc00284af0eea01fc6e34089838200241bb81470b3a25e203fc0ef059a22fc318405782fe00bc02b8353229a371a02bc2c3005e002413280ef01be054405483e901a100be01782c30012015c25c84db09ae05b40788089001200cc03f859b052d02267ce834f06ea1d1434c87c903ea003203fc0f50049015e161804d809a05fc0a78105006203b40fe404d870203347ce804d001a1b8c1a784bd0e8a05b40fa87c8809b0e040668f9d0166194c3e587690fa500be017817f009a151c2a0815d2296052c5d08caf0aba034404b404d858600bc1958a75238a3e740048375009a025c86b8d9a809b0024161802f238a3e7426b834f08a612e433c804d0586038c132404d93721f22017c17f0d720e040b1815b005e1d74703400982e22c8c02b800901e60e0435c8617005d003e02b817100122c8c007850305724512004c07f001a24a4026800915aa195c63f407f80fe024402b407f80ae05c43bc8b2280eb35e4006405780ae2ee45f4800915aa013432b8e7c80af002402b818d001a11a403a800915aa0c9403f84f9144a13fa03ac057001206340068075171e24a45f4907d16bd01fe1e3867300122b5419283e117fe188c0718c0080eb002456a804d0cae466a02bc009009a195c0b88b23001e2372004c009009b05cc54140098012013423482c30112015c1f08fc680af00240b88b2300ea002402681731c86022409d819d17fe1a7460087d70bc21a0428181270f9d00260b9804d02e22c8c12e800902e22c8c0be8e4301450026026800d125201b402b8b8f08aa2e3c54180091f0101b6026817104ba2c8a026c06d177205c4591804d08a6116c5c7800d08d609cc044404d81ca01b45dc804d001a04745f4850d0f961e648aa85dd063205bc5418089116224c2026c07f12522ee4289804d142605c4591806d0f8a418c3cc915521360f1c2ee83191476041c1898311043a19242e285d116be3c2405f407f82e22c8c036800f228205f472180a301da01fa051c00d02e22c8c5f491a10bd101b60268171164601b44948185017101b60728bb90146003422d914517fe033c03682ad026f418c1a48798819f033c54180a3001a2e3c5dc845b110d01b60728bb90146003422d914517fe05c4591813700da41945ad8b5e826f30946db40cf809a0adc39a90850422033c0c840e582e2039459140a382e22c8c0728bb9023a2fa42868bff02e22c8c3cc91550bc20c64600819d01460222026cbb902e6390c09b8bff02a604740448be9033a14340264153826e05cc721867517fe00348a28bb908b602dc8328b5e826f05cc5418e43177205c459182af027604dc00685d3046a2fa40a985dd0b920f1c1a385490ed9054e22d9129131a1f5c083877b06ce1d3a09dc3db011104de8e98204811302244948b5f023a2fa409b907d171d04de7218b5f023a2fa409b844111e104de23180891252390c5af817116461ee43898f590166030409d86770dd200cc09b89ac8277118c27f85fb043e2de209bc107027604dc03181670832284a08ec17116461de404840f3806632ec4d6409182e22c8c22f8bb9171e43543e580050ed22a0c45081570113054c007c0050112062c007856515aa2a0c1588e43142603cc6488bfe8113062c50981731c862a0c04482af01e62ffc648818515a902260c5811c801f062c5f4808915aa048c05c8091043e05f40078ba10035062e0be8419040901fe8a08a83004a01fa0c2c18100b905ce00382048113054c04480e5a1aa09cc7214089864a148c17b8c4b11ba39f48aa810717ae2ee202bd07700ae134c33a8461235602240f289a91d163d6441d82bd1c86038405d851d00062ffa044c4d30112390c00382b701a60b444e8870081132fa45af843920ee46ac0c585310176066c33180890432134c5f481730aa618ec15e82b71352390c5af8439030a039438f4173a35602ec0b982bd056e26a4721818b97d22d7c21c90770a6216440cd8089180106164d48b5f20ee24a4179829f14fe284a0b9c4d30cea118404990fb090d02260028a8306520b9488989ac80af46ac00680570fae063440786850d022c8c18c85dd1dc62ffc49b8ab11801015e006848f20ee063402b88f101120af44d4405780ae390c34e4171865a054a0abc929016602d46738b8e82a7463c00388f482a3175c0874135864a2b7a095ce1709ce394a08cc11921422c04094c58b03e50466442834e800300048e4411780021b4a087c0010eed040e00086908203000450040ff80022eaa07ac001238103ce000910881e300048e140ef8002355a076c0011a55039e0008e8481c7) (q (ReplayFast.packedGroup 6 0x33c036804f03f210bc1b98cf0824b03d405f40f983f20dc47c5406d82ce3fcc87a87c5209e1a0c08280a30ba231fc05281d080bf03e4067805f001201b402781f902ce0dcc678842f0a8503e600480cf02ae01b40fc8ff301021b6c38386e922fa1f5c0278139020e203c1b9909d078e139c19e406d80be01b447b90f502ce00248be87410fae0c8c6b483370bba0a140f8406d819e055c146860500da3fcc33b87c50e86413c6b481050ba2008410e886102620c8c6ed40a391ee177408285e70145031e47b8d691ada177408280a381760c74138406d8cee1cf40368085a2920742036c05f010a23dc2cd806c810b017c87a90eb01f21074071405f865a3fcc34b8169010a074406381c50d3a19dc3e281250f1a1ba484d80b30066080c02f82d10146091c28487bd188216e425c83f11f15091e2ea8697048e02fc20a8341222d091e18e88d4838b3fcc34b80cf02ae2ce40fc4109863a0cf2063c107010a07447f9869702d2033c0ab869d0db61d0433680c7021202a47c5833d001a0c74228864b0682235461388f70266376c1ec8319043a0c5a084c92b0d2d031e0678ff30d2e05a434e86db0e0e1e3408381f9009e031c21c9074818f1a5c05480c705f60cbc1e382d4818f1a5c8c9848d0fd902167f9869702d20cb4067815704560bdc34e87cb0cee1d043eb87470dd21cf4019831f1942376c42a919304fe0a2c82582b30d0a35a48c88d7304d2091c042850f038a041c08485cf05e20d8409e81f920be002423a850905f60cbc1e380c71c110d0617d80f50919003627d800c867b13f4006433589fe0032197c50100190c761f0800c861b0f8c006430b8a3e0032183c5190019048e091800c85ff11bc00642fd88e2003217dc469001905d6339800c80bb05d402e42f58cc61c7a109c03304250bce00387d4819f0b4447b80a7019e0b4406f88f6819f0b4447b81d105e6175c19980bb019e0b4447b8c851c86324c18f902923260bcc2ee82d111ee32142eb80970dd6438c5a942f385a223dc6428c931c86029c0e8831f0e950bc628185090a1a003467c919285df0b4447b42ed806a107c0e842eba2fa0022174c657009e31e2173c5b5127a1a2a172c72705bf07e415782d285b3089c0fc42d3859206bc00442d18b36002213bc1ef0a1a44a455b82770bba3d5c01a42cf89b6473a113c007044d075e0eb816903350b36019813a858f12ec62a42c5853e055a160c2e304090af60e881571a36324a15dc2e30fd506b645c81ad17950aa60fc81af00e50a9e64280a084fb2d142f48574844f00cc0b941b785c604ea090c1851cfa05ba078c0331551039628184e90ded03361fe822700e203c4721807b0a56276406680e50e0606dc2f4814d063a04840064227a0ee03c4721822704fa08041028e7d023109f60789077069e0b8c153422781e21f2413e90771c86089c15482e323250aa601a800d0dee116c832427da0ee03c400481f50402046401a837304fa0034113c4630246089a153c69703a214346b141db86463a220e5c7d70d0900d601a81cb00660b8c88380070131007600e81da811300740444057803a015a14fc01d12cd003e00e800e80db00740364009803a0022041c01d0105008600e8020849f007412741ff803a07fa104c01d0411013e00e804e815700740554299803a236a14ac01d11f90a4e00e85ec851f00742724283803a10ca05dc01d017509e600e875884ef00742ca4275803a2bba137c01d0d8d09a600e8b6884cb00742ac4263803a17e2130c01d0951097600e88e484b300742aa4147803a051a12bc01d0949025600e8094836700740d94251803a2f72125c01d15c9091600e86a2847f007457d4239803a2b12118c01d1a4508ae00e882a843300744554217803a2162109c01d05e9083e00e8b70841b00745e1420b803a2afa103c01d1761081600e8aa28403007458d41fd803a2cba0fdc01d167907e600e8a4683ef00745a341f5803a2bb20f7c01d16c907b600e8b5683d3007445e41e3803a23ea0ecc01d1241075e00e88c683a3007451141cb803a2cb20e0c01d134906a600e89f2833f007450d419d803a282a0cdc01d13b9063e00e8bf4831b0074570418b803a2ae20c2c01d12c105ce00e897882e300744fd416f803a26420abc01d1385054e00e894082a300744aa413b803a25ba09ac01d121d049e00e8902821f00745cd4075a136413c5838684806b00740178035190a301a01ac605152100be00e810f006a2b7c50c8099001206bc01780751266195c63f800d08be2f0400e87cb0f8a1da46bc8fa7173101d600e89330562195c5f986770f8a1cb4164864310e601d2017c02f003a2fcc08780990cae00d456f81271cfa2f02017c01d021e00bc04c4127803a00d409a810f0132195c56f91551896140c8f0879a806b0014019803480b700740fe8008806b007402d8bf3136a02640938779006a430a093c65723621d2a02dc01d00b6007409385230172190c00e8c82824f00741578657024e286433b872d088602cc16481af0011049e00e812700b7016c04c4127803a148c3098bc10cae0b944da91550632444c4318c06821f007402dc007006626d201ac01d000e0a84082829b023a00240d7810f006a195c09383810d12016a093c01d000e0a84082829b023a00240d7810f006a12e41ba819f0f3a) (ReplayFast.packedGroup 6 0x3f74073812301c9039e02e864b228202c4008804d0236002432987cb0dba45f43b487330fae05dc073862720ee194c11885b9192a041c84941778f9227647ce8c4108aa06f41b240e7855a27b46498d450d2d016e00282ee809b0044073401388c23d6476640118022450400480b109ae0132008d14100ba029402d801100260024329801b00ae05b61918c9282c3179c05d41558ca6115436e87150e3a1f240a4c37706ca1ad41fd401ba0520d3a009c123014a039410f801b062a16fc19a82fd0025006e091821f01ca0afc009c01b02ee2e82008c0b10292048c008864b066a0f9c00981548023048c653801102ab01dc61b41498292015c16c4149806a0024058816d02360f3c32986dd0f9634bc38a8747221e09246f2411b80ba02c408d80070589016e05885d100b504f60ce843f033d046e058810b8066054a07ec549054503be2638f8a81cb0bfc1868334818b048c07a8335043e16b418680c48163046c05840d78ea6116c1068b83023102c6058817f029602c407282b701ad0396058831504b6421406bc057019d02c60588123014a035c189825f1f55035e058812301ae097c1848f2e81af048c18a864b01ae0032058c0090ca602c407280ef046a1b1418986490632029c1a3818f0bba1a1a077c67501de00d407380e50162063c0f783cf0a1200242a68653021618ac1568cef06221ccc18c87dd1b45039607380b10012039401a85e101fa07b41e7806e81fb00d4004854d0ca614244ac80fd03ee41dc0fd8455027a08744fe413d8a120c4c18a8319055a0b7207ec9590c0a116c13b87d70f461ed440585b481cb002405886530ba608d4362831300420adc18c8329019e1a1c78c40b18012041c05380b1031e03f401981c10536039c0f680e5006a174c11a851104d60ca46ca833a81cb153427785e1079e08c48b180e481fb029c058818f001203f406780070b3a070207ecf190163029c08380090ca602c406780fd006a153407380350a120abc08589590bc224dc4c687d703ee1dec83b911903f5042e0f783cf02161db422a820d20ee043a07ec509020e04f40048653063217a2058c0a7020e0e9c0248509006a05243eb877b2232476c07e80b0829314244078937000a07f209ec7871dc60f1c2ee8f8f0c8103f61e78641156a43a410380e5a0ee15d206dc2fb0616003206bc1630625034617181f4816307dc83b81fa8157114c23f408d820e0cf2027cff3009e3d82020c375001100f60828156805322440208007005200f465d82d10505020e10e8021225d010e18382b8808300a401e8005112200cc05581e8807b02cc6a08181007a150c0a4804121ca1f32020c0b31a82060401e854300fe025c206803106dd00f60598181228d00a60598028806f15340b2859b032d0006004859b000100be17188f6800300046e38007005e1de413f402f8002113a00ac521017d00060008041006e005426d817b005e058407e402f82f639c200ac00106fa1122000c015007a010c0f8866308c200bc00387bf0002127c86b40438cea11840f8908307060384375861111d100f600a803d036a00bc00381f1085e0da490690ad0012390c84189c716f22a7401a8043014e08a409e4043953a00d44bb8241066a15340038229115e059200ac03d005e001c0f8836907fe11140048e43153a00d42a68015241a42b429080bf008605943e586dd0f8a1ccc04180e50162116c046805f192502c649281188107020c157869508b6093c103404383e200bc00a920d215a0ffc0048a9d006a15341bd8369190a2d6c11e804300362bac31f88e70341010e0f8802f16b60ffc54e8c85000e0a8401a8445085e0da4060883b1f9a12e418c80b104ae0ab4004854d1c86059433581fe802b07c41bd802f002a07544ae401587fe00540688504802b07c4331802f06f600545a1861508c2001c64284d302f23f3410a910b0089005600a895c807b00bc0f880db00260df406b8703007a462487986b70246306a01ec02f01b61c0c01e80d703e22a7402186f90171010e06d803703e200bc88f9077241a2a7401a87030086001c0aa863d0c8e15ec30a821a81b700bc00381f1048e07542f280db0c7218fc1428357153a00d4077823b223e15bc0aace430012153415e82af13da0a7a06dd07703e200bc12381d5000e483414280db06b615ea06dc5f70c22462481b80db01a2435c0aa800b15262dea142c3830036102c5154247848e41dc906424783e215fc3089185012d08a62a681650db60aa43838a20805f002432981f1085e0da42d1802f048e05cc14282291bc2054c67981b903d10a16017852a848f04ec004865306d20ffc2228a9d038200d42958323048e068c5688795209e203c6d185030249091e0e086bf1d160482101c6fd006900be642800504aa00241b48c8502ca153406f802e83e322940ae41c583e6162c5db418381ea121a0aec0bb0b16002209ec33502ba02fa09cc3c7153a02ea098c373001101b6023831900be32dc649404780be324c067806d0262011c09c82b9232640a4051874a8273033c098804f03f2017c649842f19e236dc07c4047885e055c7f98445001207e4027807906e632f43af86e9027a04e40598107038a0dfc0c18046838b041c63480a92326043428981d106523b82098c05f1eb6324a082c10505d901b60b385430012)))) (q (q (ReplayFast.packedGroup 6 0x2060538047822e00d414985e10102004c004854d0ca6022400380cf1c961f143e5806f0f321c3482783c70a060b9c023864b01ae02fa044c0090a9a194c36d87c50e1a413c04480cf0b3a06da040c293001200d42a686530162090c17b86db0f8a1f2c33b870d0d3e413c84a86e90bc216d4037821d0112033c15d859d0102011c05a82c90362069c04f83190626041c13d8e5f18c60cc404582170522023c307409f8ca61d2a044c2b705cd0206171814480d30bec006401d8086045c01a8675001200a405b80a70026474c15c8503060e022468e876500d20072021c01b008501ce7c5806b800e03c2034d09b18c1010e04080690085013e15782c30cae0b8c3e5819b047e425466140438012003c0098043009e0342028c62902c9013e15782e30586066c11f8145035e01aa021c081009e002400786570586004c0148043013e01cc0fd82df055e115439286950826153405d80510069027e04f80331976054a04fc2af001206bc014801300d60b2409387290cda1e84129404f8102003c009809f0012013c05181a9035e0dcc05040a386ee028c0d782630da20672051c377014101ae1bb82c91eca1cac38e806a8143037c101404f8586195c02782e500e5027e33a80e30101013622a804d20bd0206168800f0026097416186570f9642540724079863a1042036c65705861f2c84a8013055e0b8c11f82d2809f07ec05a81e2808f18a415682e6801f011c007809f0421011e00786bf001e002400981a3000e168c130400f808e01e40098f8b1fe6055c00785dd009e0144004806d0542436c30f85d5085e0c9c0fc406d9f1601b4004405186be0d62027c5dd01760ccc2e78709009e02ea007c013168a1f14827800f06321a0a007c079008e004c5a287c5209e0144340911300263e2c007806d84aa0dd41014051808e004c5a280790e960c64036866318660d7c54e906100a101b605d804700f2444c027c0b90011011e027807900263e2c7f98157168a1b7439f80470d2e01b426381010a5901b65a286db0d3e1f14827816711ee14a42848081014601b467981f881030a04341406d814603e2023c013168a1b6c34f88f70f961da4027816700f23e2c014804318ba01b425c8503008e151418c867f085e30ba036c029168a1f1482787cb0ed23e2c68e8937006a040c07c404f91ee01e40098b450f8a413c040802900da013c2818103126e00d2040c69700262d1436e873f11ee037400980ee80f3004c5a28c9300be140c7c5804598ae2542009c4d308c2004c1b484848027028400380810daa057433180090b36118407480350c76004c36c83391eb202cc7ee80af0d6e1774072824b196a1c92009c0a1000e118404086d502ba198c33880450012166c83b8079002623dc0f78197033e42041a8806300023af41df8ebe80271b540ae85f70dd6004a074c0a1000e020436a80090b3603f40cf815702220b8c074819a82231b5404080090b36067c050800702ae11842428001020a0a7a07ec0a1000e1b54004859b08c2046c36c84850166000408888f7020a41dc07e411b8daa002404080a1000e00dc83b80a101fa03a615086d502ba004c17a80a1000e02040f28443072a03a410d40fd8daa00242a680a1000e194c0b281af01cd028636a84c9006a00242d1808102a6118436c848501660da40888e8b02a1020636a80811b8e0a9c6428339037614aa040c6d502ba118408d80810db2121419c91cf0aae03040df81d501fa1e9410a829d0bfd020636a8007019e0024050829b055e020439682c90346086c1108342823702cc36c41058baa326a080c697087e23da07fc15719e63fca07ec5d9046643ec13684050b95039e649816d119a017a072c009032e41cc47b40e19cca139c73640db929a0b8c4b440259f463e842738f5e8023002447b87c5209e3bfc05d8047019e055c00881050aa600440e880590e7a11cc1f6803302a2464467b8c8b004a041c10e85dd1926173406a83c702a9023606781570f961da436d87050f8a45a406d8009008e004406f81d1006a08e482090cf06060f1c04640db80120c6406d8c93005201ac889825481b7017c18f801103a103565a287c5209e03545c18034810b041c091808481ab2d143e29169003607448a4810701aa0c6c22888cd001903567c58b450f8a45a400d81d12292041c825821d0f961da436d8707209e35a46b685dd0176154c2e68009078e0522062c00711c102e62c6815080bb001c166401b80360292026c6dd0e6603f200dc0e10036035439a401b8162017406d80110172173c070804d0012194c062823100360d3c18c845b0b72041c5d0831102ce192c2d6816d01ca3c62062c0b100ba036c00880b90b9e038402680090ca6048c0628ba102ce2764072c34f0a1a1fb4298904d087a065206dc0e50246036a072d14100ba004402680b10172173c83b800904b2194c36e873f13b2257c86640e18022013405880b9001219d40ae8553228202942e780e501ce047c18c810101fe038431d845105f609f4170822f098e0942080c0b1002202e4073811f063201748a080a50b9e013400486530036031413240e781ca02c400880b900ba45040ae804d0012194c33a810101ce031411886dd0e660d3c51d81072265039e33a80e502ba04040588011017202942e7804d04c9039605880110172) (q (ReplayFast.packedGroup 6 0x33d41e38014808b010c1b98203035e03fa021c00d002607dc42881ec80833214085800d190a004c00e81570cae003c57f402d8d2e39f40e84027802603d418e8521063a0492010c033001a004c0a8816f038209d432b8850803b09cc006400f833a14340b8400d8012166c019800f001a007465d800f0042009c016820f168a42dc2f18574804f00b400e8041216e009a020c00d001e32ec00e402d803a0034007911f0082009c65d84c700120dd4010800f001a32148648a79123e06bc215802c808300340078c850086447c0108009168a3e2c0d4812703161f2c33b90950e321cf4182802d806a0d7c0ae4027801a003c0048375190a447c010832d07ee0a3c0c3822f005a06bc0d2845708b208ac0ee872f0425007600e800f001a32140108aa9001209540208186803b0084007800d190a0724014808b02a10036006801b003a063c08786550dba1c74013820d113202cc39a8282804f00340448042801b003401088f68023195473e400d831a043c0089081003a063c32a87c521363a0c36e871d0d3a1f5c33b873d04ba226410682fb00190046008800f004e002e00580b6804f063404a810f0caa00740c7801105660c9406c8c4b00ce041c02c4021800a003a00ec011004e23dc007810f0012007405c90810042063405280490ba2065c47f8034804302e410688f7056201f48e984bd0411007601388f700ae009c47b800f021e00740c682b1001242040108175060e02dc1ba80bf032e12e48d44021801e043c00e818d004e1154010850305710086840810d005213b43be807d212a474c07240118312003c08781ef0042474c0c786550dba1c740048427041a003c003810f11ee004401091d3031e174c32a869d0fae19dc39e82af009a0bec0068089031900368c89071020e140c0064021821e19540f786dd0e3a19dc396800f004e23dc1b88021031a00240cb81870b6600a406b40218036010c84080ab041900460f7810f006a002483c8011033e065c0d582f28023003c00281ef006a043c00490790caa1b6c38281470dba1c7400788f7035a474c06b8fd6801f013c14980210022003c0a282c3047e01140cd88b700da0462022c00f0042195c02386770e7a174c0408205010633da010c2e3001f01cc008800f1fe6001c459400f801e0174649400f8022013c022805f0042003c0198007116e05ba010c655008a19dc39e8007008e00cc03d8185225e279c010904b0bba02ec113821d0aa644ac2e68009050e054a02fc045000e1954023804f00be19dc39e803300f6061489789e7209645242ee80bb043a04bc89581b310a9017e0598735008b1954008805f0a060112023c03500d601a42f0808500e201ec008804f047e011c02188b70231021603480070b5204ea038c09f001101a6034806b80d63e72034c0350bc219544b9401782de001c1a740118036004416180171f39016618e85d1066a191c6e84017809e004400b8069055e01ec171865703fa066c335803500b207d4010c02102c21d2a02cc65700b20e243a5873d0e0e17742f38a95017608742a985cd00120f1c1bb91ac80d301ec02780170022195c03481fd00b21d2c39e85dd0bc2179c54a803522e202ea034c2e30021005e16080118022006c06281d0802300440038017059900863e2874b22d217742f0802119ed019e2e8831d0aa609c42e585dd043a16aa00bc01100d20bdc195807b009e089c03380070066276c55481a300120ddc00b85d30405019e003806680d30bdc008832b00f6013c003806900cf06cc1558d7f00ce21540838167237101a6027800700e24354033810713ae0534165880c804300d410e91d08023033c649804f11ee2d143e291692096087434e87d706363e2c17b826900d245546458503004200442e887c880d3324c027869711ee2d1406c80c701aa07e2027c087168a013c04680e90d2e1a743e287d722d2038c00d81d11942464c06c880f010a01a2071cb4500be140c407408d810e3e7402780e3010e2d1407480ef03a20c7c04681f9088a074418f91550a06343c02f408d919a0232077c0cf008616648c940e985c6013e00480871926013c10280e3168a1a743e287d722d201ec2958a95043a03a40b291e7040503a600481a3035e477c0cd404f810e324c04080090036013a045c2550115038e02080871f3901a62818068819706ac2c68e090272080a043c007006604ec55483230caa038c0a9808702e6016439e874b0bba032c45980e9030a010c13740e98caa35cc67b8035043a173c2e483c71f9e0022065c0070036276c065818503d6041c6254087800e00cc0718aa90caa03a400d81850196276c00380871896041c8bb40e9800e00cc09d80e302a62aa432a83231166455433b85030e7a03a48fe818481d30acc6258ba718fe041c084803481c7001c0198aa90caa04ec19180810bae06ec0c28009002e038c459915500ce31fc281810705fe0032071c071019605340838066802f001c0dd8017038619540b9805906ee1cf43a58cf70bba08742e382030346276c25140ab816a02aa06fd0ff234903768588d38817f0bec00684b5017d003e023800e81af063c263810e81a325dc19a40b980ae23da058c1ed04b241aa057c13120ad029e16081d0814719d401990e312ae0c82047c51303e5022e32b907a81130204194833f02f2) (ReplayFast.packedGroup 6 0x30c2328396804f0034010843100020084040800f03ea0034009811904020f4c21c802d1d1100860048001001a004c08c86530042006c10280271cfa0802013c049004300040cd8009001e07d432987eb0042001c09d828903fa0dcc06540218012000400781f50042066c6498009035e003400087eb001e07d432986fb043a011c00480010ca61f1484d800d0026046432580f52052144c02c90ed14750086000800d0026046432984410401003e01080090ca600040068013006a003c013811907a60142013c04305c60102007c001001a03d40138081001e1afc03081910421003e000800d006a002432980130d3a1dcc007803d069e13043f6403d807a00d40008041001e0aec0068001004e020407a8035007a0084004801303ae05a408c83d30a1a30546a589ec808300d401e800d0012194c00080130d2e3fcc64991930982209a013c0350082009c02180cf00a5010e01e801c804f003401a802680830b0c0008035001201ec0204035807a000401a8081001a004c027839700861bbc001c0030029016600486530002003400981190fd639d4102404f801a00641674043888a003426d9180806b00f400e80090086003426d8339007a000400982cf069e011401a855b072e000c00a823702260f1c18e845b0a261c6a01ac1af001a194c0238035001a004c000834f09b603d4289912d04fe175422290eb09ea36a2021c001058900f601e804300934734006404380360034021804f009206e4029c021000200340098c932326074434b82691942143426087d70fb21cdc3a48d4b20910126021804f001a0124013404f801a130c0674049801a004c11884e30086012400d802d0042000408a80ed0656403a024c5d10ce21b2417740438036015c024800105860034009834f002a0b1402189d880930124240800c8093000402b80490586003401a804f019a0b44149404f8012006c161804f002901463e587490935013e329831f009e1bcc0068013205205c2027c001001a03d464a8369049a0a7a024c05700360004102800d00260464100803d0336010e03d800905620504024815c807b000400d80210bb201ec1958d9d012d0086021801b0012194c006803d009a033c8e68020809b00340008033003600243298013000e0ad44b281851cfa070201ec00d0086000400d807b0026002416180570079012632982230bd2019c01a4043801a007400480010716000c00a8081058a011402180f5035e004c1a786530f96425402389d90a1a01244f682c90a9a02cc01a8183004e12e466a87c880930024329801d008a1f2c314862b1261011e32987cb212a136c6ee848501660da402882c8808b0004004865301cd010e0068013000200741a7851308b60e2c001801501020b1400482bb055e06bc32986db0f961c6c3cc85b9026e417c3369095078e177401a8549059217340998300800700340098001003a0d3c17b807b0086000c3cb82ba8087000417b832b00f60034009801d069e002402084db0086140c05481590925010e000807b05d6072a020c00d0026000401ec34f0ca6440c4ec401d801a004c0008033000e429c0698965030a09e400e80f5030638c425c829910f6070201bc063153a30cc1e3821d071a4272016c00100f50076006801302de1e5c0f440158002029a007c00113b1000e22d81d11fe6144c1334001801a1de400e800d0026003c00180012326081c32b80d88003000c0068013001e08c4000801d002a195c73d40158d2e04042608e3480070034009800f0462000c000801d031a07441ee820b087e1304296873f0dd9003e0018001003a003400a8041001e009c01a803d055e00b41b48037001100b600680270cae19dc396803501ea03cc05982c9018203441e3800900de06bc08e400f8082007400a800d01ea0004223825919ca0ba4016800e8083003407a8c9506d2007400a80010082002401b8027006901060068467002b002400e80cf0cae000400a82590b36003a00ac1750af20032001c0890005003e0068013041a21440c740038002000c32b805a8007000400182510011000e001863f003a0004196869d0fae002400791a52252214418c813d087e0c3c03e8219032e08740f0809b20b5003e000800d00260b441064003800602cc0214003803a00040ae80091c86003c0068675151601041b4837d006e00d42a980030029010e00e8e43000219dc39680090b360392020c7c5001a004c24580f308a2192c1188074801f007472180090002006c00782590082000400e8e43003600340098043005a0832021c69d0fae46942868142801f1a743eb800d002609140b8819d001e14c445a91a4805b00747218001008a00b40214045803a390c004819d008302c40ec402d803a390c0068013008200b4428813480830034009885102e100b600e8e43015d00562f28fdd0125000600a815d005a1754384800d020a10bc004835f0bba0a84020801d190a390c3938045035e447c15782c901663f340bc8a8b02c6056c0af80fb0152014c0cc800109d50116006801323261e2434b402d801a007400a80091c862d6c2d1800d002604840e04021801a004c0169192802b0074010815d06be0a8488f8035003a321472180090082011421783b50c3e177400a82a9014100562a6800d002610e434b820703b206bc17c806301ea))) (q (ReplayFast.packedGroup 6 0x4e000800d0036004433784b900262f9c5f6847b08261d92007c0150b36003a00ac001214a006c00e400f801a006c007801f17c5003e000866f097217d4007400b8002005c852800f001600641ba80210002001c008866f0972249c5db80151f5100860008019001e429400d801d003f004421f8657058d0066000800f214a007c00d80190039007e0008009002e002c00790a516de0ed4010400b802e002400d800b003e008e5c9858b17190086000850d0cde12e48d08d36803f0004852801b003a003c00cc001087e004432b866f09723152005c001001e005c852801b000e19bc25c800b003224b473f890c8033006c00c801d8b2207ca00cc001002219bc25c80191a71002e000800b002219bc25c82af2351002e000800f0016106400b90a50036001c008866f0972001400e88d3017a1d943b88563121a161c483401d8002012c00840198e3a1bb2007c001001a00242ba8013214a19bc25c800e802f00042a8800a802b114c00b8764801f22dc1fb83751751002e0008033214a003c00d800a801f00cc004801b001e26042c5897e801f00540198007001e00043b28453002a19bc25c80178ee2413c28680de802b000401980091122006c008866f0972267c009857508a611ec3b284131339003e00080110cde12e400740138052001c00880090aea02d448f400f9a723ea41ba88ba801704a44c4400782fa009c005800d088e004c1a1800b007600340e980270066005414b80071ac20004337800501d6071c5928033025a090c00780651d860b6c74a401580020d0c00981d3001600ec8528005006604b4004832d21420a6c1cd81e7039a005c00a80211ca900561d887911dd9004e0098015004e002c03f8343053604b4019800906fe111c1968018802b00041a18013053619bc07b88bf029d004e000800b067e19bc00a8031002500560138343002a0a9200cc29712e2001c00c4015804e002c0068447067e0054004837f00021ebc852800d21420784096866f065a0dbc075801d076a0ef47018e331c2238a4015816b049239148238dde803b00441968019003a37fc7178e591c4600ac294816b098a06bc21d401d803a008c00f8eb8803b0eac112839b1f31006672a8f9b1e663ef200ac077007217ba005c0010f5e0cfc0ad814b003a19bc81a80f71122009c22790a11fb6002400581df003234b40cc8014803b05d404b84070679002e000866f067e40d407b815b02964284852839b1122009c22787af0016101420386bb012e023c0e785eb0ada1a9a005c0010cde0cfc81a80f702b6052c00590a1214a0e6c013815f1122113c3d781e1068604b41968d551366103c35d802d001e0094256801c805b00b40958e1f07561b3a016c3b7073e396c2738e188017002c1a182a5004f000404e8c3b02be000461d817d190a009c33780fb019201dc0ad88c4804f000461d85510cde22fc009c0f705ad00460008013000a00b48509099002207cc2c88a62802300040028011005a42648508027148a16445204027800200144488697004e4284004866f097200bc52a8e7f150d00be0008891000a1a5c21c8001000a224434b80272142002433784b90a1a1acc29680dd14a100b60198001000a2534850858b129d009e0088005001204fc53340118002001400890a10f8d004601380050022447c0164027800200442c98c3b000a009c2db802d805a2a02013c6790d96015401340118002428400880050012293c0008011002600140178369007a175452e88d114fa0e3c01a800108a6195433784b9000a143479e851d0ee61d2404c87670ef61e3c01b847a807b000400880130cde12e4002800d0d2e297454085f514f900de29684d5085e01e2017c001000a00d40008011002619bc25c800514ba39fc53e4011800200b42a88001000a224434b802d214200bc2ea80a50026001401b85a30022250a01bc9490b1a07ca017c001005a1754002802f006b224434b402f8002002400280131492194c33784b9032500b600080050b16166c8508a86804f00044d9816302b605d437f875a80430e8c72e401787860ed41d48e50802b005400b801d077a038470e401da04e139c7c1401787860ed40954015802a0f0c1da8e58802b39b41de902c801322940004007887e1342002c001214a0024002800d000e00540518017089e44342244017802a005c00d839b0de9006e850800080130014004832a802f002400280070b1100564fa800080274294000400f9c7a0b6c708400d91220002004c001056e421439a803f0cea15bc05689b2800719bc000c01b0006003c000800d00260024010801703ee0a5435740098012168c0008003003a00242d1800f004e05cc0038014804f013400480010ca600340098441069d005e00485a30ca6000400680130042110400b40218012168c0008003003b070400389d880370c8c0104015801e00043e440038006006c00e801b008a000400d800f002a002401381af0f920aec1b98203006e0572013c00101020b1200ac015001200842cd802e802b003400080030102003c00386bf13a2034c86e40038006013400e4003801e003400a84cb0006011200ac0cf0007003c00080090ca600340098057069e0aec001801509b639d407a80c28043008400080090ca600340098119001e07d401380810882080400e800309b6) (q (ReplayFast.packedGroup 4 0x2a008c003097200445fc843f03b5004600184b9000a0dd435682e3005d003e00184b9001e004400a801706ea1ab2008c50d0bea0e3c7408020801f00a42c5801e8013001c00d80030002003400484b9001e009c00880130052007c2a58375055e160a009c50d21820dd401180170baa0e3c79e87230fba4694052802a8023000c25c80050d2e007400c850d071e3a02007c003000e003c1ba8001003612e48608128801f001c00d80030002003425c800505c61a5c53e8a5d071e1434005cdf913323cf2003c00300020034004800703c215d4012800b004a00140078a4922fe37e2007c2e30049001e0018013000612e4002800f000e00045198010801f003c01240078066001a00ac015087e00a2017c697087e2a1a016c02705c62972008c011004d008e012837506e2008a003c00701b500ae0039164800313640004029800e2c5a013c0070231009600381448047001c5744021800e2c8200fc007162900760038a308033001c5174017800e2c7200ac007164d004e26e8000802300cc3b1400f806612da005c2e30121001e0008009001a004432b866f0972002c0b380070aea3d340048017000e006c01140078002005c852801b001e0714000800f0016059c00b8007002219bc25c845300261434297878d0ece34e47d48375124d) (ReplayFast.packedGroup 1 0x6006c0008007000a04a40164007801a0024003801b000a003c116800f000612e42868011071e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39558 : (runProg 6 (evenMask 217) (s39558,get4 s39558 0) p39558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h52 h54 h63 h64 h76 h79 h94 h100 h103 h110 h114 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u12 := (R u76 Z546 76)
  have u15 := (R u79 Z705 79)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39558 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4199,Z7771,(R u1 Z4 1)⟩,⟨(R u52 Z986 52),Z5288,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1954,(R Z5860 u114 114),Z1954,Z1954⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6725,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4625 u114 114),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u7 Z1148 7),(R Z5405 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u46 46),Z6090,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6893,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5017,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5619 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2347,Z6294,Z2347,Z2347⟩,⟨Z3501,Z7060,Z3501,Z3501⟩⟩,⟨⟨Z800,Z5152,Z800,Z800⟩,⟨(R Z1760 u100 100),Z5769,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2663 u116 116),Z6498,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3739,Z7371,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4283,Z7798,(R u1 Z37 1)⟩,⟨Z1027,Z5336,Z1027,Z1027⟩,⟨(R u7 Z1987 7),Z5972,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6781,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4695,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1226,Z5518,Z1226,Z1226⟩,⟨Z2220,Z6136,Z2220,Z2220⟩,⟨Z3341,Z6925,Z3341,Z3341⟩⟩,⟨⟨Z632,Z5040,Z632,Z632⟩,⟨(R u27 Z1558 27),(R Z5640 u114 114),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6340,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3548,Z7139,Z3548,Z3548⟩⟩,⟨⟨Z859,Z5174,Z859,Z859⟩,⟨(R u36 Z1820 36),Z5791,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 Z2681 52),Z6578,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3801,Z7474,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4411,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5368,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u36 Z2048 36),Z6008,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2958 121),Z6817,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4929,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1282 u91 91),Z5559,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u36 Z2247 36),Z6182,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3412,Z6965,Z3412,Z3412⟩⟩,⟨⟨Z680,Z5071,Z680,Z680⟩,⟨(R (R Z1656 u94 94) u128 128),Z5718,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6392,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3615,Z7258,Z3615,Z3615⟩⟩,⟨⟨Z904,Z5204,Z904,Z904⟩,⟨(R u36 Z1836 36),Z5812,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2761,Z6620,Z2761,Z2761⟩,⟨Z3866,Z7553,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z265,(R Z4531 u114 114),Z265,Z265⟩,⟨Z1114,Z5386,Z1114,Z1114⟩,⟨(R u121 Z2112 121),Z6048,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),Z6866,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u27 Z509 27),(R Z4973 u114 114),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u27 Z1358 27),Z5584,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2289 u100 100),Z6232,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3452,Z7006,Z3452,Z3452⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5113,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1701 65),Z5745,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2576 52),Z6438,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3689,Z7304,Z3689,Z3689⟩⟩,⟨⟨Z970,Z5263,Z970,Z970⟩,⟨Z1905,Z5835,Z1905,Z1905⟩,⟨(R u63 Z2827 63),Z6672,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4051,Z7637,Z4051,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4231 u114 114),Z7776,(R u1 Z16 1)⟩,⟨(R u52 (R u28 Z990 28) 52),Z5294,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1962,Z5886,Z1962,Z1962⟩,⟨(R u52 Z2885 52),Z6733,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z335 7),Z4635,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1195,Z5410,Z1195,Z1195⟩,⟨Z2186,Z6102,Z2186,Z2186⟩,⟨Z3317,Z6897,Z3317,Z3317⟩⟩,⟨⟨Z605,Z5024,Z605,Z605⟩,⟨Z1484,Z5623,Z1484,Z1484⟩,⟨(R u63 Z2404 63),Z6306,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3521,Z7071,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),(R Z5159 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5774 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u52 Z2668 52),Z6508,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3757,Z7405,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4303,Z7804,(R u1 Z41 1)⟩,⟨Z1046,Z5343,Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z5982,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z6788,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4715,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1233 u72 72) u87 87),Z5538,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨Z2232,Z6148,Z2232,Z2232⟩,⟨Z3355,Z6929,Z3355,Z3355⟩⟩,⟨⟨Z644,(R Z5045 u114 114),Z644,Z644⟩,⟨(R u79 Z1582 79),Z5645,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2463,Z6356,Z2463,Z2463⟩,⟨Z3568,Z7158,Z3568,Z3568⟩⟩,⟨⟨Z875,(R Z5179 u114 114),Z875,Z875⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z5796 u114 114),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z6588,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩,⟨Z3808,Z7493,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4435,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z5373,Z1082,Z1082⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6018,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z2962 121),Z6849,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4942,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1313 u30 30),Z5567,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2254,Z6192,Z2254,Z2254⟩,⟨Z3418,Z6975,Z3418,Z3418⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5079,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),Z5725,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6414,Z2507,Z2507⟩,⟨Z3642,Z7265,Z3642,Z3642⟩⟩,⟨⟨(R Z913 u114 114),(R Z5229 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1873,Z5819,Z1873,Z1873⟩,⟨Z2769,Z6634,Z2769,Z2769⟩,⟨Z3875,Z7585,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z270,Z4547,Z270,Z270⟩,⟨(R Z1124 u94 94),(R Z5391 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2121 121),Z6060,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u52 (R u28 Z3091 28) 52),Z6873,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩⟩,⟨⟨(R u76 Z574 76),Z4983,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 (R u27 Z1399 27) 28),(R Z5602 u114 114),(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2313,Z6244,Z2313,Z2313⟩,⟨Z3458,Z7013,Z3458,Z3458⟩⟩,⟨⟨Z774,(R Z5121 u114 114),Z774,Z774⟩,⟨Z1712,Z5754,Z1712,Z1712⟩,⟨(R u52 Z2620 52),Z6452,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3710,Z7335,Z3710,Z3710⟩⟩,⟨⟨(R u52 Z974 52),Z5270,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5841 u114 114),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2831,Z6688,Z2831,Z2831⟩,⟨(R Z4099 u114 114),Z7656,(R Z4099 u114 114),(R Z4099 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4243,Z7781,(R u65 Z22 65)⟩,⟨Z1008,(R Z5300 u114 114),Z1008,Z1008⟩,⟨(R Z1971 u110 110),Z5942,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2907,Z6759,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z339 7),Z4655,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1203,Z5510,Z1203,Z1203⟩,⟨Z2193,Z6112,Z2193,Z2193⟩,⟨Z3321,Z6908,Z3321,Z3321⟩⟩,⟨⟨(R Z620 u15 15),Z5029,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1496 u94 94),Z5629,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2412,Z6318,Z2412,Z2412⟩,⟨Z3528,Z7076,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z843 65),Z5163,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1777,Z5779,Z1777,Z1777⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6521,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,⟨Z3762,Z7453,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4371,Z7818,(R u65 Z62 65)⟩,⟨Z1054,Z5347,Z1054,Z1054⟩,⟨Z2032,Z5994,Z2032,Z2032⟩,⟨(R u121 Z2950 121),Z6800,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z436,Z4907,Z436,Z436⟩,⟨(R u57 Z1242 57),Z5544,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,Z6160,Z2238,Z2238⟩,⟨Z3375,Z6939,Z3375,Z3375⟩⟩,⟨⟨Z654,Z5051,Z654,Z654⟩,⟨(R u28 Z1612 28),Z5708,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6370,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3583,Z7196,Z3583,Z3583⟩⟩,⟨⟨Z884,Z5185,Z884,Z884⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5800,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2735,Z6602,Z2735,Z2735⟩,⟨Z3830,Z7531,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4453,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5377,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2083,Z6029,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6856,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4946 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1339 u94 94),(R Z5573 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2271,Z6204,Z2271,Z2271⟩,⟨Z3427,Z6979,Z3427,Z3427⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5084,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u1 Z1678 1),Z5729,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2521 57),Z6422,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3661,Z7280,Z3661,Z3661⟩⟩,⟨⟨(R u27 Z919 27),Z5238,(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1885,(R Z5824 u114 114),Z1885,Z1885⟩,⟨(R u126 Z2806 126),Z6644,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3879,Z7605,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z293,Z4571,Z293,Z293⟩,⟨(R u7 Z1132 7),Z5395,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z6072,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6884,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z581 76),Z5003,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1409 28),Z5609,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6260,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3472,Z7021,Z3472,Z3472⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),Z5138,(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨(R u36 Z1723 36),Z5759,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2655,Z6466,Z2655,Z2655⟩,⟨Z3716,Z7340,Z3716,Z3716⟩⟩,⟨⟨(R u28 Z978 28),Z5274,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1931,Z5847,Z1931,Z1931⟩,⟨(R u63 Z2839 63),Z6708,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4123,Z7673,Z4123,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4263,Z7786,(R u65 Z33 65)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5308,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z1976 u110 110),Z5962,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6772,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4675 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1208,Z5514,Z1208,Z1208⟩,⟨Z2207,Z6122,Z2207,Z2207⟩,⟨Z3325,Z6916,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z626 79),Z5033,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1553,Z5634,Z1553,Z1553⟩,⟨Z2428,Z6328,Z2428,Z2428⟩,⟨Z3534,Z7092,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),Z5168,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5784,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u52 Z2677 52),Z6570,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3778,Z7461,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4391,Z7829,(R u65 Z66 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5363,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u36 Z2041 36),Z6002,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2954 121),Z6809,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4914,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1270 121),Z5549,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z6174,Z2242,Z2242⟩,⟨Z3384,Z6951,Z3384,Z3384⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5064,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1640,Z5713,Z1640,Z1640⟩,⟨Z2487,Z6380,Z2487,Z2487⟩,⟨Z3594,Z7209,Z3594,Z3594⟩⟩,⟨⟨Z892,Z5198,Z892,Z892⟩,⟨(R u52 (R u36 Z1832 36) 52),(R Z5805 u114 114),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6610,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3839,Z7536,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4461,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1106,Z5382,Z1106,Z1106⟩,⟨(R u57 Z2093 57),Z6040,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6860,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z485,Z4966,Z485,Z485⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5578,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u76 Z2278 76),Z6212,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3445,Z7002,Z3445,Z3445⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5107,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1694 65),(R Z5738 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z6428,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3674,Z7299,Z3674,Z3674⟩⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5243,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1895,Z5829,Z1895,Z1895⟩,⟨(R u126 Z2818 126),Z6660,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3883,Z7618,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4595,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u7 Z1141 7),Z5400,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u46 46),Z6081,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3197 126),Z6888,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z590 76),Z5008,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1459,Z5613,Z1459,Z1459⟩,⟨(R Z2342 u110 110),Z6272,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3491,Z7026,Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5146,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1732,Z5764,Z1732,Z1732⟩,⟨Z2659,Z6476,Z2659,Z2659⟩,⟨Z3733,Z7364,Z3733,Z3733⟩⟩,⟨⟨Z982,Z5281,Z982,Z982⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5854 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6716,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,⟨Z4163,Z7723,Z4163,Z4163⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4203,Z7772,(R u1 Z5 1)⟩,⟨(R u28 Z987 28),Z5290,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1956,Z5864,Z1956,Z1956⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z6726,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4627 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R Z5406 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,Z6092,Z2177,Z2177⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6894,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5019,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5620,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2401,Z6296,Z2401,Z2401⟩,⟨Z3505,Z7061,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z803 76),Z5154,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5770,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2664 u116 116),Z6500,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3741,Z7372,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4291 u114 114),Z7799,(R u1 Z38 1)⟩,⟨Z1032,Z5338,Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z5974,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2935 57),Z6785,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4699,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1229 u72 72) u87 87),Z5519,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2222,Z6138,Z2222,Z2222⟩,⟨Z3351,Z6926,Z3351,Z3351⟩⟩,⟨⟨Z635,(R Z5042 u114 114),Z635,Z635⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z5641 u114 114),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2454,Z6348,Z2454,Z2454⟩,⟨Z3550,Z7142,Z3550,Z3550⟩⟩,⟨⟨Z864,Z5175,Z864,Z864⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5792,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 (R u36 Z2682 36) 52),Z6580,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩,⟨Z3803,Z7480,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4415,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,Z5369,Z1076,Z1076⟩,⟨Z2054,Z6010,Z2054,Z2054⟩,⟨(R u121 Z2959 121),Z6823,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z472,Z4932,Z472,Z472⟩,⟨Z1288,Z5562,Z1288,Z1288⟩,⟨Z2248,Z6184,Z2248,Z2248⟩,⟨Z3413,Z6966,Z3413,Z3413⟩⟩,⟨⟨Z683,Z5074,Z683,Z683⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5720,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6400,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3619,Z7259,Z3619,Z3619⟩⟩,⟨⟨Z907,Z5206,Z907,Z907⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5814,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2764,Z6626,Z2764,Z2764⟩,⟨Z3868,Z7557,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z267,Z4535,Z267,Z267⟩,⟨Z1118,Z5387,Z1118,Z1118⟩,⟨(R u121 Z2115 121),Z6052,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3058 121),Z6868,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z4975,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u28 (R u27 Z1395 27) 28),Z5598,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨Z2295,Z6234,Z2295,Z2295⟩,⟨Z3454,Z7010,Z3454,Z3454⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5117,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1703 65),Z5748,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2585 u54 54),Z6440,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3701,Z7314,Z3701,Z3701⟩⟩,⟨⟨Z971,Z5264,Z971,Z971⟩,⟨Z1914,(R Z5838 u114 114),Z1914,Z1914⟩,⟨Z2828,Z6674,Z2828,Z2828⟩,⟨Z4059,Z7652,Z4059,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4233,Z7777,(R u1 Z17 1)⟩,⟨Z997,Z5296,Z997,Z997⟩,⟨Z1963,Z5906,Z1963,Z1963⟩,⟨Z2888,Z6742,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z336 7),Z4639,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1196,Z5412,Z1196,Z1196⟩,⟨(R Z2187 u110 110),Z6104,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3318,Z6898,Z3318,Z3318⟩⟩,⟨⟨Z606,Z5025,Z606,Z606⟩,⟨Z1485,Z5625,Z1485,Z1485⟩,⟨Z2406,Z6308,Z2406,Z2406⟩,⟨Z3522,Z7073,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z828 1),Z5160,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1765,(R Z5775 u114 114),Z1765,Z1765⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6512,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,⟨Z3758,Z7417,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4305,Z7808,(R u1 Z42 1)⟩,⟨Z1047,Z5344,Z1047,Z1047⟩,⟨(R u7 Z1996 7),Z5984,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z6792,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4721,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1234 u72 72),Z5540,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2233,Z6150,Z2233,Z2233⟩,⟨Z3357,Z6931,Z3357,Z3357⟩⟩,⟨⟨(R Z650 u69 69),Z5047,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),Z5647,(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨Z2472,Z6360,Z2472,Z2472⟩,⟨Z3569,Z7160,Z3569,Z3569⟩⟩,⟨⟨Z877,(R Z5180 u114 114),Z877,Z877⟩,⟨(R u36 Z1825 36),Z5797,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z6589,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩,⟨Z3809,Z7495,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4439,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,Z5374,Z1088,Z1088⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6020,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z2963 121),Z6850,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z478 76),Z4943,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1322,Z5568,Z1322,Z1322⟩,⟨(R u36 Z2256 36),Z6198,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3422,Z6976,Z3422,Z3422⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5080,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1668 1),(R Z5726 u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2509 57),Z6416,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z7268,Z3644,Z3644⟩⟩,⟨⟨(R Z914 u114 114),Z5231,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1876,Z5820,Z1876,Z1876⟩,⟨Z2770,Z6636,Z2770,Z2770⟩,⟨Z3876,Z7597,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z290,Z4555,Z290,Z290⟩,⟨(R Z1126 u94 94),Z5392,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),Z6066,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6874,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4985 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 (R u27 Z1401 27) 28),Z5604,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6245,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3469,Z7016,Z3469,Z3469⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),Z5123,(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨(R u36 Z1715 36),Z5756,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u52 Z2623 52),Z6457,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3712,Z7337,Z3712,Z3712⟩⟩,⟨⟨(R u28 Z975 28),(R Z5271 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5843,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u63 Z2833 63),Z6690,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z4103,Z7657,Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4245,Z7782,(R u65 Z23 65)⟩,⟨(R Z1017 u92 92),(R Z5301 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1972 u110 110),Z5954,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2908,Z6764,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z340 7),Z4659,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1205,Z5511,Z1205,Z1205⟩,⟨Z2194,Z6114,Z2194,Z2194⟩,⟨Z3322,Z6911,Z3322,Z3322⟩⟩,⟨⟨(R Z621 u15 15),(R Z5030 u114 114),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1497 u94 94),Z5630,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 Z2413 63),Z6320,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3530,Z7077,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z845 65),Z5165,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,Z5780,Z1791,Z1791⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6522,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,⟨Z3763,Z7455,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4379,Z7823,(R u65 Z63 65)⟩,⟨Z1056,Z5348,Z1056,Z1056⟩,⟨Z2033,Z5996,Z2033,Z2033⟩,⟨(R u121 Z2951 121),Z6801,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,Z4908,Z440,Z440⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5545 u114 114),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2239,Z6166,Z2239,Z2239⟩,⟨Z3376,Z6940,Z3376,Z3376⟩⟩,⟨⟨Z657,Z5052,Z657,Z657⟩,⟨Z1614,Z5709,Z1614,Z1614⟩,⟨(R Z2479 u64 64),Z6372,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3585,Z7202,Z3585,Z3585⟩⟩,⟨⟨Z885,Z5187,Z885,Z885⟩,⟨(R u36 Z1829 36),(R Z5802 u114 114),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6604,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3833,Z7533,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4455,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5378,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),Z6032,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6857,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z482 76),Z4947,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5574 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u76 Z2272 76),Z6206,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3430,Z6981,Z3430,Z3430⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5085,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1680,Z5730,Z1680,Z1680⟩,⟨(R u121 Z2544 121),Z6424,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3663,Z7282,Z3663,Z3663⟩⟩,⟨⟨Z940,Z5239,Z940,Z940⟩,⟨Z1888,(R Z5825 u114 114),Z1888,Z1888⟩,⟨(R u126 Z2807 126),Z6650,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3880,Z7606,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4575,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1135 7),(R Z5397 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z6074,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6885,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z583 76),Z5005,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1412 28),Z5610,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2321 u61 61),Z6264,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3473,Z7022,Z3473,Z3473⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5140,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1724 36),Z5761,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2656,Z6468,Z2656,Z2656⟩,⟨Z3718,Z7342,Z3718,Z3718⟩⟩,⟨⟨(R u52 (R u28 Z979 28) 52),Z5275,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨Z1937,Z5848,Z1937,Z1937⟩,⟨(R u63 Z2840 63),Z6713,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4127,Z7675,Z4127,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4271,Z7787,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5310,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1981 7),Z5964,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6773,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4679 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1219,(R Z5515 u114 114),Z1219,Z1219⟩,⟨(R Z2210 u59 59),Z6124,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3326,Z6920,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z628 79),Z5034,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u27 Z1554 27),Z5636,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u79 Z2431 79),Z6330,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3545,Z7101,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z853 65),Z5170,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5786,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z6572,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,⟨Z3780,Z7463,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4393,Z7843,(R u65 Z67 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5365,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u36 Z2042 36),Z6004,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2955 121),Z6812,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4915 u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1271 121),Z5551,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,Z6176,Z2243,Z2243⟩,⟨Z3385,Z6953,Z3385,Z3385⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5065,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5714,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2489,Z6382,Z2489,Z2489⟩,⟨Z3595,Z7221,Z3595,Z3595⟩⟩,⟨⟨Z895,Z5200,Z895,Z895⟩,⟨(R u36 Z1833 36),Z5808,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2748,Z6614,Z2748,Z2748⟩,⟨Z3840,Z7540,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4463,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5383,Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z6042,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6863,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z486,Z4968,Z486,Z486⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5579,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u76 Z2281 76),Z6216,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3446,Z7003,Z3446,Z3446⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5108,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1695 65),(R Z5739 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z6430,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3675,Z7300,Z3675,Z3675⟩⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z5244,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨Z1897,Z5830,Z1897,Z1897⟩,⟨(R Z2821 u114 114),Z6661,(R Z2821 u114 114),(R Z2821 u114 114)⟩,⟨Z3884,Z7619,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4603,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1143 7),Z5401,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u46 46),Z6082,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3204 126),Z6889,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5010,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1461,Z5615,Z1461,Z1461⟩,⟨(R Z2344 u110 110),Z6276,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3495,Z7027,Z3495,Z3495⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5149,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1743,Z5765,Z1743,Z1743⟩,⟨(R Z2660 u116 116),Z6484,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3735,Z7365,Z3735,Z3735⟩⟩,⟨⟨(R u52 Z983 52),Z5283,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5855 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6718,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,⟨Z4175,Z7729,Z4175,Z4175⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4211,Z7773,(R u1 Z6 1)⟩,⟨(R u52 (R u28 Z988 28) 52),(R Z5292 u114 114),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1957,Z5866,Z1957,Z1957⟩,⟨Z2878,Z6730,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z316 7),Z4631,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z5408,Z1182,Z1182⟩,⟨(R Z2183 u110 110),Z6098,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6895,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5021,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5621,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2402,Z6300,Z2402,Z2402⟩,⟨Z3517,Z7062,Z3517,Z3517⟩⟩,⟨⟨Z811,Z5155,Z811,Z811⟩,⟨(R (R Z1762 u100 100) u114 114),Z5771,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2665,Z6502,Z2665,Z2665⟩,⟨Z3754,Z7383,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4295,Z7800,(R u1 Z39 1)⟩,⟨Z1038,Z5341,Z1038,Z1038⟩,⟨(R u7 Z1992 7),Z5976,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2936 57),Z6786,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4703,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1231 u72 72) u87 87),Z5534,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2223,Z6142,Z2223,Z2223⟩,⟨Z3352,Z6927,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z638 79),(R Z5043 u114 114),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5643,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2459,Z6350,Z2459,Z2459⟩,⟨Z3563,Z7146,Z3563,Z3563⟩⟩,⟨⟨Z871,Z5176,Z871,Z871⟩,⟨(R u36 Z1822 36),Z5793,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6584,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩,⟨Z3805,Z7487,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4427,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,Z5370,Z1077,Z1077⟩,⟨Z2070,Z6012,Z2070,Z2070⟩,⟨(R u121 Z2960 121),Z6824,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z473,Z4933,Z473,Z473⟩,⟨(R u28 Z1291 28),Z5564,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u36 Z2250 36),Z6188,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3415,Z6973,Z3415,Z3415⟩⟩,⟨⟨Z689,Z5075,Z689,Z689⟩,⟨Z1659,Z5721,Z1659,Z1659⟩,⟨(R Z2505 u128 128),Z6404,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3620,Z7261,Z3620,Z3620⟩⟩,⟨⟨Z911,Z5222,Z911,Z911⟩,⟨(R u52 (R u36 Z1838 36) 52),(R Z5817 u114 114),(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨Z2766,Z6628,Z2766,Z2766⟩,⟨Z3873,Z7572,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z268,Z4539,Z268,Z268⟩,⟨Z1121,Z5388,Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z6054,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3069 u91 91) u127 127),Z6869,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u79 (R u76 Z526 76) 79),Z4976,(R u79 (R u76 Z526 76) 79),(R u79 (R u76 Z526 76) 79)⟩,⟨(R u28 (R u27 Z1396 27) 28),Z5599,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨Z2306,Z6236,Z2306,Z2306⟩,⟨Z3455,Z7011,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z754 79),Z5118,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1704 65),Z5750,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6446,Z2613,Z2613⟩,⟨Z3707,Z7326,Z3707,Z3707⟩⟩,⟨⟨(R u28 Z972 28),Z5266,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5839 u114 114),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2829,Z6680,Z2829,Z2829⟩,⟨Z4071,Z7654,Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4235,Z7778,(R u1 Z18 1)⟩,⟨Z999,(R Z5298 u114 114),Z999,Z999⟩,⟨Z1966,Z5910,Z1966,Z1966⟩,⟨(R u52 Z2897 52),Z6749,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4643,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1197,Z5413,Z1197,Z1197⟩,⟨(R Z2188 u110 110),Z6108,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3319,Z6900,Z3319,Z3319⟩⟩,⟨⟨Z609,Z5026,Z609,Z609⟩,⟨Z1487,(R Z5626 u114 114),Z1487,Z1487⟩,⟨(R u63 Z2407 63),Z6314,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3524,Z7074,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z830 1),Z5161,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1771 36),(R Z5776 u114 114),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u52 Z2670 52),Z6514,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3759,Z7425,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4307,Z7809,(R u1 Z43 1)⟩,⟨Z1048,Z5345,Z1048,Z1048⟩,⟨(R u7 Z1997 7),Z5986,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z6793,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4723,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,Z5542,Z1235,Z1235⟩,⟨Z2236,Z6154,Z2236,Z2236⟩,⟨Z3372,Z6937,Z3372,Z3372⟩⟩,⟨⟨Z652,Z5048,Z652,Z652⟩,⟨Z1606,Z5648,Z1606,Z1606⟩,⟨(R (R Z2475 u46 46) u64 64),Z6366,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3570,Z7164,Z3570,Z3570⟩⟩,⟨⟨Z879,(R Z5181 u114 114),Z879,Z879⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5798,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨Z2719,Z6592,Z2719,Z2719⟩,⟨Z3823,Z7498,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,Z4443,Z141,Z141⟩,⟨(R (R Z1098 u30 30) u54 54),Z5375,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6026,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u121 Z2964 121),Z6851,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4944,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5570,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u36 Z2259 36),Z6200,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3424,Z6977,Z3424,Z3424⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5082 u114 114),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),Z5727,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6418,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,Z7272,Z3645,Z3645⟩⟩,⟨⟨(R Z915 u114 114),Z5233,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1877,Z5821,Z1877,Z1877⟩,⟨Z2771,Z6638,Z2771,Z2771⟩,⟨Z3877,Z7598,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z291,Z4559,Z291,Z291⟩,⟨(R Z1127 u94 94),Z5393,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),Z6068,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6875,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z577 76),Z4987,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 (R u27 Z1403 27) 28),Z5606,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6248,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3470,Z7017,Z3470,Z3470⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z5124,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1717,Z5757,Z1717,Z1717⟩,⟨Z2632,Z6460,Z2632,Z2632⟩,⟨Z3713,Z7338,Z3713,Z3713⟩⟩,⟨⟨Z976,Z5272,Z976,Z976⟩,⟨Z1924,Z5844,Z1924,Z1924⟩,⟨(R u63 Z2836 63),Z6698,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4107,Z7659,Z4107,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4247,Z7783,(R u65 Z31 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5305,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z1974 u110 110),Z5956,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2914,Z6767,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z341 7),Z4663,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1206,Z5512,Z1206,Z1206⟩,⟨Z2196,Z6118,Z2196,Z2196⟩,⟨Z3323,Z6912,Z3323,Z3323⟩⟩,⟨⟨(R Z623 u15 15),Z5031,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R Z1498 u94 94),(R Z5632 u114 114),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u63 Z2415 63),Z6324,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3531,Z7079,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z847 65),(R Z5166 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,Z5781,Z1805,Z1805⟩,⟨(R u52 Z2675 52),Z6524,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3775,Z7457,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4383,Z7824,(R u65 Z64 65)⟩,⟨Z1058,Z5349,Z1058,Z1058⟩,⟨(R u36 Z2035 36),Z5998,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2952 121),Z6806,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z459,Z4910,Z459,Z459⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5547,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2240,Z6168,Z2240,Z2240⟩,⟨Z3378,Z6941,Z3378,Z3378⟩⟩,⟨⟨Z663,Z5054,Z663,Z663⟩,⟨(R u28 Z1623 28),Z5710,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6374,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3589,Z7206,Z3589,Z3589⟩⟩,⟨⟨Z888,Z5188,Z888,Z888⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5803 u114 114),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6606,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3835,Z7534,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4457,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1103,Z5379,Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z6036,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6858,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z483,Z4948,Z483,Z483⟩,⟨(R u28 (R u27 Z1343 27) 28),(R Z5575 u114 114),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨Z2274,Z6208,Z2274,Z2274⟩,⟨Z3441,Z6986,Z3441,Z3441⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5086,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1689 65),(R Z5732 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6425,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3666,Z7295,Z3666,Z3666⟩⟩,⟨⟨Z947,(R Z5241 u114 114),Z947,Z947⟩,⟨Z1893,(R Z5826 u114 114),Z1893,Z1893⟩,⟨(R u126 Z2812 126),Z6652,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3881,Z7608,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4583,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1137 7),Z5398,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,Z6076,Z2145,Z2145⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6886,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z5006 u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5611 u114 114),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2332,Z6268,Z2332,Z2332⟩,⟨Z3488,Z7023,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z787 79),Z5141,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1726 36),(R Z5762 u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2657,Z6470,Z2657,Z2657⟩,⟨Z3719,Z7348,Z3719,Z3719⟩⟩,⟨⟨(R u52 Z980 52),Z5277,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5850,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u63 Z2843 63),Z6714,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z4135,Z7678,Z4135,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z4275,Z7791,Z35⟩,⟨Z1023,Z5333,Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z5968,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2928 u128 128),Z6774,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z387,(R Z4683 u114 114),Z387,Z387⟩,⟨Z1221,Z5516,Z1221,Z1221⟩,⟨(R Z2212 u59 59),Z6126,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3331,Z6923,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z629 79),(R Z5036 u114 114),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1555,(R Z5638 u114 114),Z1555,Z1555⟩,⟨(R u79 Z2434 79),Z6332,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3546,Z7112,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z854 65),(R Z5172 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5789,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u52 Z2679 52),Z6576,(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3782,Z7464,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4399 u114 114),Z7845,(R u65 Z68 65)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5366,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2044,Z6005,Z2044,Z2044⟩,⟨(R u121 Z2956 121),Z6813,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4919,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1279 121),Z5552,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2244 36),Z6178,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3386,Z6954,Z3386,Z3386⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5066,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5715,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2498,Z6386,Z2498,Z2498⟩,⟨Z3596,Z7232,Z3596,Z3596⟩⟩,⟨⟨Z901,(R Z5202 u114 114),Z901,Z901⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5809,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2749,Z6616,Z2749,Z2749⟩,⟨Z3854,Z7541,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4523,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1109,(R Z5384 u114 114),Z1109,Z1109⟩,⟨(R u57 Z2100 57),Z6044,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6864,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z491,Z4971,Z491,Z491⟩,⟨(R u27 Z1352 27),Z5581,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u76 Z2284 76),Z6218,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3447,Z7004,Z3447,Z3447⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5109 u114 114),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1698 65),(R Z5740 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2563 52),Z6432,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3677,Z7301,Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),Z5245,(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨Z1902,Z5832,Z1902,Z1902⟩,⟨Z2825,Z6662,Z2825,Z2825⟩,⟨Z3885,Z7620,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4615,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),(R Z5403 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2160,Z6086,Z2160,Z2160⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6890,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u76 Z594 76),(R Z5015 u114 114),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1464,Z5617,Z1464,Z1464⟩,⟨(R Z2345 u110 110),Z6284,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3498,Z7047,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z796 76),Z5150,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1756,Z5766,Z1756,Z1756⟩,⟨(R Z2661 u116 116),Z6492,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3737,Z7366,Z3737,Z3737⟩⟩,⟨⟨(R u28 Z984 28),Z5285,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5857 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2874 u87 87) u103 103),Z6719,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨Z4183,Z7769,Z4183,Z4183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4221,Z7775,(R u1 Z15 1)⟩,⟨(R u52 Z989 52),Z5293,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1960,Z5869,Z1960,Z1960⟩,⟨(R u52 Z2884 52),Z6732,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4633,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1193,Z5409,Z1193,Z1193⟩,⟨(R Z2185 u110 110),Z6100,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6896,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,(R Z5023 u114 114),Z599,Z599⟩,⟨(R Z1473 u61 61),Z5622,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2403,Z6304,Z2403,Z2403⟩,⟨Z3519,Z7068,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),Z5157,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u114 114),Z5772,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u52 Z2667 52),Z6506,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3756,Z7384,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4299,Z7803,(R u1 Z40 1)⟩,⟨Z1044,Z5342,Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z5980,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z6787,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4711,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5536 u114 114),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2224,Z6144,Z2224,Z2224⟩,⟨Z3353,Z6928,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z641 79),(R Z5044 u114 114),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u63 Z1568 63),Z5644,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2461,Z6352,Z2461,Z2461⟩,⟨Z3566,Z7149,Z3566,Z3566⟩⟩,⟨⟨Z873,(R Z5178 u114 114),Z873,Z873⟩,⟨(R u36 Z1823 36),Z5794,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u52 Z2684 52),Z6586,(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨Z3806,Z7492,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4431,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z5371,Z1079,Z1079⟩,⟨(R (R Z2077 u100 100) u103 103),Z6014,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2961 121),Z6848,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z476,Z4935,Z476,Z476⟩,⟨(R u28 Z1302 28),(R Z5566 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 Z2253 36),Z6190,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3417,Z6974,Z3417,Z3417⟩⟩,⟨⟨(R Z699 u94 94),Z5078,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1663 1),Z5723,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6408,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3627,Z7262,Z3627,Z3627⟩⟩,⟨⟨(R Z912 u114 114),Z5227,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1871,Z5818,Z1871,Z1871⟩,⟨Z2767,Z6632,Z2767,Z2767⟩,⟨Z3874,Z7582,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z269,Z4543,Z269,Z269⟩,⟨(R Z1123 u94 94),Z5390,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),Z6056,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z6871,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z573 76),Z4977,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 (R u27 Z1398 27) 28),Z5600,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨Z2310,Z6240,Z2310,Z2310⟩,⟨Z3456,Z7012,Z3456,Z3456⟩⟩,⟨⟨Z758,Z5119,Z758,Z758⟩,⟨Z1706,Z5753,Z1706,Z1706⟩,⟨(R u52 Z2619 52),Z6448,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3708,Z7334,Z3708,Z3708⟩⟩,⟨⟨Z973,Z5268,Z973,Z973⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5840 u114 114),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u63 Z2830 63),Z6686,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4089,Z7655,Z4089,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4239,Z7779,(R u65 Z21 65)⟩,⟨Z1002,(R Z5299 u114 114),Z1002,Z1002⟩,⟨Z1969,Z5918,Z1969,Z1969⟩,⟨(R (R Z2902 u54 54) u64 64),Z6758,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4651 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1200,Z5415,Z1200,Z1200⟩,⟨Z2189,Z6110,Z2189,Z2189⟩,⟨Z3320,Z6905,Z3320,Z3320⟩⟩,⟨⟨Z618,Z5027,Z618,Z618⟩,⟨(R Z1495 u94 94),Z5628,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 Z2409 63),Z6316,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3527,Z7075,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z840 65),Z5162,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1773 36),(R Z5777 u114 114),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u52 Z2671 52),Z6518,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3760,Z7428,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4369,Z7812,(R u1 Z45 1)⟩,⟨Z1049,(R Z5346 u114 114),Z1049,Z1049⟩,⟨Z2030,Z5988,Z2030,Z2030⟩,⟨(R u121 Z2949 121),Z6798,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4905,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5543,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2237,Z6158,Z2237,Z2237⟩,⟨Z3373,Z6938,Z3373,Z3373⟩⟩,⟨⟨Z653,Z5049,Z653,Z653⟩,⟨(R u28 Z1611 28),Z5650,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6368,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3582,Z7182,Z3582,Z3582⟩⟩,⟨⟨Z882,Z5184,Z882,Z882⟩,⟨(R u36 Z1827 36),Z5799,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2731,Z6600,Z2731,Z2731⟩,⟨Z3829,Z7506,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4447 u114 114),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5376 u114 114),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6028,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2965,Z6855,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z480 76),Z4945,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5572 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2269,Z6202,Z2269,Z2269⟩,⟨Z3425,Z6978,Z3425,Z3425⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5083,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1677 1),Z5728,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2518 57),Z6420,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,Z7278,Z3647,Z3647⟩⟩,⟨⟨(R Z916 u114 114),Z5237,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1879,(R Z5823 u114 114),Z1879,Z1879⟩,⟨(R u126 Z2800 126),Z6642,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3878,Z7599,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z292,(R Z4567 u114 114),Z292,Z292⟩,⟨(R Z1128 u94 94),Z5394,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),Z6070,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z6877,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z579 76),Z4989,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1407 28),Z5608,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6252,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3471,Z7019,Z3471,Z3471⟩⟩,⟨⟨(R Z782 u15 15),Z5125,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1720,Z5758,Z1720,Z1720⟩,⟨Z2651,Z6462,Z2651,Z2651⟩,⟨Z3715,Z7339,Z3715,Z3715⟩⟩,⟨⟨(R u52 Z977 52),Z5273,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1928,Z5845,Z1928,Z1928⟩,⟨Z2837,Z6700,Z2837,Z2837⟩,⟨Z4115,Z7663,Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4259,Z7784,(R u65 Z32 65)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5307,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z1975 u110 110),Z5958,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2920,Z6771,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z342 7),Z4667,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1207,Z5513,Z1207,Z1207⟩,⟨Z2198,Z6120,Z2198,Z2198⟩,⟨Z3324,Z6914,Z3324,Z3324⟩⟩,⟨⟨(R Z625 u15 15),Z5032,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1499,Z5633,Z1499,Z1499⟩,⟨(R Z2423 u15 15),Z6326,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3533,Z7089,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z849 65),Z5167,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5783,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z6532,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩,⟨Z3776,Z7458,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4387,Z7826,(R u65 Z65 65)⟩,⟨Z1067,Z5350,Z1067,Z1067⟩,⟨(R u36 Z2036 36),Z6000,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2953 121),Z6807,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z460,Z4913,Z460,Z460⟩,⟨(R u121 Z1268 121),Z5548,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2241,Z6172,Z2241,Z2241⟩,⟨Z3382,Z6943,Z3382,Z3382⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5060,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5712,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2485,Z6376,Z2485,Z2485⟩,⟨Z3591,Z7207,Z3591,Z3591⟩⟩,⟨⟨Z891,Z5190,Z891,Z891⟩,⟨(R u36 Z1831 36),(R Z5804 u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6608,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3837,Z7535,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4459,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z5380,Z1105,Z1105⟩,⟨(R u57 Z2091 57),Z6038,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6859,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z484,Z4950,Z484,Z484⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5577,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R u76 Z2275 76),Z6210,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3443,Z7001,Z3443,Z3443⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5102,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1692 65),Z5736,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6426,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3671,Z7298,Z3671,Z3671⟩⟩,⟨⟨(R (R (R Z964 u67 67) u87 87) u91 91),Z5242,(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨Z1894,Z5828,Z1894,Z1894⟩,⟨(R u126 Z2813 126),Z6656,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3882,Z7612,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4591,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u7 Z1139 7),Z5399,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z6080,Z2151,Z2151⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6887,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),Z5007,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1447,Z5612,Z1447,Z1447⟩,⟨Z2336,Z6270,Z2336,Z2336⟩,⟨Z3489,Z7024,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z788 79),(R Z5142 u114 114),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1729,Z5763,Z1729,Z1729⟩,⟨Z2658,Z6472,Z2658,Z2658⟩,⟨Z3722,Z7362,Z3722,Z3722⟩⟩,⟨⟨(R u28 Z981 28),Z5278,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1946 u46 46),(R Z5853 u114 114),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2852,Z6715,Z2852,Z2852⟩,⟨Z4139,Z7699,Z4139,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4279,Z7793,(R u1 Z36 1)⟩,⟨Z1025,(R Z5334 u114 114),Z1025,Z1025⟩,⟨(R u7 Z1986 7),Z5970,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6780,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4687 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1223,Z5517,Z1223,Z1223⟩,⟨Z2217,Z6134,Z2217,Z2217⟩,⟨Z3335,Z6924,Z3335,Z3335⟩⟩,⟨⟨Z631,Z5037,Z631,Z631⟩,⟨(R u63 Z1557 63),(R Z5639 u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u79 Z2440 79),Z6334,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3547,Z7137,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z856 65),Z5173,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1819 36),(R Z5790 u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z6577,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,⟨Z3783,Z7465,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4407,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1074 u69 69),(R Z5367 u114 114),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u36 Z2047 36),Z6006,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2957 121),Z6815,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4928,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1280 121),Z5557,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,Z6180,Z2245,Z2245⟩,⟨Z3388,Z6955,Z3388,Z3388⟩⟩,⟨⟨Z679,(R Z5067 u114 114),Z679,Z679⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5717,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6390,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3613,Z7242,Z3613,Z3613⟩⟩,⟨⟨Z902,Z5203,Z902,Z902⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5811,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z2755,Z6618,Z2755,Z2755⟩,⟨Z3861,Z7546,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z247,Z4527,Z247,Z247⟩,⟨Z1112,Z5385,Z1112,Z1112⟩,⟨Z2105,Z6046,Z2105,Z2105⟩,⟨(R u121 Z3046 121),Z6865,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,Z4972,Z493,Z493⟩,⟨(R u27 Z1353 27),Z5582,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u76 Z2287 76),Z6224,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3451,Z7005,Z3451,Z3451⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5111,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1700 65),(R Z5741 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2564 52),Z6434,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3679,Z7302,Z3679,Z3679⟩⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R Z5262 u114 114),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z1903,Z5833,Z1903,Z1903⟩,⟨Z2826,Z6664,Z2826,Z2826⟩,⟨Z3886,Z7622,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4623,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R Z5404 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u46 46),Z6088,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u63 Z3231 63),Z6892,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5016,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5618,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2346 u110 110),Z6292,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3500,Z7059,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z797 76),(R Z5151 u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5768 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2662 u116 116),Z6497,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3738,Z7367,Z3738,Z3738⟩⟩,⟨⟨(R u52 (R u28 Z985 28) 52),Z5287,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1951,(R Z5858 u114 114),Z1951,Z1951⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z6723,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,⟨Z4191,Z7770,Z4191,Z4191⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39558 ok39558)
