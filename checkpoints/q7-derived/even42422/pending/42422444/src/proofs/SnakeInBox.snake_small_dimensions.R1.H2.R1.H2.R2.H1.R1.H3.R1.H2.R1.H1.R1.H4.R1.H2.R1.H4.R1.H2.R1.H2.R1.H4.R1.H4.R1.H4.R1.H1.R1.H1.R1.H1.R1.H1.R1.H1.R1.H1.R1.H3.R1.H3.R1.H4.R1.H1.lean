import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s22166 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 126457528238156) (lf 286739) (lf 286739)) (node (lf 3288719403) (lf 999907981276201030) (lf 3288719403) (lf 3288719403)) (lf 51133264076821) (lf 2105537)) (node (node (lf 5436088337) (lf 1103486374122078256) (lf 5436088337) (lf 5436088337)) (lf 1107989974287171734) (lf 14564335777) (lf 3359035)) (node (node (lf 86322065875085) (lf 909828289194442764) (lf 86322065875085) (lf 86322065875085)) (lf 141300197630113) (lf 7047258185) (lf 3539325)) (node (node (lf 6778363941) (lf 7674593220167616217120) (lf 6778363941) (lf 6778363941)) (lf 13893214411) (lf 2023603) (lf 125354795368476))) (node (node (node (lf 1409392645) (lf 139653412798566) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 936859778536783940) (lf 16040452267) (lf 16040452267)) (lf 1777753) (lf 3326221)) (node (node (lf 12013707411) (lf 1103496270666399806) (lf 12013707411) (lf 12013707411)) (lf 855787295844221082) (lf 1859747) (lf 3211591)) (node (node (lf 6375612447) (lf 7969786154746709934100) (lf 6375612447) (lf 6375612447)) (lf 55531042054213) (lf 16040878283) (lf 126456320278586)) (node (node (lf 401447) (lf 7305703376888051138596) (lf 401447) (lf 401447)) (lf 129756332400842) (lf 2040055) (lf 116559775957036))) (node (node (node (lf 112710479126669) (lf 1103486372243030036) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995944592) (lf 8560262142076933308496) (lf 105564995944592) (lf 105564995944592)) (lf 122610245066907) (lf 3162395)) (node (node (lf 116558232961156) (lf 1103509466953613406) (lf 116558232961156) (lf 116558232961156)) (lf 11732696719620923834398) (lf 57731273252903) (lf 3359063)) (node (node (lf 14966841503) (lf 6493992586751244533782) (lf 14966841503) (lf 14966841503)) (lf 44535120453701) (lf 15906676941) (lf 136353669906516)) (node (node (lf 12550791339) (lf 855785095410728998) (lf 12550791339) (lf 12550791339)) (lf 14027448523) (lf 1040507) (lf 119859250413626))) (node (node (node (lf 1302673) (lf 1103478676735262756) (lf 1302673) (lf 1302673)) (lf 12416606359) (lf 69825364451407) (lf 3457321)) (node (node (lf 102815008776339) (lf 8191020978444014092300) (lf 102815008776339) (lf 102815008776339)) (lf 17114325167) (lf 135805726941351) (lf 3309935)) (node (node (lf 2886000675) (lf 6125057707475405668378) (lf 2886000675) (lf 2886000675)) (lf 7047159881) (lf 1144045712428351662) (lf 9371783744745506291740)) (node (node (lf 95119232770189) (lf 936849889374634032) (lf 95119232770189) (lf 95119232770189)) (lf 14027448521) (lf 14093884496544902529118) (lf 9371864833728054919240)))) (node (node (node (node (lf 1204357) (lf 119860995244116) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 972891881070067792) (lf 3154468903) (lf 3154468903)) (lf 12544200348022960848916) (lf 3318163)) (node (node (lf 14026940557) (lf 1103500667773452336) (lf 14026940557) (lf 14026940557)) (lf 1531963) (lf 122060287901856) (lf 3277119)) (node (node (lf 103914654638229) (lf 7305604288900155785236) (lf 103914654638229) (lf 103914654638229)) (lf 9445602263833815416992) (lf 136904835915977) (lf 3441023)) (node (node (lf 125355869642914) (lf 101165807730720) (lf 125355869642914) (lf 125355869642914)) (lf 14698537163) (lf 1108019663920054450) (lf 102266124582956))) (node (node (node (lf 10000375941) (lf 1103478675124649996) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959783715651750) (lf 1044949469739221060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1549304248486494280) (lf 3260687)) (node (node (lf 14161207443) (lf 134704670638148) (lf 14161207443) (lf 14161207443)) (lf 12953559227) (lf 13134568226422340206628) (lf 3162443)) (node (node (lf 4228112407) (lf 909828289731313684) (lf 4228112407) (lf 4228112407)) (lf 97926681115943860034904068) (lf 130857723248842) (lf 116561655005256)) (node (node (lf 860209) (lf 891813892295540772) (lf 860209) (lf 860209)) (lf 129756332400780) (lf 2039929) (lf 9371972904725949218860))) (node (node (node (lf 112711552835717) (lf 1103509461987557396) (lf 112711552835717) (lf 112711552835717)) (lf 417811) (lf 122060489244826) (lf 3326235)) (node (node (lf 152834129715218) (lf 5903624713299868942348) (lf 152834129715218) (lf 152834129715218)) (lf 106115691405471) (lf 128108608643271) (lf 3277151)) (node (node (lf 1297054836638056464) (lf 8560036930209727168534) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 57729796874311) (lf 69826438291535) (lf 139653278580836)) (node (node (lf 26941055131685) (lf 936849888703545382) (lf 26941055131685) (lf 26941055131685)) (lf 13893198023) (lf 1007709) (lf 139650460008506))) (node (node (node (lf 1695903) (lf 134701180813348) (lf 1695903) (lf 1695903)) (lf 16577405095) (lf 14967070879) (lf 3260715)) (node (node (lf 981886983952629915) (lf 693631312992616460) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738356162593) (lf 9076870068535266394278) (lf 3408249)) (node (node (lf 15235063971) (lf 101165405077530) (lf 15235063971) (lf 15235063971)) (lf 128107668971721) (lf 974899) (lf 7822338307344378200092)) (node (node (lf 130304007577765) (lf 972874282441408560) (lf 130304007577765) (lf 130304007577765)) (lf 14027399313) (lf 140204310388927) (lf 9150611991234194735176)))) (node (node (node (node (lf 1597587) (lf 136353669906516) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 1044957171689521246) (lf 7449468967) (lf 7449468967)) (lf 134154714497172) (lf 3227913)) (node (node (lf 936845490254913676) (lf 16443179076) (lf 936845490254913676) (lf 936845490254913676)) (lf 11585104749883086422042) (lf 6913040483) (lf 3408193)) (node (node (lf 846764701413228692) (lf 6125057704176870785044) (lf 846764701413228692) (lf 846764701413228692)) (lf 5033746499) (lf 128108541542600) (lf 119857237147676)) (node (node (lf 125355869642884) (lf 7305658340891777351716) (lf 125355869642884) (lf 125355869642884)) (lf 44535388921925) (lf 8523817079) (lf 8412580083304722071596))) (node (node (node (lf 145140366835716) (lf 1103512759985618956) (lf 145140366835716) (lf 145140366835716)) (node (lf 4362477613) (lf 1044957166320730180) (lf 4362477613) (lf 4362477613)) (lf 16711885001) (lf 3195157)) (node (node (lf 1220629) (lf 1103500669249847366) (lf 1220629) (lf 1220629)) (lf 12953559197) (lf 128108474425509) (lf 3178833)) (node (node (lf 10805829783) (lf 936830091722784788) (lf 10805829783) (lf 10805829783)) (lf 127007083520195) (lf 130857051963562) (lf 136352864600136)) (node (node (lf 1342097980676988962) (lf 1044925280483311652) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6376005711) (lf 136905775456441) (lf 8412580091001303466042))) (node (node (node (lf 918828891648401540) (lf 1103490770423824406) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550824099) (lf 6241869909) (lf 3244321)) (node (node (lf 10404224882845128286226) (lf 6493920523659648335884) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 17114341567) (lf 131407277777063) (lf 3424613)) (node (node (lf 106113677893777) (lf 8191147084731138834454) (lf 106113677893777) (lf 106113677893777)) (lf 48933703852101) (lf 13503584176538181550126) (lf 7379472334386467536924)) (node (node (lf 26941055082509) (lf 1071957877524906022) (lf 26941055082509) (lf 26941055082509)) (lf 16040714439) (lf 2105581) (lf 119859653066816))) (node (node (node (lf 139277) (lf 1103475378334548006) (lf 139277) (lf 139277)) (lf 12013854871) (lf 1144036915530023070) (lf 3522861)) (node (node (lf 18143888236565) (lf 7305631306099873546252) (lf 18143888236565) (lf 18143888236565)) (lf 106115691421857) (lf 66527500755045) (lf 3539321)) (node (node (lf 12013887651) (lf 1044936278955327514) (lf 12013887651) (lf 12013887651)) (lf 127557846040777) (lf 811059) (lf 9150503880653881835548)) (node (node (lf 130303739076749) (lf 8191327243009885143088) (lf 130303739076749) (lf 130303739076749)) (lf 6107603027) (lf 1153061708849987774) (lf 8412670172889455689804)))) (node (node (node (node (lf 106501) (lf 126459138850916) (lf 106501) (lf 106501)) (node (lf 12819243183) (lf 7969885257028256448574) (lf 12819243183) (lf 12819243183)) (lf 5973270551) (lf 3195149)) (node (node (lf 3422724115) (lf 134705745166440) (lf 3422724115) (lf 3422724115)) (lf 105015911276699) (lf 1892579) (lf 3195205)) (node (node (lf 1302559) (lf 828753600833699860) (lf 1302559) (lf 1302559)) (lf 14161633475) (lf 16040960227) (lf 105564659515436)) (node (node (lf 15503515811) (lf 828755800930730020) (lf 15503515811) (lf 15503515811)) (lf 130306155323595) (lf 1040503) (lf 112161729380396))) (node (node (node (lf 9887797121270329483268) (lf 1103473178103300116) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 864788446912544912) (lf 8191327255104513048646) (lf 864788446912544912) (lf 864788446912544912)) (lf 104576584825608357357961242) (lf 3162391)) (node (node (lf 117108525670547) (lf 1103509466014089296) (lf 117108525670547) (lf 117108525670547)) (lf 69823350956091) (lf 1099008066820260004) (lf 3342673)) (node (node (lf 12819095707) (lf 8560226080294565445652) (lf 12819095707) (lf 12819095707)) (lf 126457260597442) (lf 7315497005) (lf 139651667968076)) (node (node (lf 102815948431523) (lf 828759099599880230) (lf 102815948431523) (lf 102815948431523)) (lf 7449731147) (lf 9445854497302812360920) (lf 8043735281518988918842))) (node (node (node (lf 647185) (lf 1103472079396962336) (lf 647185) (lf 647185)) (lf 169328146415636) (lf 6241820701) (lf 3211559)) (node (node (lf 120407194837147) (lf 7305577262904345001996) (lf 120407194837147) (lf 120407194837147)) (lf 12819325087) (lf 131407143526599) (lf 3457383)) (node (node (lf 864779649745649808) (lf 1044936278686892054) (lf 864779649745649808) (lf 864779649745649808)) (lf 5973286981) (lf 17114718415) (lf 94568469331996)) (node (node (lf 97318390292645) (lf 101166478819370) (lf 97318390292645) (lf 97318390292645)) (lf 12396576851988690042896) (lf 1941693) (lf 136352327729216))) (node (node (node (lf 270353) (lf 1103496269055787046) (lf 270353) (lf 270353)) (lf 855785096216887446) (lf 17248805073) (lf 3424565)) (node (node (lf 51129505521677) (lf 828755799320117260) (lf 51129505521677) (lf 51129505521677)) (lf 106115557171377) (lf 8121032807) (lf 3416479)) (node (node (lf 303139) (lf 7969732118148251156512) (lf 303139) (lf 303139)) (lf 1486230763086635074) (lf 2007251) (lf 9150539909450900865052)) (node (node (lf 8707709976289488486540) (lf 122058139484228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14295916691) (lf 2105599) (lf 119860458373196))))) (node (node (node (node (node (lf 548883) (lf 136353133035596) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 1044943977549987910) (lf 3288719399) (lf 3288719399)) (lf 48933972254741) (lf 3187075)) (node (node (lf 5436219409) (lf 134701986119728) (lf 5436219409) (lf 5436219409)) (lf 1107989973884518550) (lf 17248755873) (lf 3391803)) (node (node (lf 103914386186389) (lf 936849886958714892) (lf 103914386186389) (lf 103914386186389)) (lf 9445602264933595545776) (lf 8121032777) (lf 3359103)) (node (node (lf 125905692565667) (lf 8560036935707285307424) (lf 125905692565667) (lf 125905692565667)) (lf 13758980291) (lf 1859795) (lf 9371972895929856196636))) (node (node (node (lf 2483134469) (lf 139654620758136) (lf 2483134469) (lf 2483134469)) (node (lf 12819226791) (lf 1044946171204288580) (lf 12819226791) (lf 12819226791)) (lf 5973385289) (lf 3162383)) (node (node (lf 14161191059) (lf 1103509464806129726) (lf 14161191059) (lf 14161191059)) (lf 855787295844155546) (lf 1876069) (lf 3227975)) (node (node (lf 2080595991) (lf 8560081965106489327636) (lf 2080595991) (lf 2080595991)) (lf 55531042086981) (lf 16040878251) (lf 1523770)) (node (node (lf 860199) (lf 7969786163542802956324) (lf 860199) (lf 860199)) (lf 114362968260748) (lf 17114783975) (lf 119858310889516))) (node (node (node (lf 112711552868493) (lf 134700107071508) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 8560289163674697580624) (lf 1466419) (lf 1466419)) (lf 122610245001371) (lf 3195163)) (node (node (lf 954848892909928580) (lf 1103512766159634536) (lf 954848892909928580) (lf 954848892909928580)) (lf 11732696719070832476190) (lf 61029808136231) (lf 3277145)) (node (node (lf 1318945) (lf 8560027923010472411158) (lf 1318945) (lf 1318945)) (lf 48933166964805) (lf 15906676909) (lf 139652204838996)) (node (node (lf 12550758563) (lf 101166210383910) (lf 12550758563) (lf 12550758563)) (lf 14027448519) (lf 1007707) (lf 125356808634426))) (node (node (node (lf 1433745) (lf 792723702625468452) (lf 1433745) (lf 1433745)) (lf 12819308711) (lf 12913288357382577569822) (lf 3162411)) (node (node (lf 120409073901723) (lf 8559955859918876213260) (lf 120409073901723) (lf 120409073901723)) (lf 17114325151) (lf 131407143297191) (lf 3482023)) (node (node (lf 11208532131) (lf 6493992588950267789338) (lf 11208532131) (lf 11208532131)) (lf 119311039013063) (lf 1007735) (lf 8412580074508629049372)) (node (node (lf 103915460059277) (lf 1044936280431722544) (lf 103915460059277) (lf 103915460059277)) (lf 14027432137) (lf 14093884496544902529086) (lf 116561655005256)))) (node (node (node (node (lf 1335429) (lf 125358553464916) (lf 1335429) (lf 1335429)) (node (lf 4228243499) (lf 999913478834339920) (lf 4228243499) (lf 4228243499)) (lf 119311307530389) (lf 3449251)) (node (node (lf 11879587985) (lf 1103503966308384816) (lf 11879587985) (lf 11879587985)) (lf 34638576050203) (lf 140752388292768) (lf 3309887)) (node (node (lf 103914654638221) (lf 828750302298767380) (lf 103914654638221) (lf 103914654638221)) (lf 1597507) (lf 136904835899593) (lf 3539327)) (node (node (lf 1026915284114751620) (lf 891813892027105312) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14698504387) (lf 2040053) (lf 7379562415175108132908))) (node (node (node (lf 11074117765) (lf 134702523580428) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 999917870841004100) (lf 1450033) (lf 1450033)) (lf 14564368585) (lf 3293455)) (node (node (lf 12013756563) (lf 134705744511044) (lf 12013756563) (lf 12013756563)) (lf 12685107373) (lf 13134550210374361710628) (lf 3195211)) (node (node (lf 6375596055) (lf 936849887495585812) (lf 6375596055) (lf 6375596055)) (lf 6912811079) (lf 130857723248810) (lf 119860189937736)) (node (node (lf 1333122667527847972) (lf 936849888569327652) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 1695823) (lf 1693419988264484952) (lf 126455380754476))) (node (node (node (lf 112711552966797) (lf 1103472078725873686) (lf 112711552966797) (lf 112711552966797)) (lf 1532083) (lf 122060489179290) (lf 3440925)) (node (node (lf 10604437650) (lf 6051198665889813790732) (lf 10604437650) (lf 10604437650)) (lf 140200686117051) (lf 128108608643239) (lf 3318163)) (node (node (lf 1297071879269629968) (lf 828759098526138390) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 5436416071) (lf 69826438291503) (lf 1884262)) (node (node (lf 26941055131661) (lf 972878685722574886) (lf 26941055131661) (lf 26941055131661)) (lf 14966972619) (lf 893021) (lf 8486421113790339317824))) (node (node (node (lf 1695919) (lf 1103490771363348516) (lf 1695919) (lf 1695919)) (lf 16577405079) (lf 17114587343) (lf 3309867)) (node (node (lf 981886983818403986) (lf 7305604284502109274124) (lf 981886983818403986) (lf 981886983818403986)) (lf 175926223028272) (lf 9076843046387410583718) (lf 3424633)) (node (node (lf 11476983971) (lf 891813891624452122) (lf 11476983971) (lf 11476983971)) (lf 118761216090310) (lf 1007699) (lf 8043699236229295472668)) (node (node (lf 103915728511117) (lf 7969885249331675054128) (lf 103915728511117) (lf 103915728511117)) (lf 941365585509941392) (lf 140203773386943) (lf 126457259802696)))) (node (node (node (node (lf 1597603) (lf 139652204838996) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 891817184522174526) (lf 7449600047) (lf 7449600047)) (lf 134154915848340) (lf 3260681)) (node (node (lf 1204243) (lf 134703463465030) (lf 1204243) (lf 1204243)) (lf 105016045559979) (lf 15504023779) (lf 3440961)) (node (node (lf 846764701413228684) (lf 6493992585651732906004) (lf 846764701413228684) (lf 846764701413228684)) (lf 13624729795) (lf 1117020816129425608) (lf 125354795368476)) (node (node (lf 1368103) (lf 7969741127546529169444) (lf 1368103) (lf 1368103)) (lf 44535388921869) (lf 8121147495) (lf 105564659515436))) (node (node (node (lf 1155085) (lf 1103464382010146836) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 1071984262045827140) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 136354006204616) (lf 3227925)) (node (node (lf 1946329093) (lf 1103503967784779846) (lf 1946329093) (lf 1946329093)) (lf 12684992669) (lf 130307766132901) (lf 3211601)) (node (node (lf 12819112095) (lf 1044916484390289428) (lf 12819112095) (lf 12819112095)) (lf 127007486189767) (lf 1941613) (lf 139651399532616)) (node (node (lf 1342104577880973346) (lf 8560181053094384680996) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 7449747535) (lf 141303956185273) (lf 8412634134196832010298))) (node (node (node (lf 918828892453732493) (lf 1103496267982045206) (lf 918828892453732493) (lf 918828892453732493)) (lf 12550824083) (lf 6241869901) (lf 3277089)) (node (node (lf 10404368998033204142098) (lf 828743704692031500) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200686117039) (lf 135805324288199) (lf 3457381)) (node (node (lf 10805813393) (lf 8560081966206000955414) (lf 10805813393) (lf 10805813393)) (lf 57729796874309) (lf 17114718439) (lf 7527046286976412385308)) (node (node (lf 11068262641749675245580) (lf 936839987327434790) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 16040845519) (lf 2105533) (lf 8486529200181396406336))) (node (node (node (lf 2214731789) (lf 1103478676869480486) (lf 2214731789) (lf 2214731789)) (lf 12819161239) (lf 14967054545) (lf 3309873)) (node (node (lf 18143888236557) (lf 6494001588452941152268) (lf 18143888236557) (lf 18143888236557)) (lf 106115691389105) (lf 57731273498697) (lf 3187075)) (node (node (lf 15235113123) (lf 936833390257668122) (lf 15235113123) (lf 15235113123)) (lf 1663051) (lf 679987) (lf 8043735265026314502172)) (node (node (lf 6936768500368374268044) (lf 108863999754308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 745555) (lf 1153061708313116862) (lf 116561923440716)))) (node (node (node (node (lf 172037) (lf 136354743648356) (lf 172037) (lf 172037)) (node (lf 16040468655) (lf 936857579513495620) (lf 16040468655) (lf 16040468655)) (lf 6375923735) (lf 3244301)) (node (node (lf 1812127763) (lf 134706147819630) (lf 1812127763) (lf 1812127763)) (lf 105015911211163) (lf 15504007363) (lf 3227973)) (node (node (lf 2214846491) (lf 7969741118750436147220) (lf 2214846491) (lf 2214846491)) (lf 15235375299) (lf 16040960203) (lf 109962706092076)) (node (node (lf 15503581351) (lf 828759099465662500) (lf 15503581351) (lf 15503581351)) (lf 114912724082829) (lf 974951) (lf 9150503889449974857772))) (node (node (node (lf 86321394720901) (lf 1103478675661520916) (lf 86321394720901) (lf 86321394720901)) (node (lf 105564995961004) (lf 8560262136579375169606) (lf 105564995961004) (lf 105564995961004)) (lf 104576584816600607743361050) (lf 3227927)) (node (node (lf 117108525670533) (lf 1103512764549021776) (lf 117108525670533) (lf 117108525670533)) (lf 69823350956079) (lf 1892455) (lf 3391829)) (node (node (lf 14966579355) (lf 8781623037976501747732) (lf 14966579355) (lf 14966579355)) (lf 126457663258823) (lf 1941733) (lf 119860995244116)) (node (node (lf 11611234467) (lf 7305703377987562766374) (lf 11611234467) (lf 11611234467)) (lf 6375989319) (lf 9445854497302812360888) (lf 8412670162993851039802))) (node (node (node (lf 647199) (lf 1103478676466827296) (lf 647199) (lf 647199)) (lf 20669825044) (lf 6241755165) (lf 3227943)) (node (node (lf 102814874558611) (lf 7453151215494289850380) (lf 102814874558611) (lf 102814874558611)) (lf 17114325179) (lf 131407143526567) (lf 3244399)) (node (node (lf 1335331) (lf 828750302701420570) (lf 1335331) (lf 1335331)) (lf 7047028805) (lf 17114718383) (lf 8043618171436002656284)) (node (node (lf 97318390292621) (lf 891813892698193962) (lf 97318390292621) (lf 97318390292621)) (lf 1513254010252492816) (lf 140753864851644) (lf 139650862661696))) (node (node (node (lf 401425) (lf 1103509463195516966) (lf 401425) (lf 401425)) (lf 1107989974287270054) (lf 14966988961) (lf 3473717)) (node (node (lf 10478164982626875818004) (lf 8560081960708442816524) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115557105825) (lf 7047274569) (lf 3441021)) (node (node (lf 368677) (lf 8560027928508030550048) (lf 368677) (lf 368677)) (lf 1486237360290627659) (lf 2007219) (lf 8412697168098940895260)) (node (node (lf 8707709974640019669132) (lf 127555697705028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14698569923) (lf 17249067201) (lf 8486529206778466173004))))) (node (node (node (node (node (lf 548899) (lf 139651667968076) (lf 548899) (lf 548899)) (node (lf 4228259887) (lf 1071965575314260038) (lf 4228259887) (lf 4228259887)) (lf 12544200349672429731908) (lf 3195139)) (node (node (lf 10805715085) (lf 1103490772168654896) (lf 10805715085) (lf 10805715085)) (lf 16711688377) (lf 17248690337) (lf 3440955)) (node (node (lf 103914386186381) (lf 828747003763834900) (lf 103914386186381) (lf 103914386186381)) (lf 9445602264933595545760) (lf 136904835916005) (lf 3383707)) (node (node (lf 125905692565637) (lf 828759099197227040) (lf 125905692565637) (lf 125905692565637)) (lf 14698520779) (lf 1859763) (lf 136349911810076))) (node (node (node (lf 4630618117) (lf 1103463281961631756) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 972891874627551300) (lf 16040452263) (lf 16040452263)) (lf 8120901717) (lf 3211535)) (node (node (lf 10403111059) (lf 134703462531140) (lf 10403111059) (lf 10403111059)) (lf 846779546229620890) (lf 59930162274341) (lf 3293511)) (node (node (lf 4228112411) (lf 101165002424340) (lf 4228112411) (lf 4228112411)) (lf 97926090784102505085681668) (lf 16040681643) (lf 1572928)) (node (node (lf 401445) (lf 8560081973902582349860) (lf 401445) (lf 401445)) (lf 1062963875027697804) (lf 2089207) (lf 125355869110316))) (node (node (node (lf 95118293049477) (lf 1103492969312894996) (lf 95118293049477) (lf 95118293049477)) (lf 483379) (lf 120410684874907) (lf 3244315)) (node (node (lf 116558702747780) (lf 5534689831825006821388) (lf 116558702747780) (lf 116558702747780)) (lf 12953575611) (lf 108203214782563847118798918) (lf 3359067)) (node (node (lf 35736342732817) (lf 6494001593950499291158) (lf 35736342732817) (lf 35736342732817)) (lf 57729259987013) (lf 15906480301) (lf 1785946)) (node (node (lf 837765199746654370) (lf 891813892429758502) (lf 837765199746654370) (lf 837765199746654370)) (lf 14966989007) (lf 1007675) (lf 9371972912422530613306))) (node (node (node (lf 1695889) (lf 134702523777060) (lf 1695889) (lf 1695889)) (lf 12819308695) (lf 14967070927) (lf 3195179)) (node (node (lf 837756402579759250) (lf 8781316788803793485836) (lf 837756402579759250) (lf 837756402579759250)) (lf 9371810785588751483038) (lf 135805189808295) (lf 3252619)) (node (node (lf 11476967587) (lf 8560027925209495666714) (lf 11476967587) (lf 11476967587)) (lf 128107132035271) (lf 974947) (lf 105563585773596)) (node (node (lf 103915728511141) (lf 891809487940780080) (lf 103915728511141) (lf 103915728511141)) (lf 114912724066449) (lf 14093884496544902398014) (lf 8486529204579442917448)))) (node (node (node (node (lf 1597573) (lf 9371972926716181774420) (lf 1597573) (lf 1597573)) (node (lf 7449468971) (lf 1044949475108126800) (lf 7449468971) (lf 7449468971)) (lf 134154915848402) (lf 3178761)) (node (node (lf 14027071633) (lf 1103509463866605616) (lf 14027071633) (lf 14027071633)) (lf 11585104751532957909034) (lf 140752388227232) (lf 3350935)) (node (node (lf 103914386137229) (lf 720657308803399700) (lf 103914386137229) (lf 103914386137229)) (lf 4765294659) (lf 1117020816129425608) (lf 105563585773596)) (node (node (lf 125355399856260) (lf 6494001601647080685604) (lf 125355399856260) (lf 125355399856260)) (lf 981897982156300482) (lf 2007269) (lf 7527136367765052981292))) (node (node (node (lf 11074183301) (lf 1103490769752735756) (lf 11074183301) (lf 11074183301)) (node (lf 3288719405) (lf 1044953867785797700) (lf 3288719405) (lf 3288719405)) (lf 16711885013) (lf 3326223)) (node (node (lf 14161240211) (lf 134706147213380) (lf 14161240211) (lf 14161240211)) (lf 12685107357) (lf 13134568224772871192612) (lf 3244363)) (node (node (lf 6375858207) (lf 999900282278887444) (lf 6375858207) (lf 6375858207)) (lf 12027736546106405347394) (lf 130857723052202) (lf 125357748158536)) (node (node (lf 1400875) (lf 1044936279626416164) (lf 1400875) (lf 1400875)) (lf 5436465227) (lf 206716307161192) (lf 136350985551916))) (node (node (node (lf 774704907479523460) (lf 1103478675795738646) (lf 774704907479523460) (lf 774704907479523460)) (lf 1466531) (lf 120410617757850) (lf 3178785)) (node (node (lf 1269787) (lf 6124985642184786214924) (lf 1269787) (lf 1269787)) (lf 12953575599) (lf 135805726957799) (lf 3514795)) (node (node (lf 106113677910173) (lf 7305703369191469744150) (lf 106113677910173) (lf 106113677910173)) (lf 5973286983) (lf 1648378493358686254) (lf 2031736)) (node (node (lf 59926672416811) (lf 999900283486847014) (lf 59926672416811) (lf 59926672416811)) (lf 16040714443) (lf 208915397443676) (lf 112163071557696))) (node (node (node (lf 113261375897744) (lf 1103509463061299236) (lf 113261375897744) (lf 113261375897744)) (lf 12819259559) (lf 17114587295) (lf 3391789)) (node (node (lf 981886983952621714) (lf 828750301761896460) (lf 981886983952621714) (lf 981886983952621714)) (lf 175926223028256) (lf 9076870067985174806694) (lf 3449251)) (node (node (lf 12013854883) (lf 936849887898239002) (lf 12013854883) (lf 12013854883)) (lf 127557309112518) (lf 1007667) (lf 8412634117704157593628)) (node (node (lf 130304007577741) (lf 8191246178216592326704) (lf 130304007577741) (lf 130304007577741)) (lf 1728595) (lf 1153061708850118878) (lf 136352864600136)))) (node (node (node (node (lf 106663500726404) (lf 125358956118106) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879702699) (lf 972881979022803006) (lf 11879702699) (lf 11879702699)) (lf 6376071239) (lf 3326217)) (node (node (lf 1543675923) (lf 134704134553680) (lf 1543675923) (lf 1543675923)) (lf 105016045559963) (lf 1876195) (lf 3522881)) (node (node (lf 846763051944411276) (lf 828752501322055700) (lf 846763051944411276) (lf 846763051944411276)) (lf 14161600707) (lf 136355080093896) (lf 1277980)) (node (node (lf 1324114368627269666) (lf 8560036937906308562980) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 42336231399437) (lf 991351) (lf 7822338316140471222316))) (node (node (node (lf 9887652997286160605188) (lf 1103469879568367636) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 106114751783085) (lf 7969930297422576746566) (lf 106114751783085) (lf 106114751783085)) (lf 1794139) (lf 3277077)) (node (node (lf 5704491029) (lf 1103509465343000646) (lf 5704491029) (lf 5704491029)) (lf 864795044787617948) (lf 1099008067021611234) (lf 3244369)) (node (node (lf 14966595743) (lf 7674755343157132083220) (lf 14966595743) (lf 14966595743)) (lf 113263121064130) (lf 7315693645) (lf 125358016593996)) (node (node (lf 102816082665643) (lf 8560226089090658467876) (lf 102816082665643) (lf 102816082665643)) (lf 5302214727) (lf 141303956054201) (lf 8486421110491804434490))) (node (node (node (lf 253969) (lf 1103500666028621846) (lf 253969) (lf 253969)) (lf 20669939748) (lf 6241869853) (lf 3326241)) (node (node (lf 10404369013426501148690) (lf 7010429357724455305228) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140200686117023) (lf 135805324288167) (lf 3539301)) (node (node (lf 12953329821) (lf 101165136642070) (lf 12953329821) (lf 12953329821)) (lf 5436416069) (lf 16040911055) (lf 7822194192156302082076)) (node (node (lf 11068532859376786292772) (lf 972868784883269670) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1712209) (lf 2007277) (lf 125357211287616))) (node (node (node (lf 3288473613) (lf 134702523793446) (lf 3288473613) (lf 3288473613)) (lf 16577454231) (lf 17248805081) (lf 3375413)) (node (node (lf 15944730714125) (lf 828753600296828940) (lf 15944730714125) (lf 15944730714125)) (lf 106115691389089) (lf 7047274597) (lf 3219847)) (node (node (lf 8338730055520019054755) (lf 1044919782925172762) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 50033081294923) (lf 2023669) (lf 8412670146501176623132)) (node (node (lf 8707709976289488486564) (lf 111063023042628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14698586323) (lf 1148553160883421374) (lf 9371900864724097204300)))) (node (node (node (node (lf 303109) (lf 139653278580836) (lf 303109) (lf 303109)) (node (lf 11745452199) (lf 972886377069330500) (lf 11745452199) (lf 11745452199)) (lf 12618104422856315781190) (lf 3260685)) (node (node (lf 10134659219) (lf 134702925643838) (lf 10134659219) (lf 10134659219)) (lf 102816351084699) (lf 15504007331) (lf 3342661)) (node (node (lf 2214846487) (lf 8560036929110215540756) (lf 2214846487) (lf 2214846487)) (lf 46734412161093) (lf 16040960171) (lf 1409068)) (node (node (lf 126455515504802) (lf 7010555471708161441828) (lf 126455515504802) (lf 126455515504802)) (lf 130305886871693) (lf 17114800375) (lf 8043735273822407524396))) (node (node (node (lf 112709673787525) (lf 792714906532446228) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318457409680) (lf 8781623065464292442182) (lf 97318457409680) (lf 97318457409680)) (lf 104576584825607806998102042) (lf 3277079)) (node (node (lf 85771907383428) (lf 1103503968992739416) (lf 85771907383428) (lf 85771907383428)) (lf 69823350956063) (lf 61029942616135) (lf 3490133)) (node (node (lf 12819095703) (lf 828747003898052630) (lf 12819095703) (lf 12819095703)) (lf 126457663250626) (lf 1941709) (lf 125358553464916)) (node (node (lf 12550774955) (lf 7969786164642314584102) (lf 12550774955) (lf 12550774955)) (lf 7449731143) (lf 9445854497302812229816) (lf 116560715481146))) (node (node (node (lf 647215) (lf 1103509462792863776) (lf 647215) (lf 647215)) (lf 12819308723) (lf 1826911) (lf 3260711)) (node (node (lf 120407060603027) (lf 7674512144379207122956) (lf 120407060603027) (lf 120407060603027)) (lf 140200551866543) (lf 127008828350631) (lf 3260783)) (node (node (lf 2617548835) (lf 720660607338283034) (lf 2617548835) (lf 2617548835)) (lf 5973352521) (lf 140203773452495) (lf 8412553052910864777244)) (node (node (lf 130304007577771) (lf 101166881472560) (lf 130304007577771) (lf 130304007577771)) (lf 114912858317001) (lf 2089087) (lf 8412634141893413404744))) (node (node (node (lf 663569) (lf 1103478677137915946) (lf 663569) (lf 663569)) (lf 1107989974287270038) (lf 17248805025) (lf 3506485)) (node (node (lf 88521223397525) (lf 101164465553420) (lf 88521223397525) (lf 88521223397525)) (lf 106115288670369) (lf 66527500738633) (lf 3473789)) (node (node (lf 6778363941) (lf 6494001599448057430048) (lf 6778363941) (lf 6778363941)) (lf 1486237360290619458) (lf 2023651) (lf 119857237147676)) (node (node (lf 8707709976289488437388) (lf 909835988728627270) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14698569875) (lf 2105593) (lf 125358016593996))))) (node (node (node (node (node (lf 1161964990027153412) (lf 8412697198885266473044) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7449485359) (lf 936859785516154954) (lf 7449485359) (lf 7449485359)) (lf 12544200349672429731860) (lf 3227907)) (node (node (lf 11879456909) (lf 1103496269726875696) (lf 11879456909) (lf 11879456909)) (lf 16644571321) (lf 140752388292816) (lf 3162431)) (node (node (lf 88521223348365) (lf 693635711039127572) (lf 88521223348365) (lf 88521223348365)) (lf 9445602264933595480224) (lf 128108608659657) (lf 3408255)) (node (node (lf 94569074278532) (lf 8560081971703559094304) (lf 94569074278532) (lf 94569074278532)) (lf 13893198019) (lf 1728691) (lf 139648446742556))) (node (node (node (lf 4630683653) (lf 1103473177566429196) (lf 4630683653) (lf 4630683653)) (node (lf 16040583343) (lf 999913472794427460) (lf 16040583343) (lf 16040583343)) (lf 8120901705) (lf 3244303)) (node (node (lf 12013723795) (lf 134704133701700) (lf 12013723795) (lf 12013723795)) (lf 855786745484361882) (lf 13134568226422340206660) (lf 3342663)) (node (node (lf 6375596059) (lf 891813891221798932) (lf 6375596059) (lf 6375596059)) (lf 97926681079912863791333380) (lf 15235375275) (lf 112163608428616)) (node (node (lf 860197) (lf 101166076166180) (lf 860197) (lf 860197)) (lf 129756131049612) (lf 2023655) (lf 9150611975841031946284))) (node (node (node (lf 112710479093893) (lf 1103496267847827476) (lf 112710479093893) (lf 112710479093893)) (lf 417827) (lf 122060489244874) (lf 3277083)) (node (node (lf 1237015) (lf 5682263784414951669772) (lf 1237015) (lf 1237015)) (lf 106115691405487) (lf 131407277777123) (lf 3391835)) (node (node (lf 10625612834976808796176) (lf 828753600967917590) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 4899528773) (lf 1957999) (lf 1867876)) (node (node (lf 1417261) (lf 909828290939273254) (lf 1417261) (lf 1417261)) (lf 16040730831) (lf 1007725) (lf 136351925076026))) (node (node (node (lf 1433759) (lf 1103486373316771876) (lf 1433759) (lf 1433759)) (lf 12416508055) (lf 17114587355) (lf 3244331)) (node (node (lf 981871590655615122) (lf 828747003226963980) (lf 981871590655615122) (lf 981871590655615122)) (lf 1581121) (lf 9076870068535266394310) (lf 3375481)) (node (node (lf 12013838499) (lf 828753601236353050) (lf 12013838499) (lf 12013838499)) (lf 128107668906183) (lf 974931) (lf 8412616103305648078876)) (node (node (lf 97318390243469) (lf 936845484885573680) (lf 97318390243469) (lf 97318390243469)) (lf 14027432081) (lf 140204310388959) (lf 125357748158536)))) (node (node (node (node (lf 1335443) (lf 126458065109076) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 1044953873154637912) (lf 4228243495) (lf 4228243495)) (lf 1098997070630109332) (lf 3211529)) (node (node (lf 14027202705) (lf 1103512762401538096) (lf 14027202705) (lf 14027202705)) (lf 11585104751532957909018) (lf 140751985574048) (lf 3375425)) (node (node (lf 720662262378037388) (lf 7305631310497920057364) (lf 720662262378037388) (lf 720662262378037388)) (lf 5033730115) (lf 136355080093924) (lf 112160655638556)) (node (node (lf 1026915284114751620) (lf 828753601907441700) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1679437) (lf 2007253) (lf 7822284272944942678060))) (node (node (node (lf 90169886736517) (lf 1103509461450686476) (lf 90169886736517) (lf 90169886736517)) (node (lf 4362477615) (lf 1071975465952673860) (lf 4362477615) (lf 4362477615)) (lf 136903762026697) (lf 3178773)) (node (node (lf 7748434236364146507923) (lf 1103496271203270726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953559213) (lf 13134568226422339960868) (lf 3342667)) (node (node (lf 10805829787) (lf 1044936278552674324) (lf 10805829787) (lf 10805829787)) (lf 113812943986883) (lf 129757540335786) (lf 1638472)) (node (node (lf 10994520702001000833058) (lf 891802890871013412) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5436465223) (lf 206716307161176) (lf 139649520484396))) (node (node (node (lf 918820095555379332) (lf 134700241289238) (lf 918820095555379332) (lf 918820095555379332)) (lf 1466515) (lf 999919527894007962) (lf 3211553)) (node (node (lf 50031738724379) (lf 6272559594774731063308) (lf 50031738724379) (lf 50031738724379)) (lf 12953575583) (lf 131407277777095) (lf 3391845)) (node (node (lf 10805829789) (lf 7969786155846221561878) (lf 10805829789) (lf 10805829789)) (lf 7047028807) (lf 13503584176538181550126) (lf 2080894)) (node (node (lf 24741897609229) (lf 1044936279760633894) (lf 24741897609229) (lf 24741897609229)) (lf 14966972615) (lf 2105589) (lf 116561118134336))) (node (node (node (lf 1187857) (lf 1103512761596231716) (lf 1187857) (lf 1187857)) (lf 12819259543) (lf 140202699612319) (lf 3457325)) (node (node (lf 1286173) (lf 720652910756888588) (lf 1286173) (lf 1286173)) (lf 175926222913568) (lf 1908841) (lf 3473785)) (node (node (lf 15235080355) (lf 999900282681540634) (lf 15235080355) (lf 15235080355)) (lf 127557845983430) (lf 811091) (lf 112160655638556)) (node (node (lf 103915460010125) (lf 8560181059691454447664) (lf 103915460010125) (lf 103915460010125)) (lf 696403) (lf 1153061708850118846) (lf 8043735291414593568844)))) (node (node (node (node (lf 1089541) (lf 136354072559706) (lf 1089541) (lf 1089541)) (node (lf 11879702695) (lf 1044939574134472766) (lf 11879702695) (lf 11879702695)) (lf 6376071191) (lf 3178765)) (node (node (lf 1812111379) (lf 134704671424600) (lf 1812111379) (lf 1812111379)) (lf 105015911276715) (lf 15369789603) (lf 3547567)) (node (node (lf 846764701413179532) (lf 6494001592850987663380) (lf 846764701413179532) (lf 846764701413179532)) (lf 15235342531) (lf 136355080077512) (lf 139648446742556)) (node (node (lf 11745419427) (lf 6494019616045590200356) (lf 11745419427) (lf 11745419427)) (lf 44535388872717) (lf 8523800679) (lf 8043699245025388494892))) (node (node (node (lf 9887797112474236461060) (lf 1103472078591655956) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 106114751766673) (lf 8560226107782356140102) (lf 106114751766673) (lf 106114751766673)) (lf 52232909840411) (lf 3326229)) (node (node (lf 10182981046450943836164) (lf 1103512763877933126) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1564735) (lf 1099005867797004452) (lf 3260753)) (node (node (lf 10671579287) (lf 7969930269934786052116) (lf 10671579287) (lf 10671579287)) (lf 1035941177416278210) (lf 7315693613) (lf 1671244)) (node (node (lf 11745468587) (lf 828755801064947750) (lf 11745468587) (lf 11745468587)) (lf 6375989323) (lf 136904835801273) (lf 112162668904506))) (node (node (node (lf 385041) (lf 1103509462121775126) (lf 385041) (lf 385041)) (lf 20669939732) (lf 6241820749) (lf 3162407)) (node (node (lf 102815008792731) (lf 666609715228344332) (lf 102815008792731) (lf 102815008792731)) (lf 12819325103) (lf 128108608413863) (lf 3408231)) (node (node (lf 12953329809) (lf 999900282413105174) (lf 12953329809) (lf 12953329809)) (lf 57730333745221) (lf 16040911023) (lf 8412490002516081475612)) (node (node (lf 11068532859376786243596) (lf 828759099868315690) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 12396576851988690042896) (lf 2007229) (lf 126456722931776))) (node (node (node (lf 5435957261) (lf 134701315031078) (lf 5435957261) (lf 5435957261)) (lf 16577257623) (lf 14967054497) (lf 3391797)) (node (node (lf 18143888187405) (lf 8560036924712169029644) (lf 18143888187405) (lf 18143888187405)) (lf 106115691323553) (lf 66527500755017) (lf 3391869)) (node (node (lf 1351717) (lf 8560226083593100328986) (lf 1351717) (lf 1351717)) (lf 12175256455500821782594) (lf 2007267) (lf 116558702215196)) (node (node (lf 8707655931444491223180) (lf 114361557975108) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14295916739) (lf 17249067257) (lf 8412697194487219961932)))) (node (node (node (node (lf 565253) (lf 136354877866086) (lf 565253) (lf 565253)) (node (lf 12819226795) (lf 1044943972181000260) (lf 12819226795) (lf 12819226795)) (lf 12618104422856315781142) (lf 3293453)) (node (node (lf 10403094675) (lf 1103490773108179006) (lf 10403094675) (lf 10403094675)) (lf 855787295844221098) (lf 1859779) (lf 3162439)) (node (node (lf 4228128799) (lf 828759098391920660) (lf 4228128799) (lf 4228128799)) (lf 55530505183301) (lf 15906463915) (lf 139649520484396)) (node (node (lf 319525) (lf 792723698934480932) (lf 319525) (lf 319525)) (lf 130306155323533) (lf 16712130791) (lf 8412670155297269645356))) (node (node (node (lf 95118293082253) (lf 134702523645972) (lf 95118293082253) (lf 95118293082253)) (node (lf 105564995960976) (lf 8560226109981379395658) (lf 105564995960976) (lf 105564995960976)) (lf 122610245066955) (lf 3293463)) (node (node (lf 116558702747794) (lf 1103509466550960216) (lf 116558702747794) (lf 116558702747794)) (lf 11732417495893935505438) (lf 61029942616103) (lf 3539285)) (node (node (lf 14966579351) (lf 6125057705276382412822) (lf 14966579351) (lf 14966579351)) (lf 1646665) (lf 1941677) (lf 1736788)) (node (node (lf 11745452195) (lf 8560081975002093977638) (lf 11745452195) (lf 11745452195)) (lf 7449862223) (lf 9445854496202495295672) (lf 9371900854828492554298))) (node (node (node (lf 1216014783430770704) (lf 1103473179177041956) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 12416606375) (lf 8523604059) (lf 3309863)) (node (node (lf 120409073885339) (lf 7969660049559096819724) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866527) (lf 135805726941383) (lf 3285391)) (node (node (lf 2885984291) (lf 7305631313796454940698) (lf 2885984291) (lf 2885984291)) (lf 7047094345) (lf 140203773452463) (lf 102265050841116)) (node (node (lf 103915460059301) (lf 891813893100847152) (lf 103915460059301) (lf 103915460059301)) (lf 14027448525) (lf 69826438225983) (lf 112163608428616))) (node (node (node (lf 3288604689) (lf 134702523875376) (lf 3288604689) (lf 3288604689)) (lf 1107986675349635222) (lf 17248755921) (lf 3522869)) (node (node (lf 88521223397517) (lf 891813890684928012) (lf 88521223397517) (lf 88521223397517)) (lf 141300197695665) (lf 8121032805) (lf 3506557)) (node (node (lf 827429) (lf 828753601639006240) (lf 827429) (lf 827429)) (lf 120410416455883) (lf 2023635) (lf 8486529180390187106332)) (node (node (lf 1433647) (lf 936857586492899398) (lf 1433647) (lf 1433647)) (lf 981901281160872082) (lf 17249018049) (lf 9371972922318135263308))))))
set_option maxRecDepth 524288 in
private def p22166 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x49c35446ff87660f6237cc5f714cd1bde04e80ca850316dc28a427984f21604140465d8422197237ac07d16791bce1d883da8ddb170452546e58b1629b2371c11d16b91b861d78b328dbf171456c46d9805a061a21ec5c3087917862e085e0851b1714146443b8b8610ea21cc5c308710a462e28290851f171414745e38b82178a368c6ed0da11b3637c86f68cdb1be433640078dca001a319c6e50c651aa63798b2a8d2f1bcc35446958d2e1a5233fc6970cfd19c634b86708d7b1b3435e46d38dc61b6235cc6e30da51a3634686b88d3b1a3434e46cb8d961b82364c6df0d911b0e36f86c28ca71b7c32946058dea181234cc6f50d31173638085cc8dfb1bfc2e646f78dee173237dc6fd0b99181e37d85cc800f181c00346058c0a001a5b8c28b024a082c15f4acb81362b2a5b4c11b16d12d2e1e18b4a9553167c5544a898b162a222dfc58b0b7d2a060168a808b73162c2dc44b58b1a12d225bc58d096d12e62c684b88827163c209440f8b1e103a208c58f082116ee2c585ba8b7b162c2de4a6f862629ba5b7c5f90bb52db61138ae096d715042ed4b69812e03c40684b67893e00525b2c39f0909293e30082af149d2d8e2a283a0961304945844a59826a2964157815896c300a405e4669826a11c2323c6690c8d2d7e04683ea8d171b2c34546af8d1a1aba320c6f30c812d7604a80c896b704ec5aa4689826201b2332c06100ca11c2314c6650365017e02f86290dbe1a241604b59811e2d5e1e1806c96ab023c5a9c3c500d92b46568803896a3086c11f46358dbe18d25a7c2e9028d188e04481168b37017c2cd8622969b1a7c3064b4b86ca2d2626b833a95fb2bf40a54b4786220df25a2c08f16812d0e35086ab8dea1aaa5a0c21500d92cfe10b806c967b0d541eb4b3b80ca01ac11e4b3987a611c2315c0190071153e02f862b0d961b842a74b3780ca08fa59ac3ad06222cce1a5832c8c5b18b402f4b3180c2019c11e4b2f8c221ad2596c05f0c521b7c34482be9657188c02f42c385160b0a594c2b705052c9e00f835b00612b0e02f8ac302952c96033823e9647026c091828b01a22c2431d86449593001c02f8ac90c0919ae365866a9643032c09e827a963f0ec45304b1d827e032a58dc2f5050d2c6604e8b168d371b9434d4b178262032a353c68d0d4d2b46568805e962b00ac0f08b1382ca061a312c62500bd2c4617e828694c3017c1ed8a610c452c3e1318306961b01c401a80311617184430d4b0981360322583c28b035d2bee10c82e48cc3019c57d41ab835619843774b05813e045a581c23105dd2c0615c82ea8d071be43414aff80f204740a380c915fb18ec32846698dbe19a257dc061047d2be6045823e95ef1ae434686208c3f19ac365861e95eb022c579c217047d2b5e04381e715ad2bc6375869295df16b4576c5cd0dd21be437b46618dc61982575c5910b591b1e37c86c695d30d941f546eb8dda1baa573c62b00bd1aee37c86ba95cb091412b4ae382aa0c1a382c24504a91c0e3828703154918c631886f50c1d2b861e3806c95b3091456c465d8c52197402f854903292b7e0d8866580be2b2433246638de6198a56ec1610986065232dc6e50cb52b6e32886118dca184256cc2550d020a3a33bc2550cee16b230cc6f50c312b5e015804c95ab1bd43324ad382aa0c22568c6230de6185a313c62700bd2b3e02f832d0c4e1a8e37286a28ce70f0403646098c12017a31dc6e50c751826314863d019108ce02f862b046618243394acd8056061a31cc6f30c712ad602f8ab50c192b2e09180c88caf1bcc32b46438dea190a34fc6f30d3d2b2637a8624958f0bdc1724ac58c9a0522561cab50c992b060308238957f18e4379860c957b193c55dc6f50c61197e304865e95730864043823c8323197c02f86090c5506260c4800b03212ade05280ec956b1bcc3114ab384462ac60b1819c955f00340098186955b0f3c2384a4b8b22292a555c3cf090d2a7e03482e4881b163c2064681953e1a020b6c16d02de1622548c2b115212aa62c5842f0a1216e2553c58f0bb52a962c885e4952f2a5c34046778dd2180e37c86768b37180c35883d8883b166c195841c954716842c585ff050a16f233cc169002917962e085e48c1719e4176860b0d252a863818a9f8e0a19d254ec25714e317345388678953716742f74a99805a062a362c7050d892a5e38286e6952b055424746c18e0a1b02325c64b15271bb433c4a9182a201040894a8f843e0712546c53d070a0e82545c58d08192a262fb85ba950f108c1f78404950b059c0b282a4950705940ef81c49503028405e4a5d86262972400c80309e220022dfc5fd0b7d29fe15582a48d0f1bcc3434a7d8bf629ee15785da8c7b1b7c31e4a79866e29de26484d30b1129d62578a738b9a1b44538c6ed0df505a60b381690b1129be1e4833494db16e42cf833c94d70f4c0364a6981460ffa533c58b0b3a16f2532c08b14c70bf411f4a618de61ac252fc21b0ac129761e4838c890b12142ed4a5b88f2176a52cc13502b218042ed4a578b9a0bac37b86f90d21295615985da94a705ac0e246cf8b5a12a4374866f8df21b3a0eac1d50b9a19bc37186fc94a315e4527c5450bb511862e18461087a0ee42f04a4d87c20fa40364a4b8b5a178c3738a498e0a1c0a523c0ad01cd29161fb83f90029) (q (ReplayFast.packedGroup 6 0x26860cf89a099b703dc66d460582c2181266dc073006d18ce3198644972303dc5c848f1804201cc4784cd98b0610425dbc49309690bfe17f8bb699af0ab40734a3b8cfe096a482c4371209287651d8a1d06c2287a51dc35906b628ea66ac347069e0d345164cd398d212ba668c34d068e0d2c5124ccf86b20d7450d4a35946a0d5450e47038e062baa17cc2f9177d33362ce85b89997037c12582a098cb11446324b878c06096a4afc34713ed23c607b8b8691d723ac4af80f511e123ae07b80f111d533262c885e0998f0e142944cc58a8a012c1d44aa585722a92661c57f0b0e0a0a660c31106ed32fe3018254997b05fc3824b87806e2e1c05b4a898b3a2a22657c2ad195d32ee00f8031064e1a643074cb986960d544f94c718b420a146384cb7869628025a6c5430bb524fe20c893e93770c345a64991932206944dd4cb598d20952659c699064932c6175870b8d2a1c2a60bc2b3182d32be06f811092fb068c0d4897c995b0aa418349239246068c48b4cab8342067c4cd42bf823e0afa654c5830b0e05d2653c13701951a6e34d86ac994b0f4419b498789ae2ac24c1c9870342260a651c5a50bdd01d610380750c4d328615685da81ab10dc06a4c9f810a03fc0264c9d8636162264dc44314b932661048194992f00b425c4c9582ae0f9c2464c938566044c08b809f01d932461f380430751323e29e8aa6991b2fd42464c8b808232261f383a8990f032c1414c1985523062389c713016a1cf2642c2a90bb5320e2d185ec94f7180453d4c818b4214442dc46bf885e10322b3c5670ad21afa631c5a505a2318a571c5d90ba22b8a63fc1331859304624a8b89182214a263ec385074d31ee24a81b70a5531e62e88381074931de1598545009607e263ac9c3068e2712639c59f18e317fc2dd48f983a223e2564c311159131be1f1848e98db14f41d3490b9216241407988d298d710ac2064c698d7219ea538ca710e09319e37486030e0931961f884068d7f101c12b867f0d7d318e2fd85f09617131c2c44a9d848a2a72315c01900622c2c31544058dfa1012630c21d02d6067262fcb27157e032262ec217156105ce0b881730b11316e1008ae698b33034159804e98af0edc3544c558352273a629c02918a3021c0ed8050989f04e414d80e4989b022c625c13300d9312617e823a988f022c622c13500d9310e1e8833a9883085411e4c3f87860faa61ec21503b230ee0b281c48fd713f43f54c3989ee13c43f347038e061b9a61bc3930722235a61ac5310a7a0e32619c08d010a2372618c43706ed30be01680c0967b009c59e4c2d843e01b2615ca5d185314f4295463186b2100c3188030984f025404d88c68c6318c405b4c25815603b2611c5f90bd9308624d8c1f8b4e16220e4c20102be07240d84c0f8792303a60ec29b151d306e15b81ad053d0906043805084770904031823a95272a4c3494c19858a092c14f4c178096045a60ac4910951031620a8406817f031400480be98270fd42064c1184422a0a607c313066d303604480508dfb1af437e4c0b87ea103a604c3f50821301e02580df022930162c184b48d0b1a145498ae4980706f453f4c01892a14a25ffc385088d2ff610f82e496d716345b54bfb87ea111a5fcc57f088d2fde15585da97d311445f44bf582a6053c0364bf3884a2bb25f8c2b705d92fbe0de852a97db17342b185ae97d706f414f4291848a0a42576caed0b5d2fa61f8843a97cf02140364be58012061a548ca9100d92f8e2ec83a097c304bc0a9844096a704d40468b5297bf00840398bdd0dc618e430b4bdd81ee00d215fc20505d20afa5edc4990a512cb610282e916592b4603a8395004a2b425a6c01f068e0cb45a6803097b32f644f5835913c92f661a3834d13d12f5e09b80a501c92f562a283a6888311045234bd3897a15325e8c21904792e3e01a8b8f02912f3e09480c8979b01dc012839700712e2629d8b889797039407480ad088d2f2611e8bc780d60faa5e2c08f04792d9e2508b669787004405080a3067a137e26c84df0b112c965928158862f0c5c18a85888c53082c1458628860308641798bbe85f70c0417d85da97830f0c19b4bbf811e08fa5dec3b10d512eee09e806c9773003c05e4bb785f2176a5dac01906aa0e5c5d9c03117632c2c01b4baf8d1a0f6a5d6c53d0a5d2eae24a84b4973b0b941568b9c8473086c11c4ba9843608f25d3c06702b12e9604783ea97470bdc5d0c21915f12e7e099815881a3083431340018516082c320866301a200040d940d1851604940684b9d84960a925cdc2f3043208fa5ccc2c900d92e5e10c814116a929ae0a08a6a972b158424c852e972714fc0fd4b6d827a2db25c8c149006e2e3e30c864e96fb0f4c5be4b8d879e0cf2535c22714d52e2e1e7833a971312542974b878c66186a5c2cb2f07ad2e0e09e86f697032b6c0a44b7f879e0cd25bec5eb16b9073e32080d28047073c011428d848a0a325bdc397006d2de61e1833496ef133c19e4b75810a05625b9c44d08e107c60f881ef0bb52b163548ac496bb089c2b04b3d880602da599ca85030d2cae25d833c8c8f034432381b295b30a24068418f82d2063a536c07b06ba1bfa0fbc30d065907ce0fb85d903e5299e29e85da895b29cc256461f8a7e07e2011c02302be00d430f81b09497173434a82ec8e03) (ReplayFast.packedGroup 6 0x370c06e803f0225324e5fa806d007e324a6e1c06d01b211a400a8cc987fa112223cc53f092a14bc1e6858d0566176c6108b9d199206140c18d4700ce155c11282270a2a11e41c680111b8519d622f86749b0716542d64d118b2a16b437486030e0a1f043e4cd110f9111e61c5801501ba0ff4224847508f20cf41b54d1188be1c22664c04b18ee0e1410d823f00c2054c6494c21856607ec0fa803f16a119d633a867f14921bc42f085ad10452e7615984950a7e06f42958b991842037c68882a3044e17ac0a08b9c9843163424a853f037a14ac29783cd19920e3418c8c2099932e6424a853f037a14bc29582b30096349463b838303f6086c0c1823f0116005406d81128e131c246644c21837a0acc1258d8318422d7414f4b99837a3062163c2c7173129ee29f8a7a9b93086c2f74dc786e60e92398c7310e813716212873e8e37108c38d473188461cc2669ccd304a9370e065828704f13706243848f08d62fd23cdc17d0f3513ce279881e883f166420f470b9012114c3f946718ce2075a2f1c70b0bc536fe2cf85fd086233b628485b898df17f42188c6e996b0f9c1ef806c965332d4254449b893633b220fc6c114920fcc22f841f0bca031c5944dbd84b602c4209459b8102166a643c5a7190d36ee06f8d5895ef2bdc1eb4db98d2e185a362c6c50ce91f7e19183210fbd36de02381168ce319c436a4db584422a6a1f2ca9304ad0f761ee83e49b670c5c19e4db18222044c6d7c029018136b62858ccc9b57168c2f746c58d8a10e26cec00b1b3936a6131829e9b4f124c6d2c5410969368e007801307fd36460098d90950f0c7454344b7892612da5f9c59517e5368622e85f0983f044408a808500a12fb62c68493183d2bb65f6867f04aa15b42b48aec9b3f08c41754d9d801e03026c8c00f07fe36426cdc253053d36660658278980b10342e88c049b2f0a84129c25104a600524bcc97905d2268a5f6c6f117d936562918588957b02dc55e81489b2717ec16585f09b23163412884970b11363e0a88306996332c42f14c87858a092c6434d8d82f609526c5c4eb09d236261e883349b0f16342a08ca082d305a40c34d8584960b6c1504d8384960b6c14f4d5b8a8212e268dc5f71ab5342e1548d1b0bf6342a367c6cf0dd215c465f4cb58ad232d26c0c029009934266848c0a9aff31a460a4d7d8b4e12742c44d778b0615fc6bb4d7b808e0ea26bcc1a1139135de0cc84ec9aeb161414f425984b202c42084d7384960b5c14f4d7187ea00b42084d6f8b16092c2d085889adb092c1534d6b8d7233f26b4c45108ae1fda368c67f1ad11a4e36886929ad315a412a4d67810a01326b2c5750aee139a6b1c8d91ac3106c4704d0b8596342a16fc0e305be11242bf85f097e3050c5f84d5f8496169c13f4d5d888a16226adc59d0bd9327618c8c9c947728ec2e64d598552092c16282a08b5f02d42d74d578056013a2d7c5670b5d3556044804e9aa705fc60a456b8cfa19fc35e85cd0ad610226a8c2db0b4a17c25c8cb910811342e68585f09a9f29142064d4d8bee34626a5c13905c90a4606682909a93004400680c087cb0f940364d478b1617f42ed4d45850e2192340c0b1019a0452146c68105192a762e28a9c952f0ae45758a97051920462d184ec8e1320443844aa19542178a6a1c137014a039a6a0c177097116be2d78ce78dd2180c35d8ce69a370b2c68d4d218b82348269fc0b504b52ede2828bb68dfb1bf42044d3d85b209f269dc0b50e2d34e65c386e89a6f2a4c1774d358106166a699c00d031934c62ba85da9a5f04bc1834d2d846e07f268dc5fb1a3534ae27684e90a120cd2694c3e30862121a693c3e5075134960c284b890231bac57547858f0a02d44084d23825e01b2690c6cd0dd22baa68fc2b90dbd347610a823e9a3714942f94d198b3a17c2673c407172315cc12b4b8f80e62e3a314c1250c51287e03f8a1e930701cc5c8497d92fa260a66ac07902910b0e10582c297a70ef45e94bc387a22f0a3f4c3d50fd1304629f8ce6943b335450e47eb8bb2304206ac12701a913c627887ea96f701dc5bd4c3f811e30fa626c21918992f760108bdc980f0ab46034bb580ee2ed2583c20b160d1bce04086f29a2f0ee41be4add841a2b72586c019161933ae1d68cea9a2b04ec5414cdb8042336a67fc21b14c931ee29f8c7a994f02946534c5981123162672c5fb19fd300629d8c008527132c672421f843e0a4a666c5f71999110609d8440953717dc54d4a53843a294a689c0df0895344622485870549343e1e98d0d844201b2685c581053d3426058825a9a0f05542464d05849609ea681c42d0b79340616585ee99ff0b446514cfd89ea05f429b8c1499f7003c004818c99f30e345c44c35986a14aa55fcabf006133de04480529933058464c4cf58bf217c2679c02d01851dae228845908ae1daa61cc7470e6e0c8c39f47e98696286a3f2c7e918721f92678c165031533be1fa844899db127400a4ceb861e0e441bb49a1899e32924c8c99103422682674c53d093e0e0c294427784ee09c40b6858906360052673c1bd03e933962be85770b0605b4671c2170339338653d8158894f14d42534a1f81ee287a5c8c02117212a0e22180e685270a4c5414cdf88fe176a50fc1d10069286e50d835506b628da50dca1b06be287a66ec35b1149))) (q (ReplayFast.packedGroup 6 0x3a9600f88d69d472314750cca7118d3a7e17988d295f32be474dc2fd11a5316e04183da8db7068446680830db61a8c36583bd1d3612ec6308ab1119e088c62d88d50252231474ec26711a53a6e58586e09d33098c4694e97868e235a74acae71d271b2c2a64e9184ca234a747c2ad022d3a3663088ce97a712f41a48207075e2c2c19686a50d962f4a585c30d11ad1a16342828e899b1334585490b856600fc08b481f903e242a745c079028d23de15588f6926b3a2c49a839511b93a2e1cb839111b53a2631d8aca9bfb0f446fe84e300260cf273fc1071ce118ae038862a9a8b162c6a24e718052030a6e1c39112fa29fe35986ab06f125f61c88e228fc3177c3f048b380fa0d7473848b190a222cc458495387a20cf24a4cc6118ba07ea491c8fb135a067c4e748fb8346069c4c748f794fe04e414f47c78f8e370a479c91d12fa23cc47b81a111f523de4a488f691e7068c0d4894517be23ca48ec9231cfe068448e48fb91f62f7c4a9494997be25224cac0ab01c926364c689949d0f06741414e8587de10942034e838856104a498c35f06b624c2740c20b0c1139fe0d181a9122d29562a28a54972b16042c284e695932e5429643e5848a0f9250dc4ef069e286a4c6c1a30352069c4c648ed876a2b2221cc3f3087123ae47588ec9cfb03cc0a442a385520a8a72bc5a30932395a73dc42f082534e627f817f1a722baa66cccd91ab539e615581db04320a9409c806c9cab13fc72a4d258a8634922f1c2b90bc63762737c58d1cdd39d673a88b896bb0f345ae4e7786aa22aa73ac34b116932fe65f85710955159629a85649ce701f403d88869ce300c45d7cbaf0c2939be0f381889cdb15c412a4e6b8b1a162c28b4e598a6e3962734c1550915399e03e8df69ccb050424548b38832105c4594e638b4e0a0a730c4990a55397e0de81c3031518a60bf86289cbb163c52a4e5b84f609fc09e8dd1019539660c085649caf154c2734e5582fe1592729c55319c937ae1e98dea9ca3154c68d4d13870a344a727c3d307962f6a4dfc5a30aa613a24cac9950342067c4d24995932a06944df4d5d8bb2044a5cbcd1b172e2a6a55ec095023a2af234dc30f06f21a6c19348e79aba0a9240fce4f103e239a224c09f014611226f6c2211bd9393e07b88e69c9b0f0c19d495d8bf60b542f8495b890e0234245490988b21b32477c5fd085a16e2474c8e901ea03c447748e991d203dc4ae48ed91b2243c079890891cf23b407888e6903f03d44ad44f9903e13e427f8818903f206c27a881e9c97140440d4e49803a00c2723c01900693916158811282e705cc0e24e4382720a6c5e54e41823a381a71fc173151d38f62d48516958708145614e3b86220ed41964e39803200c271bc06100d20faa71ac42d154538ce5a08c1895fb047457e80c89c631a743104e2f8a8612d2716c2b31c5714fc6a34e298bfa123a713c3c906260cf2712c21b166e297a6d0c53b1b412ca61df8550889b0e1422646cf88ce11222b2c6cf0aca2ca2367c6cf0b59388e1d683d89c430f2c1c64e1f88aa1b3270ec5fd086216e270dc43712cd386615682a10af6328629e8ca09c2f04bc0724e158a8a08ea563c133158d384e00d809701e201e4321c0d30c8600c2708c25f04d236ca615c3131856126419e4e0f812e046c0694bb386b20e545d94cd582423352706c0a51a2918c600d86309c1702241e0839b009e00341c64da1892a14aa55fc2b71b411b8e03c86e300362afa704c2ad0541342e2bf8d0b088d0a3e122828e9c0f01e40a38adb006129ce1a38a28894f29cc2534e058b0a15f413f4beb85562faa701c54319b212e2700cbef037a35d25f7c53f17dd37fe2d384ec9bfb138c6e54a1f8042287a161c125058537ee0258bd49a0f18046834df98a8a3492608c2ab182131f629e8c7c987f0d9461f4bdd80e62f7268cc5f71a312cb608f8b2c9bef0d5400f80309a6f34dc5724df5846e08d40364de98bf237a268cc59d0bda089c68c4df38856122a2afc5a30abe17ba6f8c0b515c92a1e22b8a869bdf11b42464ded811a2b82325c64b15c937ae10d8c4685ab0b54169806c95c717e416985ef04362b8a6f4c46709190f961f28dd89a5b00fc6964de78a56294c276460b848a0ae43054de58afe16040574de388a21b32321c6430c1d138627085889bc30ac40aa811689d7169c2754ddf822e044c04f8c2e9baf005406d8d9695430ae45508704999309146644a2f850e280a4ebc17b1bad26665178a1491f3275c47c899899930ae41474a2f9456177c51740dd81ba33226eec215043614aa560c06715812dee0128b7a97cb04e40764b21801e2f9218cc3190719276e590827e871712541c549d993b20d1c4ed460b8c1609526edc2230339376615c82ec9baf367c54987049bab03642244d118b4e37342c44cab9a2232ac4c74dd382f61c126e8c27f1b9f02a42c44dcd849a3732688c1a51a210e2e1c5852a9b9b093c00a4dcb844a06726e1c9e30342273a688ccab13711ee622f87b898cf16844114c218142028c2c44823849e09ea40bc13305c91f1e0d481a3137119d638282b9051918a66338aea88f30584314438b892a14fc25a853f092a14bc1e68c21173a06140c181770a8e13bc23c853f0566351c688838b102e208c3e387050b3219d2688cd1107170e2c1598bf5002a) (q (ReplayFast.packedGroup 6 0x23142388d608bd301740ff84e1801e067213ac21304ea23521bdc05d1d92017400882131d96239213ace9900b9035626d84e080bb233410488cf041e23542f4829b04ea084447282c100ba23842f58b7307fa11c202ec8cd0412233c10888e50a4a236c10788d50bd20a6c4638289168a237402e8093086e035432486af186e0dea2f4c8cd0406234416081ff04ea083c46a806d0412233c10888e50022003c4128a8f046e2ff412785eb0bd2154c47080a912a63b344624275919a0824467820311a2083c46a821111ca015c0ff8093058220946ca8eeb158e0b9412788c905ce0bcc2918dd104ea2bf44624eeb842223941e688db07a623845a288dd0412233c10788d501260a2414d88c7086e035432486af1dc333ac46b4d95842215644724b458422239416083c7168917a62f48d949dbf04b413288d49d4704ac0938ea29d730ec403e88250d521ac437a8eeb071e0c4c1e48a5d067a3ae426480091da30ff46884eb98582105c06588c494ff0ecc1ea88db126a3bac1878a7e9d43004c19e8e2711b60eac7504b1f82422c7a750c8d7186e0c3c53f86f49d1b0d945bc4d7d8a1e13e44714d77849a35dc6be4c3587660ef446e8bc596b22362370c8d1044a06a447184d10c732ac47684003825201f461a860d0c221a7c31c80c900062f144728dfd11b20ebc3708eab09763a3261ac07d1dc92f161d982130c4d2c1e30686a915f3235409488c5024a3a82302c2c1019506be306869f0c1e0cfc180836511aa236446b820f061a2be446781610c0a024c0d7821b11ca0ef4261832c835f2be4467830111aa184c329860d0cc60b045df8bc514ca0b9c0e388c9035e2c1c08f8289118e3abc0a34af9842a3b7a13bc3cb15f2239446c88d707aa0b04412836d1dc212ec26188cd18ba085c59f8293119600bc630819d119e003c0098eb9186a09dc4624ee1875e01f44dd4af991b2235c10d8ee115f22322770c3af00fa3b8425d89ba9dc30ebc03e852516fa233c46a811f04163b82775c07d07aa236c49a8e2295c3086c5704ee980f600c2771c07900613b1641288cd033e234c4658c4903cb07a40f2848497433b14096812111aa232474f8ba09d8b08341de8ee300fa2b9c32f841b118a3b1456e88cc9dc70b0420d88c501963aa612780a91d522fb467d88ca9bef08340d84b8589762e144668217047e08f415789490a86143c14288d2970b0b0426188e507a6153e10d806c8583153c16088dd06aa235a2a7c2c111ba01f42a783b111c204fc09d88c5118e2b2c31e86131dc9153e16088dd00fa153c4668ee911ca235c7718209119e14946fb893517093b8e46b82c111ba01f47714ee98582237403e854f119a04641088ee78c4e1844772cdf711ad3b8e08c8ee1956a37da76ec1a311c53b3e2928ece93430eec4d088d88583153c46682c111aa234c1808b09834223424d0c3bf076e23944d088da85833b74471854f119a0464033820f0582231409f813111c2232403c8b0911a23b84771864d02953b8e08c8c570d52236c1df83bb11ca23641b289a186262682770c2e7177d2c262a7865d83422332160c54f119a019c41282c11612231c09d81a111c2067c468841711a6232c5e282f911be07a466f42c18a9e2334107811900d2019c31f863d0d16197c0cf81a1119623444698bc5177e29940ec82e71192233c160807902c232642ee865d0976297c4724edf83b22f1276ec54f1db7068c4664ed5964e235a75bc525119d38461b18e4c9727135c0ce4a63877a23922a7c11900ce153c5588c6111962e4c46781a51d52239410688d1118a234c76e8263177e384446e88c91d6e01f40978ed48a9f298c47181190976134426b88e511b20ef476d88c5027a04fc09888d511c2232410985df00f2153a76dca6311c6135c76688e1028204d476d4edd91a6069446882fd05e63b6e70888c89d9b106c46c4a6380c2019c0d488d311a2099c4628ecd14c623225c9c8cb034e06944718b9311a13b6618a84109daf0d8c5374ecf8586233a708cecd11c601e446a8069104a3b3c46581a511a2234c5c988e51dae236426b8e109727018403384d1175208fc63082af17253b5e08c8213077a106c470813b1dab309c3044ecf9d9a238c03c8067130e2ac446c84bb09a223941de89bb11ad3b3603c81191d9a23940d388cb1daa236420d88e10276309c7674ed1834a232a766c0791da2231c09d88e1077e3b3408c88d7156a2c9a76ac06709c62ac2769c1d904793b4604d81191d9f317c46b4ecd841a084c10388cf11aa234476681a711953b3616c8c3c986b10fc61a4ecb89c6254a764ce9911a93b1e102821311a2239404783c7167d3b1662e8ea911953b0e04586889d830eb475fc30f06f13af62ef88e108f62324174814a9d2b085c468822511ca07fc04183b31d293aee17486a90c9a2b9c3458267057e2dc44628289118e182474580931d5d09ce08e82729b9f029c6e74273918a047c13988d49d73023c46e8eb7033e23340318ebb11b23ae40ce4ebb8116232408e808f11ba01bc1a5841b1c92238430686110d523aac10688d516fa239275cc01300ca0cf275bc3ad075e3ad646d8e2711b12dce0a085eb0a4a2dca759c1d904753ac61448eaf81de0392756c11f040a1aa2755c20b0c4d2d16101820911a22d144674ea9833e3a9e46982671199) (ReplayFast.packedGroup 6 0x1e416081a911a6238c75d82bf1d4a00c427288d6857f0ba430684e10d0e0a2415f44e5867e0d1c4d088d911c2135c5c544e180b20b0430686130d0e194c5b88e8b1d5e231a26ec08f09b7237423cc8d30007099c13188c500062352231c65d06fb237c133841911890d2624a84b8835f233c08f8eaa80bb06bc02e42a7844a01b20d7c8e3078e2094047821b054e06bc1f588d3011e2efc17f8545047906be26888cd067e235c00f88d319fe232403c8ee3035e0b0e0cf88ca854f086c04783c7104a297c5df823d0a7e29f213ac8c500f6234403e88dd058209d45ac88d900f2232423d8d6085173a6c464427780b2181213ac07b11a2085c76d42338242315a0cac08f15c1029e160805d04362d5202ec8d103421b8446640598582004402c88d900ba231c05383ab077a0eec1da83af11ca238446d88dd08860e341538cb4814f0654470805911b2029c462841911be0a2c02c88d9014e231420c88df032a2384119811d069108ce0538275118906460c88c98832b029c46280591d990176119827711ca029c462812300b2236402e80930582086c0ca82c300da023c46e83af0c110b0e13b88e5014e231402c88d907a63582119c8d10466197213bc05911b2029c462841b083209dc47088df051701f423988dc84ef016446c83bd014e2314091827580ba024c3044233801e08cc13a807b19c6234213ac27504ee08741118217119e235414588d084ef08cc270427580b2236416083bd07760ebc47288e111ba08945aa86e084673a6405380cd1bca08cc03e807b11ba234410b8bbf049e09f417e8079119108ce25d88d504ea238c26584d100b2236447283bd014e03346f288c5024601740088009001e0b044128ae70c5a1aa434586a70c9a106c20c88e111be0b0c11988d116aa23741278d1104fa29142db8b35086609dc46d4233814e231425d88d504ea238c26888e500b223641de812300ba2b9c34586a90c9a0b0c365800f0516233c1be8289038a071c2a8805911b20ef405388c50246017415c823286fb016446c80a7118a106446f841b06fa2382145c05911b2029c462841911be106c470828b06fb2cb41a4c47711910b0e091821d042e3a5446788d111ba3af4161427591aa033402c88d9014e0b04277837d044a0d241d583af04ea01b21a4c0a700b20334277837d044a065426d84bb118a048c46c805d00220024160882515ce18b434586a7083623841e9806d04ea0d24196831111b63b3c2ee8ed108e10df66f28b9509ce160c057430187862372064c0ab015a0dea02cc0a7118a0174008805907560f3c1e483c311c2236c46e812b00fa18b434680c906720cfc4be88d6819301641e788e1014e23141d5812b0786237403e805d082e237c316868d0666234c06488e30b6e10cc0aec3f9082103261af83da80b3004419a80c90c7a184c02c88cd02ba234403d830111ba01ec772430186ca3b54471415d801e0b040ae821706010166064863d0c2606841be88d100b205721bec1a311c60d9477288dc8193118c46a80c900b60574468865d04460df2064c0a7118a024c0644463814e23140498bce82bb029c462805d01260044231821b042e086410a88e5119a2354467812902ba189c03e88dd066a0d9447184bf1932197c31f8bce88c7029c462805d01260b04036806f0116232408e860886fb0b0403680a7118a003c412812b023a048c47088c9118e2f84055837b03390c0661a88e509c606720aec65b16563262053c15d014e2394153c225119a086c58440a78602057405480a700ba209423188d1042e23341be82a70346238c23c8a7711b111e61de862500fa01e446e8ec511910a9e0ae846311a2085c46680a5118e086446a8215119e0a2c05382a708f22364261872088f30574035801106790df605288c702ba118c468821911aa0854467828b042e23340b0805d06f9118e0d08ea68603057403580a5118e046c09288c911aa3134111865d11a109ae18088d282bb057474888d482bb0294463805d024a05740ca826b07560f441e983cd0c5a236447088db0d5e10dc5a3426b82ba3a7446680a9014e209413584cd1db90df656a81b284d705740ca80a5118e3a7446680a9014e0044135837d09ba236a1bec01102ba118c4a988d9032a0294463805d024a3a7446680a7015209ac31686af06220b04412837d086a13942c4852308f113962f3847088c705740ca80a5118e01740928e9d119a004405380a904d618b435788e109ca236c21b837d0622118a272c8c709bb149423cc479119d09ae13588e10776118e4a988d884d720944a988d904d60ed446d426b8ac214842f38588832b0b04037807d00da0f1c46e415d814a231c0928e9d119a017416088e502ba01bc03e806d11ba0f0c1e288d911c2130c2ef81950dba2ca20cac07d11ba0f1447083c111b610dc02c86c908c505764728ea9014a231c02e81251d3a233426e862d0d5e2b9c365801102ba23840ca84c3097e23644718e271d1a236c46e84371dc106562ef805d1651057626e8011171a23644698e9d119a130c05288c700ba0494573865f0152029c004882504d632640ca8589119e05740d088cb11a2125472f8c3c89bb0ef41dc8eb486f71374272858884eb237404780d58352234202ec27511ca0dec46c805d0582209412785e90aa6155406a80a907fa)))) (q (q (ReplayFast.packedGroup 6 0x16142be827a835f089c625419185620c1a0b0c081177904b63f284f10fd903562b083cd0a5d011e1568046814f021c0ed8c40808f011c6eb405f8702016629e8bda8007000c02c88cd0406083c104819f11a2235446788cb11a60bcc759405980060b0474c88d51d8e136a001c059014e2364001806500be233406a83b3075a239446d831303462ddc47140d5800623740478b0880bf000c02f88cb01aa237404781a511a1035605388d907620ecc47088e509c60352053c3af077a0eec46e88e5014e238202fc1630006018c0ce805f11a206a4471898709a2298c46c405f8006018c160808f186a237447283af09c6236202cc05f119a3a6402c405f84ee2314001806f03422344047808b11ba232408e8ee680b3235402f88cd04ee2314094800300de1aa4313864d0c7611e413b88c50252000c037805905822374619808f1192234456582e9165a231c7588e8a80bf09dc46288d50252000c03781a111a2023c77388dc80bb0cfc537400380be197402f805d03fe0894472800311ba0ecc0b088d9034a232c36d84dd00be017411288e5000623740b088d917a6238c09688d305020df20b0c12d0006237402e822511ca058426b8210825b017c469807b00ba07fc11288e50446235419f800311ba0ecc13388c502522982001c05f000606a4471400380062d2c46c400380ba0874467822311aa017c00188c911a61204231405d80be01ec160812d11ba19cc46d819111b20ed418881a9034a017446588d311ca2ac41318267040e12ec46a88c50252189c3518e970659064609688dd05822d5a096c12d02c3238c0d4805e825b017c09688d9075e058425d84d111ca081c0d288cb0db615320b0c63900bd04b626b82be80bf234413488e3025a06bc46e805f119a085c26b833c80bf06bc46e88d10582058402f83b30a9e239202fc1dd03b2233c10481af11ba01f4468805f0321077646988d117362be20b0c1d9119e058410488d3035e237403e88d1025a01ac1d583cf07a2238447281dd1dbe04ac46241dd95ce19ac27041d9833e15420d7c8d1058209a409683c3167e23340d78b41119e058402e88e500be08ec0e38c990cb22b546fb41af84d2238c09683c300ba23941608b41119e30fc1c7805f03b20e6446d88d707720c3c1bc82c30d5904b602f826911b2077413a805d11ca06bc09683eb16160e3c1de81d90732236c46b834706f22d0c196412d91ae0c3446b801f067e0ef419686a70c2a04b20f2ca4f07d506be14588d911ae0d1c46c826904ea235c186805d11ca0ef402f832d0d4609ac0f2823f11aa232410a8079035d079613a8825033e08ec0f288ca84eb077416082751682233a13ac8d900be237413a88db166a1a9432f829319322332149c1ad04ea077413488e305820a4c153853085172bcc466427591b223741d7807d03ba0b0459f88cd05160bfc467823f16a2086447288d515f209d217fc2c116810a2e0ee82c1167e233446c805f0516239475b83af00fa234c17988d515f23aac161c65b19310a2e1d7807d033e232c46982fd05e6232446a811f09ca233c13aceab0cb62b720eec06b047a01ac13a823f03ba07a446788cb033e23344698a6505e6232400188d484eb01ac11f81d9904a0bfc469405f84ea233425d826911c6017c5a888e5098623640ec8c0f0516237461f8bd504750a2e13488e300be2d444728275119a130c46c84bb03b2084660788db11ae0f541dc801f06aa24d434d84a30a21076619f826911c6017c5a888e506ca235c25d8e2714fe237202fc275119a12ec13488e300be2ea411e88e500d607fc10c84c311b2235c00f81d90a220cdc607830b11b6084446e8c3f0a820e9a108c3b900fa0d546e141d984d2238c19f836511ba01f41d98b07025b3b8c145405f84ea233425d826911c60b0411a830111ba017c09688d903b2233c104821111c20f3c036421191ae0d9c46f833f1d463ae20ecc059058207645a0802f065e3a8400a412d84d209d44668235060223740e388e3075e2e1409688cf03b20b0a096c8e100fa08240b08e9f11aa04b456f405f84d209d446682350976238c28a851100be23642618b8511ca067c46581d91d3e353452f83cd1711017e13484bb04ea233418088dd0582303c03683cf00be0f44472405f91c2236c1d6807d05ce084474f88d50bbe04b402f43018582017447284c3178909d625d826911c6085c62e8c6104ea23745df823d055e07ec2a185111afa0da45514275897609a44718c61119e0b0418088e5042e01b413a88d917422e144704301842e2ea411f82af0a7e2522134c269097617a213ac217067a0c02134c2c10bba068c2f488cd11a62cfc134826704c60eac13a88d706b618144dd88d88c0b235c46a88e5079e0f241e1833311c217d41d189350fc105b60b6819c8bbb0b0410d85dd00d917a60d181a7119a317446545dd8582065446e83cd11b60f4446c8b350d4e18541af807d1d4a00c22a8c8d11196139610a8ed289c308f40e38df683ef0ebc1a081f689bb12ec2a6433d98ba232c15f81a711c50afe7508b9281ab0f3c19e80d511be0d7403e830b0626235c46d8273875a370a06ac3cf17160d9c47180d50582137459f400391a60afc468821704e601e416082670006231446e84e11d02309c5ad8b591ac5138604782c107562cfa15fc20b04e6) (q (ReplayFast.packedGroup 6 0x109439e463b8b4e18ea37dc6fb181518ee10c821b0c752a4e3828a93160119c62fc867088cb11b4526438988ca0e242234c8384960ab46c282db18fb329c141403d807a3732634c2ab1c010b1e1638d9a98bb012c0894c598c0205540c84b5b96b61c0a62ac5550aae01b2625c46718c519c633885ec978f018c5e349599406284420d8958988b0194034815897a3035c6fa490397a20c12480c90312020e4c1c888fc920327d41cb89009207240c503839513ed31062168412987f086c1834c3d97ca03b42368cf4986f03b47224c3585c22caa619c59d0ce2346a0fdc2b303f52ea60bf89ac956f160c2c38ab68c4732345fa862300d90c465d485a51ab2318c188846d01cd30c60ab848e9753119c5d4472786461c9a5ffc46717fd30ae2fc8dc097f32fe45e24c27870a112a5e5cbcb0895308e24c8de6983f0abc2a28b6e83f7151402581fa980b14445444a238ab2346a4baca31144610dc4ba4bfd837a35d4108444d992e1042104c20905361132104c53d070a0824296849916f92fce5ff8d130b062f861c282091c86112a5eac4670b0615f4223852117892f4e23385f91aa12f3e2338671178b119c6114bbd88ee346a5d4cd0b1b252e9e2a98c829743119c2fc848a973704bc07e8158972b353c7384b93853603a25c2c08b1a392dce0478b3e96e3373c0654ad38c020ac45694b5b88ba23325acc53f0a552d5e6098470969b14fc2ed4b4b9a421d2248bc917033e244a5a3c58f16dd2d162188aa2928b25040cf894496870ab46654a8b886a0e32539c11118b2043a0fec2b3009615140fe4a378566150c6a3494f8836253a408c5f91b55129e29a8491094d1fa621886f88dfb12642a98810854b070c152429d8496300a0b9c589053a05ca2b5c7e914e628da12bc56b04ae15b42b986fc8fdb142c2178c050b711f9e2bf842f1515140e3f684ff0a061f9a3f6ce4b0fd92cd62c4843f887e0f2c18c47db8f5e08c43ed47ad84621eb2596ca4508212b3e1868ace93db106420b89ec959f0ef45674b1f81022c7a595c5f90abd2ca61fe83fb00292c2e19880c900290a2e2a2828a8ee311c42fc85ee8ed31da43b8876b17e52c261d983da960f142c10a4afd891e04d424346718bf233d42458671090d2be610883cd17dd2bce015818c95e314fc25081bb0a552b9e15581bd0c3d2b8622c80b51475265609c829913291f7658e82828ecf1f7422d876695bb02d438a4adb876634d219bc23b13c105f629b823102fa0cda3ccc5370a6a1e6256ac17f197a13d46bf4acb82ee1c12563c5a508ce33d255bc5e909d92aae1fc80bc954f10342c18d5a94ff04ec0744a638aa62f6a2b8c5710989268615c89a094c30f341c64a3583360a0a4dfc5d307862aaa4d0c2ed15e22baa4a4c19d18c2085c0f940c38022003406147618ec2096a49ac48b0262239207dc0cf016a03ea47cc55717b51efe1b284b48d8b033c3628ae48ec31d8405a87be8e7702d439d48e592b6056424548e380e600e2325c585044503ee32580fa841f1ef405a875e8417083c10589b691c305dc68f48df81e2376240dc4950bb212d22d7c781101616bc40d48dd8b0a1604274826d0bdd1c8608d87208ce302343384311849e0c4246dc11b1c2513de00f84f691b30ac46c7462989fe18a246bc3c9185523561588d2c91a7068462a48d1876a3302467c3911d8123363008e688473023c11c48cb893226fa464c0711c71231e0788e0e918b17f4694455d8bf21572261c0fd0985209609b8ab68fcb0ab46eb47e3849e3742398c59f1a5511be213873085bf11bc16f47e18c02325201ec03d1a4d1f7e294852f07a2343233cc02d0cf11c860398e7c8df7304c05f46e18396391a36ec12915cd1b6e09b8a4c8d9733446678a34893732e44ff40b9817602e424d43038bf60c0a364c50918e51a9667e8693160505d60cc81748d3729bc5b1468b8a8a2fda343c58d169919c61e381ae8cd70b84651465f92b60fac24340fb816a116407d465d855a037c60f42218a5e14a41108560884f109c21287288cb71a445804659838605d2111c27d04fe088c0b6463f885a16fa181c3030be10d2629d83488c7b05fc25443d9875e0f62254c6fb0b9a1ae433f8e6d095118ee0ec84e88c731f7c3f1831f863e1fca312c3a90719182608e8148848b091466941dd892a08242a0834918fa00ac0f081dc8abb168c235855d0bd90c0e2fd8305060637ac2f740eb81ca03ac09d84468c0b00cc0e588f88bd30c5c19a45dd80c62e9a2a8c08500a5153e3008c848a9b29741b584fd87820e3227bc35919aa2b6c77144f3812e18c2278c3b718611396089802902211386016802b0229137604f80e689b700a46aa44c3813e04bc07344ab8052013a23cc317067104b6096847909fa13dc40c447989e6206a231c4691ba90e6629e8cc686fb15d45274379802607141108ce8858705fc161825a867b003c004818a866f19c4254432f8a7e06f415581fa8623356460c82c5014a31841414301849634f217fc2b302210b0e63484aa858315140f9852507490afe6b68cd7053d0a9e008800d01790a4e1e58c4485170f8c1d44281827603b213bc24b184909d62bf858704f909ae6e5852a84d31684653827c843b15141f542158a762eaa108c53f037a14ba104c3851759077602680891519076e1568aa683b3) (ReplayFast.packedGroup 6 0x32bc57586e90c061e7a3b3c7a50b4e32bc57586e90c0616442e0876d0f322bbc3b48d8d0486126466841f9995e0d243d281f906922bac37486030b52143c04cc155056203bc173817b1b1a096c4bd8099016204446538aff128507e61a487a50ff632bc57586e90c0616442e081f90f322bbc215876902f634220fcc3490f4a1fec65785910b8216a4289879915de07e43b3876902f62fec19589b28ff732bc57586e90c060d243b6879f8f3234844038dbb1ba61fea3b6caeb0dd2180c2c885c10efe2bbc3cf85390eda05ec69f4dd7868e26a23cec86d033e21ea3cbc227060d1e563ce879508a21e5a6eac17b1335353e58c8b1d091531f61258c7d05412f3e5e7848e8beb14a421f85f4953f01ac54f464b8b06192a61bc4130176353a0bac24d02e9208e4118b1d04f11dee0aa877b186d065e0cb80d48f5f14e43d74ce78c020b446728c9519c6055c6e245ab9c6e03922b3c0b50ace339c2d54a7d8a86163453e4399870a0e641108d07878e0e82466c8cd06d2341a6d4cc611b51157e2af87889ba315ac6e7c36d0e5d37361ee83a897c734d45f147d98aa63682171c2e317750b862398cb505c233d23a8c753150e1d423d6c7ad0fb137162ad855900d9079e01581e69aeb1fcc29c87a08abf14e43db42d38bf60b4c2af44a78a0e35d2191c323094d370e29a87b69b831c7429c873689fb0f8c27e4b358b4614fc24c8ba7166a298a4fdca03068e27ea475c8eb0e5d36ae2b5872e8efb1df42434d978a5e14a42ad8c3a9a5b169413e8b1d0be12f9609985f0951f0714547806700d6156c3b885f48be72f94076813b0be5127e295852d093e0e3250ac0e9027204ec2f8465f9806040419744c18cbe19942608a148cbf197c03488e48efb199450a445588aa1164228877c97ff34d41d04be188ce2f545ff8be11a59365629e8b6e9b2714d42e64bfb981e2e2c5fd4d8f88c601b250ccdc50e991ca629e8a048e4f1ca4393872c942b2bf40ac848e937f26fc19d4a1394260d6450c4a1394260d3450a48f9893223e461d852e931714dc3ac490f931626221bcc49f06f2243a3f8c06300ca15823cfc79f0a6a14dc3ca479f8f3e14e43f84d7f87c62eb629e83a8948317f42de4a298e6e14d43a3498b868e262a50cc347143125be095896e921f0e0c5d647998f321e9429c87fc921b1c7429b8746920f0e0c5c448eb8a1a257a260c3c507d50d865148361098123a6475834711d2000c48680f3120d24364868347121d28a6260835906ba28a2502c3a1181e15aa4decc55184504f6249813c898326f41aa835b148112fe5378c43180112f625e84bf0982281225ec9c5097a27426bec9c50696272206ac0d50a5535d653784cf180128965b3852a937b28b41af8a249327264c0cf81a11345264e4de81a51325344e2718c42997326a41a589aa97b3277c1a389dc89a7134c2f44a1b80f2052a2b5ca1b0ad526be2108359069a2f640d289ae979f0f142454bc9811e2f224cacbcf06be0d544fd495f9a26265224dc49b1972257a65bcb8b1886346a0f2c1e5047931ce2828c72941732dc505427f9bb609fa5e7ca0d06b627da22ac80908aa1dda385c5a5179d07660ec870a8eab1d5422d87949ad32bf45ba4d638b4a2f123c0c781019e205246fccc911be2b926b0ce27074135566aa8e028adf15bc2044d55830a2cb269ec425101917262e585c89a6b389c1b54b85982e07f45c281fa9a5b15fc67a4d2b95ba1cfa694c08115792ece19c8315081918ee0388bb2842f085c31d4b0981062c22370c0710dc11fbe2c087ee952b180454a4b9382722e4a5fec2ab17f9338e2fc8ce284d30a141344adb840e2b6a5d9c02517652eae2a08baa8c0b08ac3024d2780fe3ab20b0c12102c12ade1af8e7694e31714538438b8a7e0e2a4cac9fb14060d0450647f78afe2ada3f7c587132a1b3a18fc321063d1dee0aa8de1013e39123b9cb41053d1dae742873e83b311440ec4241813e03020f3c1e7048113fe27f880a8ed31dec22d87f68b931dac2e4845b08aa1fba2e4c5c90ed61dcc3b44d1f816a3a12686c45b0f01335668687f308b61dda070c2ab002200246cd8d97036a038403648079ad21fc422988068ff71eec22b87b28eff1dfc66a87748eff116422b876c858f0aa416341f98efe116c3fd41f583f207d23fcc7f90ede114c3be47f988b611543fc499588ce265268ec665091926564ca8cf49a270d7c1a789fe8ef71dec229876c8fef11543fb4d0d88b2115c3b74277994e09dc141479d88ae114c3ce4d0b85661a1a4a9c953171a17b2107c20f04b533fe2d287dd18c5055e6fa8157055e0c1a674c0a904f91f36015802d022d1e4e0bd87a084471f3429c879283b3115c3fc413d8afa16142c1858d044602740658067027a0762657ccaf09de0852135cc6104d5076624b819d03b107e66ab81f899c71694171846d0be12fc65f88b4299af004c006818a99ab116c3f84cd384ea05b23b9c4530ee533462c783f50b11333e2c78a451a21332e19883ff06f52eee170806c85af0b5c16c806c84f709ec13f82d7177502e62c180b9081d1d6e22f875a998f0fdc2064cc183ea2bcc0fc4cbd878617a2657c4ff0e8d325e2ae8c3518c611b4618ca4d186201b206ec0dd1b612fc65f88cae992b318c1e98ce48d8b11543624469891e122c2348a4c991b))) (q (ReplayFast.packedGroup 6 0x140c19f818905520b146ac86d10006306417385d50b1e21945ed8c550632027c05f84c30182321c0778859002e099c720884a8633163c41b878511b20544053811681c70aa41628d5917321b4402380030932169c60c81c3049609a40718d4301ce13745238283001200442c48ccf0baa1e145ed84d11091038e1628b990006394c60c81c118b2055411e808f1a3900ee03681510076045a023c003183207045cc8d59058a0aa4134851f008e08f430085db0da20c1c2c6806d098606243c0809918b2038a023cc191ca6147c00184990b4e070c1258d59058a0aa403080650aa2173c2c48c9d0632291c023859102a2045c3b48a688aa330646ac82c50552176c2c785cd0cca15422e6c065055223640a880a7011e045c6a486248aa3019403080e700221f841c640e38b1a06242c7878501c5000e24c85a704962e646ac82691b7633440018385088a2fb42c48189046a1e1405f80e3906e00be0bf85cc8007169c6ac8003049630640e18b291b7611042bc849919a207045cc82c50552180405f85db14ce14ec0c480e30aa200ba071c307047a023c24640039ab2038c2d3824b093233446dd8c1903822e6416282a904d2111c5f685890baa173c0c48bdb1c9e315405f87a7060e029c5aa83a5046a1e1441b8845108e000c2e683930f351e9e05f85d5011637b45f383a5046a1e1441b81a510751b465988d2e8b9b05ec3d3443d8a8e177c600837308790a362e686d115dd094e1468ae4832312546fc858d055606440de8bef0422241c6cd825316ba300c47b8a470cb116ee2cf85ba894b1aec301890908b21292681c2a91837092c6d48c7c83ab306c0ea41b983721f5261ac17f0e8d2f062ae8ce3186a01b2519c18503060052518c5a1050d285e4a289ea93e30ed431349ed9462285c2ef8a3286c30d845e08a1c873314f41cc426b899e310a0f2c06900c2019c5df836903c9065e630819704d526461d683910de90f661a083d885330a646124981803e00c47338079130125464a289f0929b340c6828718928b27b44a88415129924fe4a28991034a068449f4d07826604d46a64d0584621c72681c2310e4933fe18b8952928b264420c894499d30dac24383cf1b65339e6a68a9b08da37120f4c1e904752cde0358b3699a732741c64ca9988a2d7a651c219153529062d08a4091ff23fc1a388fc92db25b41a5896a99070efc1de8a0098d32e2c62185ec9823375c4d34bfd878e346a011c201004515861e3856091ab15fc46a4bfb88160daa1ddc9c507762732376ccaf0dd916ee28285ba837308c43d24175837205d25f9cddb1b962a6a5e8cc611bb60a7a24bc543092e060c25c4bbb8b0634945224b9599d216225c8c4591a3d2d6e2d085fd0b752d2e7138e4d07412a562d08a9495ff125406a416987ea163c6b8816895a7058c1354ab38b42162c007826b0fc505b60b6819c95572aac3c1416d9b4605b2555c0b510192a562fe8d02940b154c61149b3808602424bdc9db15662ac413e8067019525be2c3840c92cb132c70249578b42162c669827892870a9c76c493d801e0934696426984960b141348d5891bf17442ec830891ab160c2c38e5a8647115c19148cd870637ea408c24b17d5201e53783a68fcb16943f247fb995210323f6c24b05b62faa274cc5509d11f9e62a8c2885c3338c2d282e08fcb0b6c682479f881a2aac209478198aa017a3bfc4ed06ce13a23bdc53d0702341a3b6c50d14091da605d8db68eab1d544b7893c8eab048c093895681bb050409c80dc81b30e1406c844a8ea702746d84727802634ca2c8c5910fc91c0e1b4840c8b8b062404c45918386366a0c8c38504222ff42c18190846b0d2439387fd06921c9c68683490e4e32bc381859515de170c2e28b4b102a1694657872706922f4c2c882348607094418147358dd21bc430186830d2a237a2d7c5a9191a16ba396c5f919c616946e285ed194611ac5dd47279caa1c0e1a48a28894b02d412d84a51721196624c8d108b232f543f78cd0893b1cd439e831d0e590c7e18f8726884b1d5422b84590ea50c462fc8dee8607128432c4175893a05d2165c7e70fd909de0148b9484e70c3c139420985a233fa0fcc5a5190506461048bf281330264729809919ce02640c88ce504360b4465781f90b4a0ac411e8b31010e0c0c165877b05a21694158824b1ab236a413b42cb989602620c8c099195e07e416885fb11b233940c8814d1b8907e604c8ce703f20b2c1a480990b5217ec16885a5158e0e2450a850f0f861e943c0817b12c90b2e04c82cb06220e262a98810846b1d743dd84250acd026665782350132395429a8804846b02641a4881c813302643b4876d046a1e7c72a42358efe02641a4853f14f623542bc8703046a0e24403859087130e246c747038e0629ea3b6c77f013229ec2bd85770ed91e7e29a879e8eff02643b4877f1a5634e23bfc3490efe16462c885c114522bba3cfc6290f6d1db629f88d518220cbc57c8e790ed91e66287836c8edb06f45fe82a318d20f345e847038b522b4c62c82b704c61c0c3ce845d119a145a3b4c58f14f51d9e29a8e54813302640fcc3490f32395204cc349103a0d240fc87a50ece0d243b48caf15d61ba4301860102aa02642158df316b62a5415b83c507d231646e98b311c661f0a04cccaf069216a428b80988ed3) (q (ReplayFast.packedGroup 6 0x183434b84d3028e272403080ab01ce34541c943db938601d401c818f1302183434b84d312fe051c4e4806101e60f6c4b389c70156039c21a8cea89a703bc4e18147031e25fc1378075007201bc5c0898084df047c08e89c104de251a1edc0f70bcd074646d8966831f270c0328063188e26e40308be711ea051c2c0858700ea00e44e4806f10ea0e5c1ed8967176a18ac07a81c703a224644c780a1005a19e40c7830b094632ea1edc06100c601945f388f5007227241cb8c47137201d40b9862a872710d41c94173828e16142c0858700c621d40e381cb02e50e4e67589c682e705cc4db41479386134c0a388f5010a00e44e4808713720e4c03a83db130218543468b09132227444e3831314de2e342678370828f270c3cd80650726018c0a3897f188e26e426989cb00ea00e44e488c90c56183430a81cb0d2e1a344db8a6d13a2149446789c6828f270c00c80751dc61854346860f0c3200e44e4839300c20e5c5bd899119b6051a2f3c7af1231137e079843509ba259a269c4d313860f6e4e2807500de007c01886150d1a00e44e483af00ea01bc1ed44d38726019443a84d309be23d404387c689bf21d40328393138601d401c89c900de0e5c3ce89b90f9a1bfc4e884df1b66179c52f44df938600e44e4839700660e4c03a806f10ea137c3df8e23138d1f3635986b48f7f2eb421f479d872600e4019822b08ee0242269c36709a62e2a3cdc03905362722359c0750c222322355c201163d147e29289d08727273428f8393138e1aa447a80870d551aa635489cc8d5726e410382010f3a2742354c03913920ec403a806f175e01d44644393807227241d883930d661aac01c89c9119e270a1c9c0750072272403783d7072623d40438c5b1371147e01c89c9139a0ec428f88f5010e02144dc86a912fe00e44e4816182c21ac2354c0750072316c4e4451f807227244e683b100ea01bc3cd894702561aa428f479b807227244e683b100de1e6c3808ca712cd1e6e03a8039139201bc28fc6b107ae0a6e1cb89c282cb272c1a889c2828f24643d789c680eb00e44e48355138500e6037808911ea006403a803118ea00e44e8808f1372022447a807511a600640378031067e09aa03ac03913a201d463a833f138609ac1ad89ce80eb02344bf879b0c26194c30786190c1a1904046897f011223d404789b900de018c03a891901ee287c5ee81470dc2263c0e382e9136e30ec0b289c1051230745b4896680eb01d44e5860f0c3200e44e8808911ea02344bf808f1372018414d851f138a10544e687af0dc21e723d7c0ef01e6259c04f8a828f4f18ac0e5879d8a4a26da28fc3e914dd0a6e04789c70536271439783650f8d0a6e03a89cb0c1a1a7c01c89d1011a25fc04789b9076a38ec6938415097627045be89cc80eb02344bf829b00de022447a851f123201d41b1872e8a3f184c32980f702910a6e090829a80eb27140308473139a106c37b8946807300e44e58075053711cc4e64075811a25fc090808911ea0efc04789b9040e00e44e589c300ea18440d489cf06d2232463a8cab1d1a29bc4e38ad1038e2aba01cc9c3011e26e4103808911ea0064046897f00de0d64771860d007227341df81210d5100e6037808f011223d4046897f138600641ac8ee31956184c329860f0c3218444dc806500c621d401c896701e6046c31d86e1006e00d40a384f300ea271c4db838f038e0ba448c83bd087e30ec4e0802d138a0a5c293851f19e20c4c3df8a79096900e630786190c1a270c04789b9040e022447a8019011a25fc037879d1a4e1aa44e0811d128e029401c8395138e110c706882501de1b8414d89b6807300e401b81cb01de313c4db479d80c2018c1de83b9138a271c65a8c9a8f37046c08e89670f0b329c4a347819092176a3b8caaf16420ffa349c69319f91a062d287dd1a99075e118817b0b961ba4378866d0c061a040eb4291822a06b4148429d81be0a723b4c5b713d51b460c4823b13491a0612d86951b3e2c0c08f89828717167c2dc40af988a17746918689015d05466168d0f0ee1053615981510b1a0acc533814d0096150c5b78485071631e40db8bf4829b0acc0a68151982e317404f8349119a28ca0a6c5430b1a0bec0a8814d18ee06dc6fd8673198906465ce819083eb37740fa428f850e23520fec2b9009607f434886030d062b94340828e83fb37645808143045631740fe80cd11c10f761ee8cc48adf1af42b7466580f22b122e6caaf0691164626882251561154649f89928a9f10c461944c3842a30e2178c4431c410906187839509e236e401b4117981a090408b42c580162ee2154c60105e21232071c19507a61232023c7af1009000e001853b0b1a153a001c0471732062404c853d04d2000c287854f008e32bc1548c190386092c0018bd10f39029e3e68186808f09a43a64003983207045cc8d59058a0aa413480470006038c2ea858f0b9e16345ed86d10312155462a8099014e0c1c46c87a6814f029c04783a481c72e64001804701c6062404c853d0a9d0c666a4811681c7169c16282a9180208542688c7c80071804001403b81762912001c0030932169c60c81c10386092c5cc8d59058a0aa413486d101c613bc10a85030632162464280ad148e147464384e71616332c19980bb00750c661348b99008e038c2778215005e) (ReplayFast.packedGroup 6 0x161c1fb85e91d1a0cfc14b40c380ea251c04e89c301e6272c1ac82e8814704244e283c301460cd408489c501e6009418a840d0185028e3078699021227144e180f3004a00e419f83e306ca12ac4e785bf003e23d4051830b06260cc44e3839510020c9a051c109138a0d9403a8947013a21d405185870b0219e449140a38212271401c802507c612ac47a86130ca60f0c03a8947163225fc390896717ae028c5c685a704f5028e03a89470db600945eb80f31632122c2e9839280eb04244e280f31396009401c8875045a004405080a3013e259c08380751392090414b86130ca6105c0c789cd07c611ec255897f0e4223d2120c3c306ca29e203ac22d021227144e1887500ea0ecc5e189d0820f028c0508011021227144e180f3139621d419f835106ae041a116c9c301e6272c1ac822d12ce09044bf89c3004a07bc30986530e422d8447a4241938603cc012803910ea09044e6847d026a11ec4e481cb024601d447a83b31b0227440f88d0f1cfe1fec13b42e9804a232414dce7111e908b611689cd048303cc20b89ca845b03cc0128441081a02fa0f7c01f1dc5042607989cb03ca0424079840d0146272c20a8b1d13990426012810911ea08b41af8946821303cc4e581e503de00cc0848c6c83df03cc4e589c30686009401c84ab11ea07bc4e38395045a251c31d88c90c1a105434b8b19139a23444bf813f09bd08b60798419139507be01c8025095623d407989cb03ca042607989cb1386009420a89cd1c1a04220f2c419128d048e07989cb06ba232430a868d0c26194c038802507ae0ec41d983ad139a27444e38d150f4e259c4dc8721028e25fa083c9c9139e0f0c53c40f393860a6c01c81ef11ea0064038812310ea0eec4e4848108e60f0c4bf89cd0242041c4e383b7061e0e540798967045a286c12086ad0d5e184431081e50c59090617389c7004a0ddc21a84dd027227041748ac1137108b60388019072a048401c88750ca2193c32686110c32315c0f2cb2711c607fc11689cf00da07944dc40f381e60902083c123020e29ba1ddc10703890a6e0f788f5038e0eec4e483d5067e0a6c31543d587aa271c537812287ab0eec4e483ad07b50eee0e38039004a07bc47a8019024621d4240847308fe0f0c1b1897f139a08740908b8f17ee03cc4b38a6f16f2027c18a80ea83df00e401288751b0212ac2a281ef131e0eec4e48cdf03d606944dc43bb807200942558d8102460f541dd842b0d350eee01280be83df00e401284ab1b02151443a81ef0776337c4e689c907620f6a091c9c5024627241d783db80ea270a1ddc47503e1048e4e1848112fe11cc4e6812100f20eec08389c5068e007c01886130c22106c3298947143602740658b8319c6270431382bb0e65041e012842b017d01d601281cb1cce2cbc37a402581de009447a8107020225fc4b3811b138601d44e480810292026e32886111ccd01d64e1802511ea041c4bf810112ce046c08680ef007221d400f8079029219443088031067e0d6463a89cb07860fac1cf8cde804b00944e14037936e1b844dc402580e2026c4e58075128e00940778039176a2724240897f0c12194432786110c322324593803718ea273c1c780fd87862ba203ac09b139603bc04e8b1d139a2ed44e4848112fe04840a486510c2201d4464409b8136251c07e810992ce0d6446486130ca61c8458c897e81fb026c4a3809d01de00e409b80fd020625fc08489c50686048c1cb83951392271c33984f7139a110c0768393838235ca091c0250721042607e897f0136251c01280ef02120e3c01b861d0ca6052408f8b831381042607e897f004a03bc08480370c2e187434b86530292016c09089cd19363afc4e34109872a0e4c4e3409b884200940778419082e27144e6809b01fa25fc304864f0c3200dc1c783951936271a04dc3cf004a03bc43a89670246026c1ed838f006e185c30e86410ca6034c304843512fe19a40848d9487b7259c01280ef07b600dc744861a87b70e5c1ca89c9138e0c4c52e8e8d1826130a1c9c0ef193603f44e684f712fd0e46464807117610d7e04e8e70852f23243e3892315ae23d2117c6f302c3048404086b50d6e058430886531192392450d88f5045e263c56b89b8839700e41c78397095623d20e2c3550e5d063e20b8b7f139906361d888b282e7399c1c8830f1966183a0b8c35f0e5d059e58b8946828f0ecc1d889d11bd6273203ac9c300320cfc63a835514de27245bc8ca7138e0a9c4b380ef048100e60b988f5010e26e40c789cd02ce25fc01c89c900ea1aac4db814703c232aa0a3c17311ea021c4dc818f139a059c4bf8121007227241d8814700de018c0b881c5052e27041748ac282e7063c3544167831e27340a3806500c2018c5f3808b11ea26e40b38919031a19141c981c7039605cc4db8967024e05c40e280f5012e2b621c9c18d0c360184031806517ce23d401c89c9179a270a0c6c06100c601945f386b311e9059e030806300ca2f9c47a8019028e16042c380750072272443a80a107260f6c0b38679061606340c384a3038e270c1cb8bcd1c620c9a1edc08b19550e4e045802d195509be1cb8af716f5063e0a38075007201bc0c7897f04de270c4c086130ca605241ed88f5031e25fc1c9896701e2246401481470142134c05e4393938601d401c818f1302))))) (q (q (q (ReplayFast.packedGroup 6 0x1740288037073627241c789c30072024c0ff806d02822704109851f0415024e1a083af0b3501c602e8037073a001443a8071020a11d42ed407180a200e402e813b00da110c68a8a7f0012013407082dd08e1017601b839b139200844bf8081004a24644e6805502420524078810712cd014601b839b139200844bf8081004a24641e5837f139a0154090814901de03c44b3841b1a86251a01bc02112fe270c01b89c9010201441e483cb138a273402a834102420524077822e80a3017401b89c9004225fc012891900a601444e28a5d193610d40e84051806e27244e18e670c26194c1d7805d004225fc0408005004a246401c80f300da07fc038896708860bc423a84710022003418d8dc50be62fbc0284071823603c4332405d804225fc01b89c90102270c4e6812100aa05240778355045d015604d89c280a7270c19f834114de271201bc02112fe001476b81ca8043001424089c3000a00e44e4807d006600844e283c91c4e29bc1b389cf006e251c029806d0232317a029c039000a272401089c50792389c5378367006e251c4e18e670c22019c4e4807d0072014c4e081290f8e051c5a08eab136d014e62687c6806f030c34440219386399c30a868d0c2201f401088f5000a014c4a38b17000e04c4004896700aa049c01b4055875e270c01c862703fe01b41e689d101a2081c4db83d913720e3c6284053800a106c01bc477139900ce0128919012602540b34021845a0014003894708ee2734010803308362712019ced7000900860028007128e11dc4e6812b00722724069807701de106c1d889c5079229bc691833f06ce07fc55a8296800f029458b4005800a273401088f513960dcc0c6805d1392063c01b4005804a24640028967012e008447a89cb007221d4003839b073a27244e18033009601f431880f114b225fa019c025004223d400389c3007224640028967012e0e3c1cd89c90066013407789cb167a18d43098e668067009448c89cb0806009c1a8802b131e399c307869902fe0ca2003c3cb004a24640028967012e008447a89cb0072270c003805300a203bc0068b3d09e60e343178055086a073a003c0251232270c01383cb000a259c04b802111ea272c01c81c700660034015838d131e10d41ac88db12fe0a4c0ff81b7136e057c0d886670c22001c7338031061a27240c789c48067001401088f50072013c159802510ea0bfc23e8b4c800b008447a803900e227341e58443027601b400280ef1a2a03a400780090156013c0268beb073a06d41558a6b043231ec6604005806627244e5802111ea01c44e683cb0886270c1a880251232100c013813b007201b40578947012a2cf431786370cc61a7420c89c514ba0e3c192800501ea29fc07f8d2912fd03d60ff8289038206cc4db40af80e2273409d8443079600e4052882505ae3662038c3730066272402ec07d031900ce01088f506e600e443a839b0066273402e80ef19ee063403d8079137225fc29f81eb0909017643a8039004223d401989cd13960174097897f09ee270a02ec05d004a302c01c802111ea0e6c4e5891900e2013c67b8d570012270c11a80e508061de41558e2a80e321d401c802111ea00cc4e6837301fe25fc03c818c80bb21d401c802111ea00cc4e6839b1396297401bc415138900ce1cd844305e2382c006810500a214fc52d40219396009448c8033004200dc4bf807301ee0a6c4e6805d12ce270c2018071157a251a038c443042e383202ec03712fe009448c80f7027e272a01bc9cb004a2464038803712ce03d4091403786e609044e6847b06e609044e689cb006e271406980ef1c1a079201bc3730482273409a803905260f2c0128313006e259c221847b01a603bc52380e701d2002405581c1058e02ba01bc313004a246407a805d006d0a6e1b9824180e206320c7c39b14de0d944e7807b1372079c47d4001879e0c4c52e838f004a246401c8a6f171a0cfc12080f3027604d40a0864f0c9a19544b3897f1382186434680f1031e00044e489b70a4a0f5c1d989d08483126403684710fce30b4595418d9396271c0128919003609040c689c884f7009448c8131026e07444bf427786b21cba120c9cb004a246400d89c308260d6420180310c261b0c20a8429138a0c4c74689cf042a13fa069c9c9176a270a01bc025123200844648391071e2974178843512ce009448c80f5012e183430786410c3200dc069422d804a24644b380f500e2270c5da84f31392049624089ca806f009448c80f50072049c09289cd13820f2c63f8c4d006d085e74788248397072c4e28025123200e403c82170c26194c11680ef01ee23d47058cf70886273420d8947026e2f5c33981bd055635ca116c473029204844e6421780f2009448c801b078200e4018833f07d5072e0128919003601e40e586510c2231d401841cb80f2009448c8967023603c40a4418f804a24641c7839b19b623d2084c21b044e26e408489c0827f009448c8079024713cc4e1410980fe2d3a083c41b0f0903ce0128919027e04d409d894712fe259c07886088187085c3e340a39cce2cbc4c84075879e29bc713844306ce232c2384025804a03cc4e18109138a01d44a3809d014627240e580c302460a6a061cc1316321224247813f0bf22ab2051c109138a03cc01288750786028c061840d0afe) (q (ReplayFast.packedGroup 6 0x33fc1fa8583009a37a45e284670be203bc2248ba11896112c292851b16de0acc086823901b201841f48b71018230bc21980170e5e037407fc2630b6e263206ec755121e2f6447f8605171d0366019804d1bd2119c225867307ea160c2fc85f1089230bc6d780dd1aba0acc25c8bc5189601346f483c708ce03641f5854f005d013623385f91aa2338c2d28107009a1fbc563803317ce313408280ff1896042c5eb8e17001e0422085c4670bf235446718bcb0fde2b1c6b185a518961b3c290857907fa2dc4143810913b625ec0b581f3056a176c29d850e82130a1c13f41078ab2358a03bc07704dd04166b185a5020a1564026410581fe1c2c2408d6308ce17e46a88ce3189605645e5808b010a0414292851b0c3e176c2c6802e820b17e43f785a50e16175c67f8bd519a20db421940ff8b4a00cc3858481158e358c23385f91aa2338c625858b086232dc5ea8559009a31345f387ef17961624292851b07fa351c6d580f78b6e276c55881f3056903d624d872e81e7000c14387e4815335bc16d824b198602a434040e98a0e0852070c5050715034e2a18bb681a310cc5d040c3816a095a05bc597196102be6308d6c814b14e430340a3955e2c4c67c409f859232b204dc17f02f61ea204bc4590acd02562eb8588812706d41ee40578226139404480568103322c396405b85a6016a03accaf0b5901ce215879e80e300a404f81010179017616d824b057d016e249853b0fb230ec25c40279676009a02ac2b300960a440fd4053942626641a38a390bbe28f2028c2b90dd9013e60a86d50cfe09542b684a8805f062401787a5050e013a017c71d005e3964657802e809f08ec0dc8dd4805f08ec3d68189005e0a1c4cd404d80662fd201cc963006f265c4ce8b23128100ce2338bc5044e33d2013c5fb047a0b546e4402592c206844b140218bf63402003c915034a247a002c5d90ba2240c46f4001938600144e58027067e009448c801b000e00844bf8001138e21d4201817313920d944e781a7131e00cc30788c9052e23d43e3810b16ca079a019c025123200144e584030002271c1878007004e006c19f817313920d944e781a7131e00844bf80390d322aec192838f072a23d46ab80ef01fe014c59e4005804e0cfc0038001138e0d8c4e480051385009e39780271392270c010897f06b20492013c001138e028c4e14007806e00cc010897f004e00044e3802512322c5c00380a908ee259c4e6844f090210dc6be872b0e2210ac39d4033804225fc0138001138e009448c80ef003600dc019800712ce11dc24089cd139235f4093843700fa190a01bc9cb004a21d401b88d51482103c2374037938a272c20a89cd004225fc23d836a804f251c4e2802112fe106c4e6841908ee272a002ce6700fa0012010c9c30002271c0108037024200044e380251232270c013805100aa013419f836300b62712026c051138600dc00089c7004a246402688f500e60e5466d82330c2d013602689c518ea0172026c04f009a015202ec051004a24644e18027006e048400089c700b701e44f8861100610136000803910ea2de418a800d00220f0c02b8cdf0ba604140758bf70099015e1cf821d1819013e0278001138e270c1878037004a24644b38437118e192435784f1063a236a027c0251232270c01380370002271c0278967012e03c421b8057016d013e03c804f128e014401289191386009c00089c7006e0edc090845d0cca189c07786111a8600c42238c7507f62de2027c05508fe009448c89c3004e00044e38037007221d404a8abd00ba03bc47a841b138a2de4008800d062a03ac027868b009901564e58001138e270c01b83b70242014402a40578c66231a028c05703fe270c00089c7006e0edc038833f00ea27144dd84150836272c4a3836900a2016c4e789b9032a12f203ac33f00720d8c1e189cb082e251c02d806c80e3270c00080390e5e0d6c63a89cf07860cec267805915d1016e00089c7026e386c13d40518072081410389c116da274201bc9c3139a00dc00089c700a20ed44e283ad13920ee44e880711396009448c801b1dc6184c329860f0d321834331805b075600e4201830f064a0e3c1ca837511ea236c4b3813b1a1e01b40ca89b7021226e407781c91aae263a038c9cb067e270c1ab807480a3270c03889d1006e272c028833f06860d5c4e2807584d6273a028c07113a201444e0811f006e272c4e68025123200e400d807900ea082c687813b12ce03c4091407180e2270a03acab51dc501c602889c10426047c01b8055139501761ca88f080ab0d6403c8ab503dd014601b89cb139a00044e38039028201441e28c2d136e270c187835900f207bc30686110d2e29ac4e880d11a2e046c08e843512ce251c16b882480a7025c4b34051806e272404081650002271c13989c2806f27344e18001138e11cc010c0a31391001630a868d12f900060128919000a00844bf800111ea03dc0698ed7000223d4010897f004a246407b80d31386009c00281cb071e31d41c84001804225fc00089cd024200dc1cd89c900aa03bc01b839b139200844bf8001139a0ec4040838f00a605841eb400180a22714010897f006e0e6c4e48081000a009448c8a6f00ba0cfc4b388db086a000202ac02112fe020402a814880bb04ec03a4051804225fc03889670236) (ReplayFast.packedGroup 6 0x8ec3978bd9000625320a8c46b02a104ee29b84a8827304e409d8d4c84a716dc24d4241832a2e5a11ec76913dd08ce14282d1042d08be12d85cb0cf61ae4102422d995e1e8c72c8814843f018c0328c928153125405442178bee16742f8893d17e6208a105c2ad1a8d044e6ad850e82231b2c1b5872e813f0ac416480d7013e04440898e1918a60a8a102c4f51aa50156058805480eb165403a42038a7a0e043bd852882af06f4057815683ff168460d41fb84ba2a6a0fac0e1037107be25181eb8b5200ba0f3c53f005d07966578e588377004c29f84a10376078e2958a610a5d07462c985ad0dd21bbc30186d30ae209520e7cb0f0611072641f85da8367058c5794135826a2dfa0c8c3610e5d05b62c5859d19fd04d61e78b8d0a121b92099c2530e4504b62598510824b12642678a5d0a510396211872e810b33ec6174053988a04b40428053085a0abc2e985d91cba0394092405382da174c2ec8e5d055e31140968085085a17740c88133026a2bf468386fb1c1610343cf857f005a16f417c81f30a4a1cbc4d780530e9d06460b682af0ba6176472e8c45025a02142ee858f19c22f9c046842d0ba6176472e82af0322304c3be41918bb20a9c00b862482db0abc2e985d91cba31140968c41010904b64a18334810b05b42ec8085025a0abc2e98e5d0bba31140c883a517ce16940da4191855e174c2ec8e5d090211ec67188e482db1764042812d14c60abc2e98e5d188a0aac5af816d0fd60a1c475416d8ba6176472e816c825b021415785d30bb239742ee8c45025a2b240ef81e3074a05b611a874c825b0abc2e985d91cba0214622848116be03963cf804918d90216157812d050e021428a83490ba6176472e858f03be060c6d08bbb01ca2a0426640858ba6176472e82af188a12546d28084825b0abc28b816d050e04b43978a0312be0d1c1a68481145905b628b8e57055e174c2ec8e5d188a0a1c281816d032202165af808483230abc2e985d91cba395c24c8c450b1e0e1433485a709d61624138895882db0abc2e985d91cba1774155881707f22c5c13a408592be1cba041ca3111dd00f657287228073169474183e3067e0e3c2fc8017032215ec01c85f10bda231424681091746097411384f90a1e25c44f18a0d142205b404183b100020f5c10187010d6100e61f185f9007a123c01c80851afd00e60c883e308d600f42fc848f06e2143c3f481b50af616145b8801702a234d41d183a116c60dac5f38b8d001a327c6b380ef15c6385412e8189129a30d401c403d87c606442bd8e83086213e428781b3050e097460f8d0306f214f401e872c836724bc0d98cc51a5506460e4819107c617642188bfe839317e40c885d719fe143c1f18dd0832306446ca41b3831230d44d6419183220f8c2fc81b308d613e428785f1091a2c6c44c41b387c606440d981b5039213e42878899050e0b4406e8189039730d443641c98bf201b427c850f11320a1c63182d119ca11dc61f41b58bf211b45f2831083670f8c28783708323162c6ca418f9a56245c0d281a1122106360d289a882e7086c651416797b205960d0800082c319fc736415f8ada0c8a0abc49516b22bfc3f881f48293167c6764147991e0f8c5f1413f85662d32095c6931b3d04962fe842d18261302091c459016a04860bf825b058615bc33e40af8fda0642054c5d3055a354416d8d6f01521104057411d8cde05fc65f411b8e260cfc18f4119886236b208bc5790fed006600c8390820315f408040dd8c020372085c017187902860508cf2821304e414c405f8aaa017a083c6011861041619f8728813b02746a741038afe17d2080c5770c9503de12f8da881cb125c6aa40dd80c2055a067c0b507e2033c3628abf0d09036628284b681a30b5c408405b9b8a3682010c5530b46008402d40c192720d5449940bd85ae1dca026cb37174900ce49585b7126d005e00b84670bf22e9a00bc467006635340268ba1086216742c58d631bd22f54060819501a203642db80170bb209741318589088a14bc10f898c802f00cc0268ba10862119c6f48017017a35340608d631a3217e46a386230a362f4c5e540d9806601345d0843108ce37a46a680c11896005c5ea8d63032a0344602858b0b3a2dc46a68431196e14ec6a38295103616dc55980e51c5a25344c2891f12962f6437140d197a600cc6b18467009a37a405e844b0a36351c29286cf07fa161c00b8d19174210c46a680c100da02240878bd50b1616745b8819518960ad407b81c703e62ac447940c18272309c71b4033809a37a400b8ba119c616940198a4d181210ca05ec46707820f1c5fc401788ce01345d08de90892005c5f080bd017e10ac2d58cee817b005c05e83f5017d02f65ea80170fde02f42c5859d0b1102f62fc8d6308ce111c28d8017009a37a45f084db05be0654573855b149a312c5ea844901a202f4226802e802f17e400b857f0aea167436781031a62312c2fc853b169a00ba00bc04d1bd2119c0198bc5002e111c367846302062934607851b16de351c2c6812d0a1a1cbc01ac8b5068e22aa00bc04d1bd22f141e3803308ce17e42f880ef174211242bc858707ea33fc0608103027204042ed8a4d196a0654036806f0a3a187c3978433022e30bc00b80ff17b223fc6088605006a185c33181c913b103062c385f90af2))) (q (ReplayFast.packedGroup 6 0x662c5828709de0cfc2c6858f00ee225c3a68019161a32340bd856480ef0cfc1b3836908ee320c44a80771121006e03c8099026e03bc277833f045615d42bd858b02960a1c17382f302ae2164433811f028e381c0c9801b0506027c41b41578b1a30d20a5c58d186a219209bc5d70b1e39bc6ef40798b1e02fc19f85d70b9e162c2ea8137106a07244218079003e00c4143861305ce0bcc329814b023e210209bc58f1a55027e2eb858f194e1d4a04cc58b01322c440eb81828133060c0eb809f030602642c5833f0aea15ec2eb828705e632bc03a885d0dd2180c0d58283026e2cfc01e8157183506ae2c68267019621ec67d819f10d9027e2c78183067e175c2e785d50cc206ac657809f017e34ac3c041378dc6215a04fc0750dd2180c657885d0cc2175c2e7858f013e072c6d8813710ae1b8c01e41cb995e163467d81ca83af32bc44c41ab80d2019c2ba857b05fa0bdc761827c82af173c0ab41838b161d320abc33301c6359204cc58b00c6018403280870306055c3a685d50131060e2c5828711320606657874c82d3162c40140999b9a02620abc58d1bea06220a3c74d035601d2054c59d05b6085c0548c1a81070aac0ab4045810618fa01fc03f008a204412582d718062be406d8b6681871164061411b856607f2040c0bf134e046c48a40278a7612542d4802680bb09441524041808201743f68ce3002e087c396405d808217e403a86e90d8e01746a882ad1b0a117406680810872005c3a24081808201741568caf0bf2005c0ec814716d608b472c84511015017603a801700420174040838f028e05a40eb87d082d301d422881d70f9d051e3d084510f45020602e801703b1017602e8081012b01d43748603195e0d240bb8168810301742a080810081017601081ea808301d4374801700ba02543bb80411011025602e80750dd2005c3a285c31bc501762e585f90042051c02e818116d60ad46a8845d008e01d437386c1002e060c404880f012a0fcc39784270839060e38a80750dd21aec05a876a830301d437481470302171c2e585af131614dc25287a08303051c03a80170dd2115436685c30459025601081470bf201745b582b5002e16941a48d7f1b222b3202ec235028e17e400b85a50302338c16d85ef0306092c2d2833d19ae017407383ff0a4602546c24183828e08d42d281810496005c2c682708303005c2d485c9030105a60b482728303051c0c086e900e9060611a81770c0609540b4856d0d99051e03a86e90fda051c11a817704b1053640f89010e1d051e29f8c910e590416129856a81bb08cc63180dd18e2134467240dd850a0b4413c8c671639009e28a84b48043009c53e8027004201d467286e90ab60d24301817716422ac40a682088083170c70f40398be20f4c2f7402780720ac400b85fb0b4a32541688c6319ca055462c800319c6060c6fa85c505622cc40138a9100822c141404039820a037472985fb00710376672855b192a08d406e8188820f2bf40834039807202fc2158146820b33947298e3d0302041411a81950e4e32946e84195878e2d7a082c1050302065423d83c7011a0df44ae4181830206567298e3d188637420c0c5fb020a0abc0c0818384361e5a0c0c3c701ba04167298ce319ca38f43978181032a04142e241819ca617ec2d28c691c7a1cbc50e85c505a2394c2fd8c630e5e16a42398477060e17643b640dd85a2338c06e806c82eb37d411b846d12b905a6382855e829b090c12a413b8e0a1d82081c181027503a61a6872e808f169c03a86e90c061634249814d049616240b48175038e011c107834902ee096c058877101d20ab406f84e10cb903a603a86e90c060d240bb82550ada1bac6578cd5014a1dbc04b87f2808f124c0238da502ea071c0748290808f03a40a6858d0926169c125858907ee0d240bb8cd102ea071c001816900ea32bc08181830dd2180c12d86f10d2a19b402387f904e5011e0e385330a72088c02381e30462367c58181ad057a260c0e94175829a163424985a704961624108825702ea2eea0c1c349195e16a4156828704de1cbc0c18199141e265424080a684af03a40a68003092616a429d825709690846108820f841e03a46d38291829a000c2d48257850e060a108c20f01d2169c0a6800302d21634249824b0b1201d437886950dd21aec3018caf069205dc108825b0162095c5768d75012e2abc59083ff17e21d4212bc42517e21e52108c78d0f1e2a1c3c5418384ae09ba0bac18302e9083e2d38493029a092c155858d037a2be410880af11ce334a0b4c42100ea1ba43018169069205dc6de416981d2109a0a6c1690a82124c03a86e90c0605346a08704829b05a4107814d0f1205ec146c0750dd2180c13a416980ea1ba43018169069205dc38287b682d301d43748603069205dc382816901d21aec3de8a870e5d083e0b480750dd2180c1a48177041d09fe03a86e904b3180c107c705041d05a60b48349030601d4374860302ee2eec249858d0b4e09642c4416981d201d43748603069205dc38285a70a7623e45378a051846151c0b487c100ea1ba430181770e0a32bc3e442598b0e090c12c41038aa614ec249824b05b6040c5f6427b814a201213ac7050e4509ce14685630ada19da138cb21092a16242e683fe84df169c249824b0b1a396a12bc00309ae) (q (ReplayFast.packedGroup 6 0x7dc46e82018b6e135c65541f78b3a07dc2678dfd131907de1a481f681bb03745ba4089886211cc0448bfd07d507f6218859d0bfa2f040fbc72f0a2231a42b541e38bfa04fc0f141f1935e264a0f1c5fd1546078c044872c83c735a424740558e0a2b940bb805483b32d0c3a241d7855606fa00cc01919a504fe00c813e83ab006465e41cf803233a20e5c0191729072600c88d4837f00645a641b180322cd20d5c01908f1069e00c8a7683470064533419380322dc20c1c0191941060600c85e881930064064417d80320dea0b5c0191aed05a600c8b6e82cb006471f4161803229520aec0190fc5056e00c8c2082af00645fb414b803233820a3c01919bd04de00c8316822700640f8407380320bea024c0190bb500ae00c8588803f0f8c00f8545075201246628072803f2a34741853d003e00ac1d081131b42398446b8798822714f41d483a1070600a4089842b06d5044e00c801b1c4e0dc42058658805714f41d083831cf61afc217858317f6051c614401f803e00ac208857f1cf6104c29e83a10a4e14941d48003162a294c6ad877f026e1e62015c4111cf614f41d48113165a00bc0158cd8822700640b5828e803f006429e83a10a4e0ea41c18029003e103435f8659026e0db458a8112803f006429e83a900520e84293852507060e042058a4517fe06fc0b5873111aa007c143414780360dc209bc3631ac104a637b815d0195049e397899516f227ea08fc4a7097d041e00c8a7a820710c452040f9807e0cba03fc17b0462075452b405195d61bc434a86e714921ba43418cc9152e26845528b0100a2049c106807f077e2b7a078c5350b8212b40b08d928147125429d8b8903c60e1c00680a30691031e156824b05ae0a7c70481c101ae01b204fc10309221a9407c817c81330c84397407d8b42387203ccb1d126900d600c868a80630064527401f8c02041a00ec6e90de2180c34a825b01e22c0a00dc3d116ed006603c801b003a026400f85d50032175c2c681891982056c0d0887910e208040e388771cce183433181b0803f01e400c858d003600d400e858b10fa21cc73981a3111a145c441801f067e12ec018860d0cae326203cc01d0032163403c8189162a071c04f8887105201f4441409f80f216340c481c7162a006c00e81a110f2209c43b807d872e0d5431540798036026201ac01b003216342c5850f09f2047a00dc0190b1a162c00d850f09f2318444680c7003216342eb85d502c6051a00dc58b0b1a04a400d818900f200d425d801d013e134428b8137067e01f44574137897616342bb85750b16139c28b833f026e06944374137834a21ac43481f70d461ad4584412980f200d400e858d09ae138c45c88c3034a22644368ab70366098c13388ab105e228c0948856803701e401a801d0b1a162c00d88af116a134428b88b7067e0694449886b0366098c13388a5105a227c4288129872e04a456d401b806a007400d84d1013f39d46e7401b838e01e425d801d0b1a15dc2ba858b09ce145c19f807d003622b40fb86a10c322f340d28831036621ba00dc3af0032007473980790976006c4dd889080370ebc1318267003626ec427401b875e006c10383af1d261b7203ec0191ce622ec4538207159e22541318267114204a44294079806a12ec00e8019111a221c26b84d100fa2214447834b10fe098c1338881109a084c0948acf110500d600e80190b1a17540d4888700f206cc44183a9006a20a203cc0190352027a01ac397195e05a200ec01d006a006403c809f834e218203cc1a9003b01e400e8369026d026600c809902ca218204cc019034a067c4394079806a00642c6858b0a2e031c446401d80f212ec01a8019013e052c19f801d10c221b4435809910d20c340ab860d0d3e0cb41de886f09a205960d0885e82af00647748860803b027c00c801d034a221200ec079013e052c0ab801906de00740d28882803b007419f84bb00320c340d2819f10e6134444783bd065a1a9c30a8ee310b611ec20a888a82af00640d288888297027c2c6858b0296145c45f414b8e5e0d641a688a4813f00d404f858d0b160d9428b4137806a027e04f886c80f3006403c888d006a031e0d2886c813f00640d2888c80f316342c5850e806b00d42c58180806b00d403c836506c622fc2c5858f143101e601a8079013e0dbc063885704ce04da0a3ccc1031104de00c811f911a068443d40c7916a106c23988c0813f00d403c80190b1a15dc2ba857b0bae173c2c5836919f6143c04f80c7050e047c09b81cf060e13b410482cd059e11a459c41378aea15ec17a8a3516a5047e06388b10836106445e409f8b1a163c0428079013e20cc00c883b04ce068441c409f8b16163403c850f19f600d41b480190bae173c143809f04ca2c5c183409f8b1a173c2c5858f10aa213c2018c970e821cf43a180030c521c8a01ac72f1cd600d42c683c300f71c9c19a4079912200642c6858b10fe01e444c85170a1e0d9425d889302ca006443f807b0b22226c1de89ba80f300640d4887e803301e400c872f0b16163c237843311520d6c45f4099803e00744344035806a0d3c66e4079803239aa00dc9bb113900662eb85cf0b1e175400d8019017e01dc17e8d2b039101de0458b248033006c04c815501de022c2c5828716a2226c00c882b1cde35140cf8af50001) (ReplayFast.packedGroup 6 0x6dc6ee855704510136018880d0f9e01343ba4047808e01560188746809b1cd43dd404b80621f0a021c0df006f0ab42708b3280631d9c39b80430b52128c28b804b0e4e32bc01b8031050e049a025c04b008632bc25185a90a2e0a1c5d4404b806200da021c0750dd200dc02180550496012c0588b8702ee197a025c24b0566007c02580750de21a5437486c70a8a305c08a8c07019a035c3a280570116013405e8be907be371a02bc0d7012631da02ac037008601d437486830c060154391404d828608ac03982ef0f9d010e00f8d2b00ea1ba40bf8b8680730ac40d1403783ca07bc03a86e90c0605fc00187050f1100962238744804714cc110401b899613540154019809a2a8c28b4017801a1d3a009c9f913ea10dc4b4400d803610c43978017020a009400d8023086200645bf8013001a00dc5448187131a344c1318a9a806f006c011843116fe00340098b8b004a00642db850509ae062c655402582e6008c236846b00da021c00d8477002e10c4397842d003204145c58b7f002600440068d490072043c0128037030e0362012c01b085a008c21880170e5e04145c58025003216dc2828189186a0202012c02500c6006c00b80430a8207f2021c01b002e10c439783a114de0412012c02308d611b403680250a7a322a012c02308da11ac03680250086006c2db8023002e10c439780190312015c5c58a6f0746021c1004057831230d465c4043804a006c216801708621cbc00c8037831202fc0608713186a14044da8355136100962a0801b0046005c218872f176e2e2c08240239a36167467a8017003610c439781050b3a09ac6c48a8904ba04da00bc01b085a006400b859d08e633d468d8025006e3524534802302b600ac617825d04da32aa011c01b086200dc2168d4908e6346c1e3801714d2010c24a859d19ea00640b28b79017e03bc012872f0a3212842908147153204341d383eb00de03fc47f8c1117b2008c4ec4043802e00dc00d842d1a9229a405f84731a360f1c2ce8cf5090210c4156820b00ae042428c802a806f00dc00c871c806f00dc00d84730b3a33d415b84810bfa010c6a887230112043c066817b0dbd010e170801a806f006c2168d2b003611cc2fe80371aa200f201bc017003610b421087450cfa1af4632873e804b0b4411c401b8df233342ce85fd0086006c02d8c688037010c00c8aa304761be4671801b199a005c3a2859d0bfa142c0a4816d0b0e093412f826104ba092c612840d151e30d4391894d004a1cfc067803680870064551823b19c6006c2fe8111008601ec2ad866a80f71cbc6718a4c80b7157426781fb0301010e37c8ccd067e07c4131825f031e06c201cc0170b3a04e40858e8f01cd006e00c81890036023c088401b803206245578017186611b4235801b071a333400c8189096212cc2fe80e10152365a00dc3e70296016a00cc5fd0072044c00d803900861be466680170bfa006454d8d1b04c601ec39380910dfa14fc0df851103be13f4296407b803200e400d8d1b0bfa167468580170a86055c50a81190e5e010c0708e4d030a11ec3cf80bf0269006600d80390086005c2ce85fd078e01ec07185eb024a038408c85431a161a1c726872f02ae077c50a8b8919ce0f9c21f8019081a028409ac8e90e2904960218ccd024a154c288412581c6006c2ad846481c701ec02185fd091501ee021801b08f630ca00dc07b008600e4666808f0e4e024400d8d1a812317f409a408f8bfa038408c8cb680f70444021c42d0072010c24085fd0226034c218847300f6346c1e3872f012216dc2c880e307d6023c0b340e385c2010a069c2b31bbd024606e859d008611cc67a8431085a0b845448263017e38dc120891c80f7346c65b8b7904d613647178726808710c40218cb701a600e42188043196e157403d40438862038a01cc0430072023c0438091086204942a2880701c50496048842d0862010c01c8087011e022c0328061024a29bc19a80111a92242c218872f085a005c07381510b6e05320a8cd2b0181049604884310e5e010c01c808f0209038e082872e8123010c01c808f011638a201cc04302e600e4551823e8073010c071859d0bfa01a423580390482024424682a905663112071c1730b3a01b40ba86608123346468d859d19ea17f40248431012201b40d7821d0621024668d859d19ea17f40348ba301c5010e2ce804303e602440928a23008616740f98091024a19c467a854f029631fc18882e107d5049600b846d02a1024609283e90122333437c81b502d206c61a4851082d317f40b481b0831f167454d84c709a2064c731416984ba0e22092c53f0122018c6158043036a07cc2ce85fd02d2049463081bb06d6073c4a9896f1a92063a0ddc72f137e1b2a0dac0430a8a3222048c043036a10c4397804303e6005c3a2859d0122120423b815319ea346c5c9852501fe2a241358a0b12da10dc503834b13f9024602180170b3a02442398cf5037616dc0f141bb9ca206ec4a48caa83c72a24131898c836b0f9c4d982c11779052e0368c2d1b6904966df872f199a005c09286ca818324c406040dd885a34aa021c1e30b3a17f471680dd0a8a010c17081b502961234235806d03ee19ac112898c83ef16dc5e082e3042d03760f18e2d086216742fe8089036a0374246846b0e5e041465b859d0302)))) (q (q (ReplayFast.packedGroup 6 0x38b400141459c3a000a09dc0051a9504e66338002826b31bc00141279a36000a092c731000504860028bbe82332aa400141158862000a089c5b9000504362d98002821717f400141098b62000a083c5a1000504162cf8002820710bc00140ff800a1f3a07cc0050f9503ce00282e481db00143ea40eb800a08fa073c00502b1038e002872481c3141400140df8a12000a06cc0050475035e285800281ab16dc00140cf800a1e42066c0050e31031e2da800280fb01f400140c1800600140fa4077800a01da057ca370005029e00184ef1c3a01ba04fc16f032d022e04581030005022e0458a0904ee27da045c08b012f10b400140919482000a045c003012e0244495808b1481025e002894d066d024600180bf1a9217f4685816113ee018c2188dbf090e2e34088408b8006001421885fd0122278411d8661013e025c045816102b102466bc80a7035206940358a0d012226aa053cd79035228345a480f4813f001400180b10476027c04bc0030bfa34ac6858096813f305c06e4091930e024204dc0050312026c3ed823b10c5020e0028003047627742db89e8801b003400140399b7e000a019c4f50b82027a002c003050a00e40418d2b000600e404180bf015e2a8c2108b45000a02f4044803304d2029a05ece11124a071449540af800631cc3a38003015e020c01c8d2b017e1b2404c8924815f020c39f404981320482002c0390106001405f8048814f000c01c80831546001423980bf00aa24b45378b791252004418a80eb120a0092009c013007d024e4d4807b134d00e60aa81070006024c0418039056217fc1848bc916760c1455c80f506320cd204bc06313ed012e025892681272d14001408980ea249a028c06f0e8d00b6016808902e20144510843712e502260b88051144d00b64ba81c50125004e016801280a700c4704402d80f6025a014c003085a003471a85fd014e0aac0298e2909161174044808f00ce104c3cf840d016200b401483ed0afe16f417c81f3035a02ba059c17f0f8502be39181330d8a1c5c15c870c8153320400140a7800617f471a842d081a04440108a511952029600185fd001a38a471b808e8147399404740398c0200e2050c675039a2a4a02ec153121500561fb8a45002a176402e4097940225ac21b89fc812b071403a89f280ab0154492409392ee290c21b8a3e812327dc03d89fe811f023c2454015802a070c512852f079a2a2a047cbcf008d0226010840c810f00c401f40638c721272024c049125d015603d8926809324940318055125639344934005800a020c6954005816218040aa82b11bc200141428002800b0c24024808703da0012041ce350005011671a804481030f045454037806e00fa03dc3470e5d01d61a5872e80e713ec397406f8a021cba031c3530e5d01561a2872e80a30d6c397404d86ba1cba025c32b0e5d011e21a8470808710d41ff4041886a03b201fc44b0e8900de1c287448063037c3a2402f87f61d12013c24f0395000e001874c80430fd43a2401d849600aa001c0750dd2180c02a834902ee09d400187ed003a000c01080470b5200bc29d849506922b4c0fc4003803a009c00183490a760ab40248b9d092a010c557803701ae00c405181c30382029c526815309060dac2a687de8063125429d82031916031a001c01d055a011c001824b008200fc01840418b52000c0f3403f853a06f401f8c031ae62b9c06d804a804f00741568047004e000c020853f053a06f407c803f1ae633ec573804b81aa389459b8bbf16ce35ec24f4041804e00c600181ea804f011c013401d808e007401880410fda01ba020c041046a05dc14640418062012c1a4801d003e01040ee8495015e36942778177051607846c18da10dd2151c30187050276096c38487b9016a1d6a025c0470b5214545d58031803a00c429f8041168e0aac2d48021008e01d467186e90a1e180c39680630096007c65a872f16960a1c4af404b846a2b2c02540318062041c00e4031806232bc03d804d00e61e0c4068d3d012d013603a86e90d7600c4026805117221d72028c075009a1ba4301803115ca37c455580510ec501ee03a86e90c0632bc018804700f6020404487d30f621c140bb80830469022603a803100a21cd43e14083803a14fc02385a9003e1cbc2898b4b065628ba028c0750dd2180c657801d038e00c43ae870502f20142040c0310e9101ee018881d00e7007440882b7055606f403a86f10d2a00c429f86ed0a8e2bc4660822b05d61f52037c53f0105007600e80750dd2180c01885a9005e1e940018dd30f85007602385a9092a1c740bd801d00e601bc03a86e90c061c143db875f08b60252039c01d0e3a05ec13f401d8e3a05ec03a86e90c06096c12a8247049215a42b986f10d2a1b9c52486c70cda32bc0018289092a011c2d4807300f60e3c03783990e8a115400e87870eca08c46cf8b0305760af44c1866503a6191c230401d82f61ba43018255048e09242b9825b0de21a543638047016a02cc40787cf1026367c581801d05760af40a2843b087a23b40e8407b8e3a05ec03a86e90c06096c03982550ada1bac657807b19aa09ec69080a51aea02d43b7407b808e1c740bd80750dd2180c12d80b11d06009a039c53b092a011c1a48ad30b5203ca037c01f0a2a369202dc7ab04621f5a02bc53f0932) (q (ReplayFast.packedGroup 6 0x9401381a1003a01344f34027809a274a012c0010036002406a80110222135c4ea8025034227a2012c00100120354008811109ae007606c8a65030e313402b401b8012038406f80630002002406a80df002204442678a6f00b1006600080110012037c08680d516fe121a008c0010022002406a8019198e3a3406f810d09de006c0b08c49030a03a200dc0010022002406f80d5198e3a34277807701d200a40c240198002002406f801101aa023423d810d01fa065471b815502d602e46ff801b0076104a008c0010012038406f801109de035404680fd003203a40318b5f078211ec00e8025028e009a012c00d01c213bc0128a2902fe1d3c12285c10e46021c2288a74804b03843a3401d8012037c008816d16bd0046008802b0039004600080091892037c07080d5002200940c4802d04ee268a016c17f005900960008011001231240708189004a267c016c17b0f490096000800901c200440c48c4902fe267a008c011004e000400480df021a0354060809908f6133c09381a90786135c01280e5005900965378117004900be50b8951128a253a016c45f145500ae0008009021a0582008c08d00220076046805f08f6050c0a680071a4600dc39f871d01a21c8c07d87148023000429e8009021a04140a7818302c226f2004c0350902002401a8105028a11dc01f8a6f003a2d8c016812f0056005c0088001020a05145378045004a160c0178d8b1b12098c0a28063028a01444f640118082004467d80c9066a061c4c6402b800200d4082814508ee00fc5378045001200740168b63001a031c21081430496055c1558137030214cc0b680db0062010c06e8c7d056e170c015845107e2018c202402b8b8603fc52582ed08a61a3c20f87f4803b00d40828145007e29bc23b8045093200b4015803d0496007409b81810086021c0b6403d893204140158e170932053c0a9803d18aa294c298403f820a05140014009801200d201ec105093213a201ac1050216044a013c0ff002708c43d0400f9242068448d40098002035410a40058e7e002403b800101b211640d180048013000439f8459017e068c41e8009001e050c002c005145230e40614005801a042c01a81350e4600f400286030cb61d22007c10b1a6e0bbc3918691006a28a44844009817e062461a8912800f038c118817b1a56071c05f800702b60022003c0e3046205ec69581c7017e001c004c18901b2244a003c001001a071c695817b04b619f435e80e3046202fc0d180d9107a1c5439f817b08b22b843a780a1092a1c8c00e83ed080e09dc2044005814e0122001c001022203546d54001801a001400080b102e6024408a80090a22004c0038965000601a40c3800f007e012c1ef80750115001e6538b17019605e40dd80b102ee0172001c009000202c40bb800700ce05e40138055000604ec0b3805d85fe34aa001c013001200040bb8091022a09e402e81b301ea1204069800280bb00240098001016205dc02581751a5501560bc81ba804f041c18040078026024408a81730012144400080b10216001c6af803f004e012c01a81ba809705dc048811500c601aa013c091022a012a003c013012204540b980090a22009c0cd800700972dcc07a403f812204540b98511033605dc0c481b3038e03d42408cb500c605ba003c009000202c4036800700ba06ea013cdff04f2089c0794013812204540b980090a22041c26b84c9099e072400e800f024a1c9c655817902b205f2007c1070392007403481b502f9002604881150216041c0b8849500120cec0d580690496064c01f400982e6024408a8421000e02bc06c8185037a020a003c00102ee34aa002c001016205dc048811502160024008800502e20ce40038101012a329c0458d2b08e612040878013073629ca003c00f020e05746ed8026800b024408a824f02e6144467d8005039232ac09c81a70432048407a40058122045467d81730a22135c61a8092800305dc02580050002051c05f4001812204540b98511031a24540b98091022a001c0cf818702f2000426b8b730112022a025c00502ee024408a810b02e2342c05f80bd00a900160bb8091022a042c06c804b00f605c40028d9d1a9204f436c8339097232ac07a8541178e0672025c4a30349001606c8091022a247c05e804b000901ee0bb8091022a03640cb891f1a9227740e2807b01162de44ef407580ea02b20d2c0d9037501ae035809282df255449288fd17be2622035c1a513b900fe03581b502dd00b6016803e837b01ec4ef41bb831230d40c2899a831b1c9c02a892516f20714045417d82ba3662056c18d13bd027e04f8dca8157042c245402b815a02ac01540e981d209dc0be41af8216256a0bec07b035d03a64f280e913d1006e12f801a81bb097c0be405b97660442001c0dd00050016002805a802f005c0014079800a01e2022c045000506e61058002836f07fc00141b5800a2a7a0d8c005173d06be11e8002835300143ed41a3800a28c20cbc0050371063e00286d0831700140f44187800a2cda0c2c005129905e6002866082ef2a540014175800a2e120b9cb5b000505c62dd800282df255c001416d800a31120b4c0051735059e002881682cb0b2c001415b960e000a0acc00515f5055600288e482a3001449a414d800a17720a5c0051c4905264778002828f) (ReplayFast.packedGroup 5 0x4640b2801b0046103400181db055a02ec0138a450016062c542818900e22b9a005ca450606008a001c01b081a0fe42c3801d0002042c08c8023058a000c03382d9033a01e414140038036003420680210006042c04740038002042c08c801b003a10342c381cf00360004206802107f2160c209801f004602340b4800300160052001c001003e0f8400d8413011a05a4006840d07ee008404085870b06042c08c8023007606c415085d90441000600180290001000e00d8bb30046092c00e800903aa0092000c00d0036000400c8003007a103200cc00100460ab4004802b1746006408581db025a009c00d85508003008c125801d005a0b1400080090362039c0a681311d0d0006000800d0036042c04780348003006c277806701d60002016c01b082500a6006801b00c201945ab81ae80470034018802902ca042c08c801f020631ac2c18587020e104c0e783e100420fdc0408023016200bc0bf87c5005a1ffa017c02902ca042c08c802f028600c42cc803302fe2062019c011016605fc2f180ec806300a40b2810b0232007c081802f18d6160c2c381070826073c1f0802107ee02040588143004600c453887c30b86370c51d40318b96114c12d867b0d7200c43da82050f6500c601882050ff900c641083e501f100be08581070052040c089801f023200945e780ab0e0610fc20985830b0e008404e80470146019c1418561006500a608381490036103400d8031021600a4004847b011a00bc0d8814d02a2330c0ce800b0f3d00be01480090036042c01780af015100be08380310b0e0754014814f025211ec00d80d9030a00ba014c03f020e00c42c381d5003613bc01b8041078a011c0bc8001805206140004041803602aa01fc031003600f601b810b09160fe408583c5008e050458e80a5198630dc0cc8163154e02a201bc045006b008400d840c8063041c0a48025003600c2019cc610a6100c6004805a804b042c04b848e802300440188025006200442a4854b01ae1c740718747006604ac35282bd0cc9009625d8547004a006c27780d9015206146008c0f000100c600880250a8e038c0eb8723057200c406b8da1035a04cc0a3811f005234aa018c723097614443a3817f15aa182c51481430269004610a807d00e6011400887470e7e05fc04c89b08023085403e8073008a12ec0c480850e4e06440088031027e34aa018c9330e8e026439f402d88a62a72000c0e9000100ae0db8000804f03dc0004025821a000200ec1090001006e06a8000803309940004011818e0002004c0010012035400d8011081a04441fb801880370004008800901be035408884d70036))) (q (ReplayFast.packedGroup 4 0x7400280070216342c38a40078002006400280ef017e00343a380010e7e02d43a7815b0a86002c00d84bb0022039449d814b013e003a002c0010026001c0098759000200140ad80130e7e002c00d80d9016a02fc0c2871b1241001600080130e7e00643ab80b5019e065c0024013802e042c00980110b82038c00e8185016e0adc15c87231b0e0ab412581d91b82114403f871c803b00643a340138002007400987bd0216060a00ec00101fe0ae44eb87a08027007400f8013000235d200fc0010f25004e00080ff0022165c55085c1002602dc15b87bd0f420ab4125807f08a6014a00ec0010fe50066001810b0032003400f8d3b00421c7c00e81610e7100760bf84f508ae0072010c10b02fe13d429b8cfd15aa1b54391867f030609540af8738803f042c27a85c1003e00840c183230e6d008601080110b2e05fc3918275154219ec6b580cc8043051c00fcadd0031007629a804e8033003400c84f502fe2e1c248825b0cfa1af43a787070dae165c00885e1098a0fbc062401982fe08ba00ac51100170854000800d0e9e1cfc3a3817f00161cdc61c845701e1002e3a3817f020e002c0c280a7031d002e006800b0e9e038c2a2811b03721c8a005c0030e2a116405a87470006041c0a2806f0091000e39f8001808a006c20980010216) (q (ReplayFast.packedGroup 2 0xa000c00100160384001c0050e950006000800d000617040a3809a80071d1c00680150016006c277800300120004071809902fe047438380070b9612bc0a380ab0daa062406c845d0cfe095412d874f0ad210044bc85e4800f000400584ef0c7a051c48640018e8e000439f800b09de02640918714800b) (ReplayFast.packedGroup 0 0x10072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22166 : (runProg 6 (evenMask 217) (s22166,get4 s22166 0) p22166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h107 h110 h112 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u20 := (R (R (R (R (R Z4765 u12 12) u56 56) u76 76) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4796 u12 12) u56 56) u76 76) u90 90) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22166 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5744 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),(R Z7751 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2149,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨(R u7 Z343 7),Z6498,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u91 Z1392 91),(R u112 Z2498 112),Z3589⟩,⟨⟨Z683,(R Z6995 u28 28),Z683,Z683⟩,Z1652,(R u20 Z2682 20),Z3879⟩,⟨⟨(R u26 Z882 26),Z7418,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u117 Z1900 117),(R u121 Z2957 121),(R (R Z5044 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5867 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),(R Z7803 u98 98),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2242,Z3380⟩,⟨⟨(R u65 Z421 65),Z6582,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1496 u125 125),(R u121 (R u117 Z2551 117) 121),Z3644⟩,⟨⟨(R u7 Z714 7),Z7124,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1726,(R u117 Z2757 117),(R (R Z4821 u12 12) u76 76)⟩,⟨⟨(R u20 (R u4 Z976 4) 20),Z7515,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,(R (R Z1971 u98 98) u110 110),(R u121 (R u91 Z3048 91) 121),(R (R Z5274 u56 56) u120 120)⟩⟩,⟨⟨⟨Z288,Z6134,Z288,Z288⟩,⟨(R (R Z1234 u84 84) u120 120),Z7844,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2334,Z3441⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6702,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R Z1578 u27 27),Z2623,Z3716⟩,⟨⟨(R u71 Z751 71),Z7204,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1819,(R u126 Z2815 126),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R u117 Z1064 117),(R Z7588 u28 28),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u71 Z2007 71),(R u62 (R u57 Z3125 57) 62),(R (R Z5563 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6358,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u91 Z1370 91),Z2415,Z3512⟩,⟨⟨Z637,Z6898,Z637,Z637⟩,(R u91 Z1597 91),Z2657,Z3824⟩,⟨⟨(R u1 Z823 1),Z7307,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u4 Z1838 4),(R Z2876 u120 120),Z4978⟩,⟨⟨Z1108,(R Z7692 u28 28),Z1108,Z1108⟩,(R u112 Z2061 112),(R Z3232 u64 64),Z5662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5765 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),(R Z7759 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2161 u58 58),Z3326⟩,⟨⟨(R u71 Z364 71),Z6518,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1447,(R u112 (R Z2502 u110 110) 112),Z3610⟩,⟨⟨Z690,Z7061,Z690,Z690⟩,Z1658,Z2700,Z3883⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z7445 u28 28) u98 98),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u117 Z1911 117),(R (R u121 Z2964 121) u125 125),(R (R Z5232 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6058,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1177,(R Z7810 u98 98),Z1177,Z1177⟩,(R (R Z2268 u12 12) u48 48),Z3386⟩,⟨⟨(R u65 Z428 65),(R Z6614 u98 98),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u126 Z1530 126),(R Z2582 u58 58),Z3661⟩,⟨⟨(R u7 Z722 7),(R Z7131 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1738,(R (R u117 Z2766 117) u125 125),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R u20 (R u4 Z989 4) 20),(R Z7524 u28 28),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,(R (R Z1976 u98 98) u110 110),Z3071,Z5302⟩⟩,⟨⟨⟨Z292,Z6162,Z292,Z292⟩,(R u57 (R u26 Z1245 26) 57),(R (R Z2344 u110 110) u125 125),Z3449⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),Z6886,(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,Z1582,Z2642,Z3754⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z7225,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,Z1824,Z2842,(R (R Z4893 u12 12) u76 76)⟩,⟨⟨Z1077,(R Z7592 u28 28),Z1077,Z1077⟩,(R u71 Z2016 71),(R u62 Z3182 62),(R (R Z5585 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6370 u98 98),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u91 Z1376 91),(R u112 Z2431 112),Z3522⟩,⟨⟨(R Z649 u69 69),(R Z6924 u98 98),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1614,Z2661,Z3859⟩,⟨⟨(R u65 Z847 65),(R (R Z7354 u28 28) u98 98),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1861,(R u57 Z2941 57),Z5002⟩,⟨⟨Z1115,(R Z7708 u98 98),Z1115,Z1115⟩,(R u112 Z2074 112),Z3255,Z5696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5786 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),(R Z7766 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2187 u98 98) u110 110),Z3353⟩,⟨⟨(R Z386 u68 68),(R (R Z6538 u28 28) u98 98),(R Z386 u68 68),(R Z386 u68 68)⟩,(R Z1472 u30 30),(R u57 Z2509 57),Z3615⟩,⟨⟨(R Z701 u110 110),Z7082,(R Z701 u110 110),(R Z701 u110 110)⟩,(R u1 Z1672 1),(R (R Z2715 u84 84) u120 120),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7494,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z1925,(R u57 Z3019 57),Z5241⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z6098,(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R u20 Z1193 20),(R Z7815 u98 98),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u112 Z2285 112),Z3413⟩,⟨⟨Z440,Z6638,Z440,Z440⟩,(R u126 Z1542 126),Z2590,Z3689⟩,⟨⟨(R u71 Z736 71),(R Z7147 u98 98),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1794,(R (R u117 Z2771 117) u125 125),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R (R Z1046 u5 5) u53 53),(R Z7544 u98 98),(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,(R u7 Z1986 7),Z3106,Z5515⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6206,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1279 121),(R u62 Z2354 62),Z3471⟩,⟨⟨(R Z620 u5 5),Z6890,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u91 Z1586 91),Z2646,Z3778⟩,⟨⟨Z798,Z7245,Z798,Z798⟩,Z1829,(R Z2851 u53 53),Z4925⟩,⟨⟨Z1088,(R Z7596 u28 28),Z1088,Z1088⟩,(R u71 Z2022 71),(R u126 Z3201 126),(R (R Z5629 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u4 Z335 4) 7),Z6402,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,(R u91 Z1381 91),(R Z2453 u107 107),Z3534⟩,⟨⟨Z653,Z6939,Z653,Z653⟩,Z1635,Z2668,Z3864⟩,⟨⟨(R u65 Z854 65),(R Z7360 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1870 u68 68) u98 98),(R u57 Z2946 57),Z5010⟩,⟨⟨Z1121,Z7727,Z1121,Z1121⟩,(R u57 Z2089 57),(R Z3260 u125 125),Z5711⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5854 u56 56) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u71 Z1163 71),Z7778,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u43 Z2198 43),Z3373⟩,⟨⟨(R u1 Z395 1),(R Z6562 u28 28),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1485,(R u121 (R u117 Z2544 117) 121),Z3633⟩,⟨⟨Z705,(R Z7097 u28 28),Z705,Z705⟩,(R u65 Z1703 65),(R u117 Z2746 117),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R u91 Z958 91),(R Z7502 u28 28),(R u91 Z958 91),(R u91 Z958 91)⟩,Z1953,(R u57 (R u43 Z3030 43) 57),(R (R Z5265 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6118,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1229 u84 84),Z7827,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2318,Z3422⟩,⟨⟨Z473,Z6682,Z473,Z473⟩,Z1557,(R Z2611 u98 98),Z3696⟩,⟨⟨(R u71 Z745 71),Z7165,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1815 u67 67) u107 107),(R u62 Z2792 62),(R (R Z4858 u12 12) u76 76)⟩,⟨⟨Z1054,(R Z7578 u28 28),Z1054,Z1054⟩,(R u7 Z1993 7),Z3118,Z5543⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6294,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u62 Z2367 62),Z3500⟩,⟨⟨Z629,Z6894,Z629,Z629⟩,(R u91 Z1591 91),Z2651,Z3789⟩,⟨⟨(R Z805 u76 76),(R Z7255 u28 28),(R Z805 u76 76),(R Z805 u76 76)⟩,(R u4 Z1833 4),(R u117 Z2865 117),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z1103,(R (R Z7644 u28 28) u98 98),Z1103,Z1103⟩,(R Z2053 u56 56),(R u126 Z3208 126),(R (R Z5650 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u4 Z339 4) 7),Z6430,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,(R u91 Z1388 91),(R u112 Z2488 112),Z3566⟩,⟨⟨Z667,(R Z6972 u28 28),Z667,Z667⟩,Z1643,(R u20 Z2675 20),Z3875⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z7407,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,(R (R Z1894 u5 5) u53 53),(R u121 Z2952 121),Z5019⟩,⟨⟨Z1126,(R (R Z7745 u28 28) u98 98),Z1126,Z1126⟩,(R u121 Z2119 121),(R u126 (R u112 Z3293 112) 126),(R (R Z5729 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5750 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),(R Z7752 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2151,Z3318⟩,⟨⟨(R u7 Z344 7),(R Z6502 u98 98),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u91 Z1393 91),(R u112 Z2499 112),Z3591⟩,⟨⟨Z684,(R Z6996 u28 28),Z684,Z684⟩,Z1654,(R u20 Z2686 20),Z3880⟩,⟨⟨Z897,Z7421,Z897,Z897⟩,(R u117 Z1903 117),(R u121 Z2961 121),Z5046⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5872 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1172 71),(R Z7806 u98 98),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u43 Z2244 43),Z3382⟩,⟨⟨(R u65 Z422 65),Z6594,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1497 u125 125),Z2560,Z3645⟩,⟨⟨(R u7 Z716 7),Z7126,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1729,(R u117 Z2758 117),(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u20 (R u4 Z980 4) 20),Z7518,(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,(R (R Z1972 u98 98) u110 110),(R u121 Z3055 121),(R (R Z5289 u56 56) u120 120)⟩⟩,⟨⟨⟨Z289,(R Z6138 u98 98),Z289,Z289⟩,⟨Z1235,Z7846,Z1235,Z1235⟩,Z2336,Z3443⟩,⟨⟨(R Z491 u90 90),Z6710,(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1579 u27 27),Z2632,Z3729⟩,⟨⟨Z758,Z7213,Z758,Z758⟩,Z1820,(R u126 Z2816 126),(R (R Z4867 u12 12) u76 76)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7589 u28 28) u98 98),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u71 Z2010 71),(R u62 (R u57 Z3130 57) 62),(R (R Z5574 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6359,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u91 Z1372 91),(R Z2425 u48 48),Z3517⟩,⟨⟨Z641,Z6899,Z641,Z641⟩,(R u91 Z1598 91),Z2658,Z3830⟩,⟨⟨(R u65 Z840 65),Z7309,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1849,(R u57 Z2938 57),Z4985⟩,⟨⟨Z1110,(R Z7695 u28 28),Z1110,Z1110⟩,(R u112 Z2067 112),(R Z3233 u64 64),(R (R Z5669 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5776 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1143 7),(R Z7760 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2166,Z3333⟩,⟨⟨(R u71 Z368 71),Z6522,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1461,(R u112 (R Z2503 u110 110) 112),Z3611⟩,⟨⟨Z692,(R Z7072 u28 28),Z692,Z692⟩,Z1659,Z2706,Z3886⟩,⟨⟨(R Z913 u84 84),(R Z7446 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u117 Z1914 117),(R u126 (R u121 Z2992 121) 126),Z5235⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6062 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R Z7812 u98 98),Z1182,Z1182⟩,(R u112 Z2279 112),Z3388⟩,⟨⟨(R u65 Z430 65),(R Z6622 u98 98),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u126 Z1535 126),(R Z2584 u58 58),Z3663⟩,⟨⟨(R u7 Z723 7),(R Z7132 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u43 Z1773 43),(R (R u117 Z2767 117) u125 125),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z7526 u28 28),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,Z1977,(R (R Z3092 u58 58) u64 64),(R (R Z5304 u56 56) u120 120)⟩⟩,⟨⟨⟨Z293,Z6178,Z293,Z293⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2345 u110 110) u125 125),Z3454⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z6887,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1583,Z2643,Z3756⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z7238 u28 28),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,(R u4 Z1825 4),Z2843,(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1079,(R Z7593 u28 28),Z1079,Z1079⟩,(R u71 Z2018 71),(R u62 Z3191 62),Z5603⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6374,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u91 Z1377 91),(R u112 Z2435 112),Z3524⟩,⟨⟨(R Z650 u69 69),Z6925,(R Z650 u69 69),(R Z650 u69 69)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2663,Z3860⟩,⟨⟨(R u65 Z849 65),(R Z7355 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1866 u68 68) u98 98),(R u57 Z2943 57),Z5004⟩,⟨⟨Z1116,Z7714,Z1116,Z1116⟩,(R Z2079 u120 120),Z3257,(R (R Z5699 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5787 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),(R Z7769 u98 98),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2188 u98 98) u110 110),Z3355⟩,⟨⟨Z387,(R Z6542 u28 28),Z387,Z387⟩,Z1475,(R u121 Z2535 121),Z3616⟩,⟨⟨(R Z702 u110 110),Z7084,(R Z702 u110 110),(R Z702 u110 110)⟩,(R u65 Z1698 65),(R Z2716 u84 84),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z917,Z7497,Z917,Z917⟩,Z1928,(R u57 Z3020 57),(R (R Z5244 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z6102,Z247,Z247⟩,⟨(R Z1206 u56 56),(R Z7817 u98 98),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R (R Z2292 u76 76) u107 107),Z3415⟩,⟨⟨(R u26 Z457 26),Z6642,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u126 Z1546 126),Z2599,Z3690⟩,⟨⟨(R u71 Z739 71),(R Z7150 u98 98),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1797,Z2772,(R (R Z4848 u12 12) u76 76)⟩,⟨⟨(R (R Z1049 u5 5) u53 53),Z7550,(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,(R u7 Z1987 7),Z3115,Z5536⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6214,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u121 Z1280 121),(R u62 Z2356 62),Z3472⟩,⟨⟨(R Z621 u5 5),(R Z6891 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1588,Z2647,Z3780⟩,⟨⟨(R u112 Z799 112),Z7246,(R u112 Z799 112),(R u112 Z799 112)⟩,Z1830,(R u117 Z2862 117),Z4926⟩,⟨⟨(R Z1097 u30 30),(R Z7607 u98 98),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u71 Z2023 71),(R u126 Z3203 126),Z5638⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6406,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u91 Z1384 91),(R u112 Z2485 112),Z3550⟩,⟨⟨Z654,Z6960,Z654,Z654⟩,Z1637,Z2669,Z3866⟩,⟨⟨(R u65 Z856 65),(R Z7372 u98 98),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1871,(R u57 Z2947 57),Z5013⟩,⟨⟨Z1123,(R (R Z7741 u28 28) u98 98),Z1123,Z1123⟩,(R u57 (R u43 Z2095 43) 57),(R Z3261 u125 125),(R (R Z5714 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5860 u56 56) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u71 Z1165 71),(R Z7798 u98 98),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u43 Z2207 43),Z3375⟩,⟨⟨(R u1 Z398 1),(R Z6566 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1487,(R u121 Z2547 121),Z3635⟩,⟨⟨(R u7 Z707 7),Z7103,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u65 Z1704 65),(R u117 Z2748 117),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R u91 Z961 91),(R Z7512 u28 28),(R u91 Z961 91),(R u91 Z961 91)⟩,Z1954,(R u57 (R u43 Z3032 43) 57),Z5266⟩⟩,⟨⟨⟨Z284,Z6126,Z284,Z284⟩,⟨(R (R Z1230 u84 84) u120 120),Z7828,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2320,Z3425⟩,⟨⟨Z484,Z6686,Z484,Z484⟩,Z1562,Z2613,Z3708⟩,⟨⟨(R u71 Z746 71),Z7169,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1816 u67 67) u107 107),(R u126 (R u117 Z2803 117) 126),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R u117 Z1056 117),Z7581,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u7 Z1995 7),Z3119,Z5545⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6306,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u62 Z2368 62),Z3501⟩,⟨⟨Z631,Z6895,Z631,Z631⟩,(R u91 Z1592 91),Z2652,Z3821⟩,⟨⟨Z811,(R Z7297 u28 28),Z811,Z811⟩,(R u4 Z1834 4),(R u117 Z2866 117),Z4971⟩,⟨⟨Z1105,(R Z7645 u28 28),Z1105,Z1105⟩,(R (R Z2055 u48 48) u56 56),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R Z5651 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u4 Z340 4) 7),Z6442,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,(R u91 Z1389 91),(R u112 Z2489 112),Z3568⟩,⟨⟨(R Z675 u30 30),Z6990,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1646,(R u20 Z2676 20),Z3876⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z7409,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R (R Z1895 u5 5) u53 53),(R u121 Z2953 121),Z5030⟩,⟨⟨Z1127,(R (R Z7746 u28 28) u98 98),Z1127,Z1127⟩,(R u121 Z2126 121),(R u126 Z3294 126),Z5738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5751 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1137 7),(R Z7753 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2157 u58 58),Z3319⟩,⟨⟨(R u71 Z362 71),Z6506,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u91 Z1427 91),(R u112 Z2500 112),Z3593⟩,⟨⟨Z686,(R Z7058 u28 28),Z686,Z686⟩,Z1655,Z2694,Z3881⟩,⟨⟨Z909,(R Z7434 u28 28),Z909,Z909⟩,(R u117 Z1905 117),(R u121 Z2962 121),(R (R Z5054 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6030,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1174 71),(R Z7808 u98 98),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u43 Z2245 43),Z3384⟩,⟨⟨(R u65 Z424 65),(R Z6602 u98 98),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1498 u125 125),Z2579,Z3649⟩,⟨⟨(R u7 Z719 7),(R (R Z7129 u28 28) u98 98),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1734,(R u117 Z2761 117),(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u20 (R u4 Z982 4) 20),Z7520,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,(R Z1974 u110 110),(R u121 (R u91 Z3057 91) 121),(R (R Z5300 u56 56) u120 120)⟩⟩,⟨⟨⟨Z290,Z6146,Z290,Z290⟩,(R u57 (R u26 Z1242 26) 57),Z2339,Z3445⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6884,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u91 Z1580 91),Z2634,Z3733⟩,⟨⟨Z772,Z7216,Z772,Z772⟩,Z1821,(R u126 Z2818 126),(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R Z1070 u69 69),(R Z7590 u28 28),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u71 Z2012 71),(R u62 (R u57 Z3131 57) 62),Z5576⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6362 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u91 Z1373 91),(R u112 Z2429 112),Z3519⟩,⟨⟨(R Z646 u69 69),Z6900,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1603,Z2659,Z3854⟩,⟨⟨(R u65 Z843 65),Z7318,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1850,(R u57 Z2939 57),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨Z1113,(R Z7705 u98 98),Z1113,Z1113⟩,Z2069,(R Z3234 u64 64),Z5693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1145 7),(R Z7761 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2183 u98 98) u110 110),Z3351⟩,⟨⟨(R u71 Z369 71),Z6526,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1469 u30 30),(R u112 (R Z2504 u110 110) 112),Z3613⟩,⟨⟨Z695,(R Z7074 u98 98),Z695,Z695⟩,(R u1 Z1663 1),(R Z2713 u120 120),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7490,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z1919 u69 69),(R u126 (R u121 Z2996 121) 126),Z5236⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6074,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1183 20),(R Z7813 u98 98),(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R u112 Z2280 112),Z3390⟩,⟨⟨(R u65 Z431 65),(R Z6626 u98 98),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u126 Z1536 126),(R Z2585 u58 58),Z3665⟩,⟨⟨(R u7 Z725 7),(R Z7134 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1788 u3 3),(R (R u117 Z2769 117) u125 125),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨Z1023,(R Z7529 u28 28),Z1023,Z1023⟩,(R u7 Z1981 7),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5310 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6190,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u121 (R u91 Z1276 91) 121),(R (R Z2346 u110 110) u125 125),Z3469⟩,⟨⟨Z599,Z6888,Z599,Z599⟩,(R u91 Z1584 91),Z2644,Z3763⟩,⟨⟨Z787,Z7241,Z787,Z787⟩,(R u4 Z1827 4),(R (R Z2848 u53 53) u56 56),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1080,(R Z7594 u28 28),Z1080,Z1080⟩,(R u71 Z2019 71),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z5605 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6394,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u91 Z1378 91),(R u112 Z2437 112),Z3528⟩,⟨⟨(R Z651 u69 69),(R Z6936 u28 28),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2665,Z3861⟩,⟨⟨(R u65 Z851 65),(R Z7357 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z1867 u68 68) u98 98),(R u57 Z2944 57),Z5006⟩,⟨⟨Z1118,Z7715,Z1118,Z1118⟩,Z2083,(R Z3258 u125 125),(R (R Z5705 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5825 u56 56) u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1158 71),(R Z7772 u98 98),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u43 Z2194 43),Z3359⟩,⟨⟨(R u1 Z389 1),(R Z6550 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1476,(R u121 (R u117 Z2538 117) 121),Z3619⟩,⟨⟨(R Z703 u110 110),(R Z7085 u28 28),(R Z703 u110 110),(R Z703 u110 110)⟩,(R u65 Z1700 65),(R (R Z2717 u84 84) u120 120),(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z7499,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,Z1931,(R u57 (R u43 Z3021 43) 57),Z5258⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6110,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1210,Z7823,Z1210,Z1210⟩,Z2295,Z3417⟩,⟨⟨(R u26 Z459 26),Z6646,(R u26 Z459 26),(R u26 Z459 26)⟩,(R Z1547 u90 90),(R Z2607 u98 98),Z3691⟩,⟨⟨(R u71 Z740 71),Z7158,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1813 u67 67) u107 107),(R u62 Z2789 62),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨Z1051,Z7559,Z1051,Z1051⟩,(R u7 Z1990 7),Z3116,Z5537⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6218,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u62 Z2358 62),Z3475⟩,⟨⟨(R Z625 u5 5),Z6892,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1589,Z2648,Z3783⟩,⟨⟨(R u112 Z800 112),(R (R Z7249 u28 28) u98 98),(R u112 Z800 112),(R u112 Z800 112)⟩,(R u4 Z1831 4),(R u117 Z2863 117),Z4927⟩,⟨⟨(R Z1098 u30 30),(R Z7608 u98 98),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2030,(R u126 Z3204 126),(R (R Z5640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6410 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u91 Z1386 91),(R u112 Z2486 112),Z3563⟩,⟨⟨Z657,(R Z6961 u28 28),Z657,Z657⟩,Z1638,(R u20 Z2670 20),Z3868⟩,⟨⟨Z859,(R Z7375 u98 98),Z859,Z859⟩,Z1873,(R u121 Z2949 121),Z5015⟩,⟨⟨Z1124,(R (R Z7742 u28 28) u98 98),Z1124,Z1124⟩,(R u121 Z2115 121),(R Z3263 u125 125),Z5716⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5861 u56 56) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u71 Z1167 71),(R Z7799 u98 98),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u43 Z2210 43),Z3376⟩,⟨⟨(R u65 Z415 65),(R Z6570 u98 98),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1490,(R u121 Z2548 121),Z3641⟩,⟨⟨(R u7 Z710 7),Z7105,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1723,(R u117 Z2749 117),(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7513,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z1960,(R u121 Z3045 121),Z5269⟩⟩,⟨⟨⟨Z286,Z6127,Z286,Z286⟩,⟨(R (R Z1231 u84 84) u120 120),Z7829,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2321,Z3427⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6690,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1563,Z2619,Z3713⟩,⟨⟨(R u71 Z748 71),(R Z7178 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1817 u67 67) u107 107),(R u126 (R u117 Z2806 117) 126),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u117 Z1058 117),Z7584,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u7 Z1996 7),Z3120,(R (R Z5548 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6342,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u91 Z1368 91),Z2401,Z3503⟩,⟨⟨Z632,Z6896,Z632,Z632⟩,Z1594,Z2655,Z3822⟩,⟨⟨(R u1 Z814 1),(R Z7299 u98 98),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u4 Z1836 4),Z2868,Z4973⟩,⟨⟨Z1106,(R (R Z7689 u28 28) u98 98),Z1106,Z1106⟩,Z2057,Z3211,Z5657⟩⟩,⟨⟨⟨(R u7 (R u4 Z341 4) 7),Z6450,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,(R u91 Z1390 91),(R u112 Z2490 112),Z3569⟩,⟨⟨Z679,(R (R Z6993 u28 28) u98 98),Z679,Z679⟩,Z1649,Z2680,Z3877⟩,⟨⟨(R u20 Z877 20),Z7412,(R u20 Z877 20),(R u20 Z877 20)⟩,(R (R Z1897 u5 5) u53 53),(R u121 Z2955 121),(R (R Z5033 u56 56) u120 120)⟩,⟨⟨Z1128,(R Z7748 u28 28),Z1128,Z1128⟩,(R u121 Z2128 121),(R u126 (R u112 Z3302 112) 126),(R (R Z5740 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5762,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1139 7),(R Z7754 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2159 u58 58),Z3321⟩,⟨⟨(R u71 Z363 71),Z6514,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R u112 (R Z2501 u110 110) 112),Z3606⟩,⟨⟨Z689,(R Z7060 u98 98),Z689,Z689⟩,Z1656,Z2695,Z3882⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7442,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u117 Z1909 117),(R u121 Z2963 121),(R (R Z5055 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6050,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1175 71),(R Z7809 u98 98),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u43 Z2250 43),Z3385⟩,⟨⟨(R u65 Z427 65),(R Z6610 u98 98),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1499 u125 125),(R Z2581 u58 58),Z3651⟩,⟨⟨(R u7 Z720 7),(R Z7130 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1735,(R u117 Z2764 117),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R u20 (R u4 Z986 4) 20),(R (R Z7523 u28 28) u98 98),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,(R (R Z1975 u98 98) u110 110),(R u121 (R u91 Z3059 91) 121),Z5301⟩⟩,⟨⟨⟨Z291,Z6150,Z291,Z291⟩,(R u57 (R u26 Z1244 26) 57),(R (R Z2342 u110 110) u125 125),Z3446⟩,⟨⟨Z493,Z6885,Z493,Z493⟩,Z1581,Z2640,Z3735⟩,⟨⟨(R Z779 u12 12),(R Z7217 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u4 Z1822 4),Z2825,(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1076,(R Z7591 u28 28),Z1076,Z1076⟩,(R u71 Z2013 71),(R u62 Z3181 62),(R (R Z5584 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6366,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u91 Z1375 91),(R u112 Z2430 112),Z3521⟩,⟨⟨(R Z647 u69 69),(R Z6922 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1606,Z2660,Z3858⟩,⟨⟨(R u65 Z845 65),(R Z7322 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1852,(R u57 Z2940 57),Z4996⟩,⟨⟨Z1114,(R Z7707 u98 98),Z1114,Z1114⟩,(R u112 Z2071 112),Z3254,(R (R Z5695 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5780 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),(R Z7764 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2186 u98 98),Z3352⟩,⟨⟨(R u71 Z370 71),Z6530,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1470 u30 30),(R u112 (R Z2506 u110 110) 112),Z3614⟩,⟨⟨(R Z700 u110 110),Z7075,(R Z700 u110 110),(R Z700 u110 110)⟩,(R u1 Z1666 1),(R (R Z2714 u84 84) u120 120),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R Z915 u90 90),(R Z7491 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,Z1924,(R u126 (R u121 Z2997 121) 126),Z5237⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z6094,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R u20 Z1187 20),(R Z7814 u98 98),(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2282,Z3412⟩,⟨⟨Z436,Z6634,Z436,Z436⟩,(R u126 Z1541 126),(R Z2586 u58 58),Z3670⟩,⟨⟨(R u71 Z733 71),(R Z7135 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1792,(R (R u117 Z2770 117) u125 125),(R (R (R (R Z4846 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R Z1044 u5 5),(R Z7539 u98 98),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u7 Z1984 7),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5311 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6202 u98 98),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u121 (R u91 Z1277 91) 121),(R Z2347 u125 125),Z3470⟩,⟨⟨Z609,Z6889,Z609,Z609⟩,(R u91 Z1585 91),Z2645,Z3776⟩,⟨⟨(R u112 Z788 112),Z7244,(R u112 Z788 112),(R u112 Z788 112)⟩,(R u4 Z1828 4),(R Z2850 u56 56),(R (R (R (R Z4902 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1082,(R Z7595 u28 28),Z1082,Z1082⟩,(R u71 Z2021 71),(R u126 Z3200 126),(R (R Z5614 u56 56) u120 120)⟩⟩,⟨⟨⟨Z334,Z6398,Z334,Z334⟩,(R u91 Z1379 91),Z2443,Z3531⟩,⟨⟨Z652,(R Z6938 u98 98),Z652,Z652⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2666,Z3862⟩,⟨⟨(R u65 Z853 65),(R Z7359 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z1868 u68 68) u98 98),(R u57 Z2945 57),(R (R Z5009 u56 56) u120 120)⟩,⟨⟨Z1119,Z7716,Z1119,Z1119⟩,(R u57 (R u43 Z2086 43) 57),(R Z3259 u125 125),Z5709⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5835 u56 56) u120 120),Z35,Z35⟩,⟨(R u71 Z1161 71),(R Z7774 u98 98),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u43 Z2196 43),Z3372⟩,⟨⟨(R u1 Z392 1),(R Z6554 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1484,(R u121 Z2542 121),Z3620⟩,⟨⟨(R Z704 u110 110),Z7096,(R Z704 u110 110),(R Z704 u110 110)⟩,(R u65 Z1701 65),(R (R Z2718 u84 84) u120 120),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R u91 Z954 91),Z7501,(R u91 Z954 91),(R u91 Z954 91)⟩,Z1937,(R u57 Z3029 57),Z5260⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6114,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1222,Z7825,Z1222,Z1222⟩,Z2310,Z3420⟩,⟨⟨(R Z462 u12 12),Z6650,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1553,(R Z2610 u98 98),Z3692⟩,⟨⟨(R u71 Z742 71),Z7163,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1814 u67 67),(R u62 Z2790 62),(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u117 Z1053 117),(R Z7568 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u7 Z1992 7),Z3117,(R (R Z5539 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6226,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u62 Z2365 62),Z3498⟩,⟨⟨Z628,(R Z6893 u98 98),Z628,Z628⟩,(R u91 Z1590 91),Z2649,Z3786⟩,⟨⟨(R u112 Z804 112),(R Z7254 u28 28),(R u112 Z804 112),(R u112 Z804 112)⟩,Z1832,(R u117 Z2864 117),Z4931⟩,⟨⟨(R Z1102 u30 30),(R Z7633 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z2052 u48 48),(R u126 Z3206 126),(R (R Z5644 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6418 u98 98),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u91 Z1387 91),(R u112 Z2487 112),Z3564⟩,⟨⟨Z663,Z6969,Z663,Z663⟩,Z1640,Z2674,Z3874⟩,⟨⟨Z864,Z7390,Z864,Z864⟩,(R Z1893 u5 5),(R u121 Z2951 121),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨Z1125,(R (R Z7743 u28 28) u98 98),Z1125,Z1125⟩,(R u121 Z2117 121),(R u126 Z3291 126),Z5726⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5866 u56 56) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u71 Z1169 71),(R Z7801 u98 98),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u43 Z2212 43),Z3378⟩,⟨⟨(R u65 Z418 65),Z6574,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1495 u125 125),(R u121 (R u117 Z2550 117) 121),Z3642⟩,⟨⟨(R u7 Z713 7),(R Z7118 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1724,(R u117 Z2755 117),(R (R Z4783 u12 12) u76 76)⟩,⟨⟨(R u20 (R u4 Z973 4) 20),(R Z7514 u98 98),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,Z1966,(R u121 Z3046 121),Z5271⟩⟩,⟨⟨⟨Z287,(R Z6130 u28 28),Z287,Z287⟩,⟨(R (R Z1233 u84 84) u120 120),Z7835,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2332,Z3428⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6694,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R Z1574 u27 27),Z2620,Z3715⟩,⟨⟨(R u71 Z749 71),Z7202,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1818,(R u126 (R u117 Z2807 117) 126),(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u117 Z1062 117),Z7586,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u7 Z1997 7),Z3123,Z5550⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6350,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u91 Z1369 91),(R u43 Z2413 43),Z3505⟩,⟨⟨Z635,Z6897,Z635,Z635⟩,Z1595,Z2656,Z3823⟩,⟨⟨(R u1 Z817 1),Z7300,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u4 Z1837 4),Z2869,(R (R Z4976 u56 56) u120 120)⟩,⟨⟨Z1107,(R Z7690 u28 28),Z1107,Z1107⟩,(R u112 Z2058 112),Z3231,(R (R Z5660 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z6494 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u91 Z1391 91),(R u112 Z2497 112),Z3570⟩,⟨⟨Z680,(R Z6994 u28 28),Z680,Z680⟩,Z1650,(R u20 Z2681 20),Z3878⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z7413 u28 28),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,Z1899,(R u121 Z2956 121),Z5042⟩,⟨⟨Z1129,(R Z7749 u28 28),Z1129,Z1129⟩,(R Z2131 u107 107),(R u126 Z3303 126),Z5742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22166 ok22166)
