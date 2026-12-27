import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s36576 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12886007872) (lf 8191327228716233981974) (lf 90117)) (node (lf 58827831894059) (lf 12482723892) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513262256791076880) (lf 981886979388653626) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 958549) (lf 101166076616740) (lf 958549) (lf 958549))) (node (node (lf 109960827576452) (lf 125353386082356) (lf 828755801064947750) (lf 109960827576452)) (node (lf 1466515) (lf 15033221216) (lf 1466515) (lf 1466515)) (node (lf 123709622493385) (lf 9371972920119112007752) (lf 123709622493385) (lf 123709622493385)) (node (lf 3449251) (lf 134705745281128) (lf 3449251) (lf 3449251))) (node (node (lf 1220629) (lf 1026943867054456843) (lf 1044957172629045342) (lf 1220629)) (node (lf 140200686117051) (lf 123151745466408) (lf 140200686117051) (lf 140200686117051)) (node (lf 123710025179297) (lf 1117018059967348836) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359035) (lf 1044936277747367944) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 109956934729752) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 9371999926323713490988) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288167125515646877738) (lf 1130493676355878932) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457387) (lf 7969669061156398088212) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335431) (lf 835595) (lf 891802896910549024) (lf 1335431)) (node (lf 1417261) (lf 119859250413626) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 1116994970223165498) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164312) (lf 1130534359360454692) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11610988677) (lf 1026922976333217803) (lf 8560262118987189125158) (lf 11610988677)) (node (lf 16577405079) (lf 954857684640038952) (lf 16577405079) (lf 16577405079)) (node (lf 104576584825608357357895706) (lf 9150566961834990714964) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244303) (lf 6051198663690790535176) (lf 3244303) (lf 3244303))) (node (node (lf 10671546515) (lf 13422362648) (lf 10671546515) (lf 10671546515)) (node (lf 21475368992) (lf 139646433280040) (lf 21475368992) (lf 21475368992)) (node (lf 15772442819) (lf 1103472077786349576) (lf 15772442819) (lf 15772442819)) (node (lf 3227973) (lf 909801896888844296) (lf 3227973) (lf 3227973))) (node (node (lf 1335331) (lf 119852807929880) (lf 1335331) (lf 1335331)) (node (lf 128107668906181) (lf 109956934729780) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438324327) (lf 1130491477466808342) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375481) (lf 738671708118220820) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630683653) (lf 116553870016523) (lf 891820489096855584) (lf 4630683653)) (node (lf 103915460010125) (lf 139650862661696) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307415701) (lf 8412697187890150195264) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007675) (lf 138001998233642) (lf 1007675) (lf 1007675))) (node (node (lf 1695879) (lf 1144019867529101376) (lf 999910180299456586) (lf 1695879)) (node (lf 11585104751532957909034) (lf 139646432870440) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034775) (lf 1026943867054456918) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 828747002958528520) (lf 3277083) (lf 3277083))) (node (node (lf 10404369013426501148682) (lf 6845431832) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 13624729795) (lf 9371783753541599313964) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 1103509461182251016) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408215) (lf 7010429357724455305228) (lf 3408215) (lf 3408215))) (node (node (lf 55528894275619) (lf 1053967664244621336) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698537163) (lf 123151745466420) (lf 14698537163) (lf 14698537163)) (node (lf 1958121) (lf 138001058578458) (lf 1958121) (lf 1958121)) (node (lf 3359103) (lf 8560172037099036901396) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1122439) (lf 1008900880973791239) (lf 108864000524324) (lf 1122439)) (node (lf 12819226791) (lf 136353669906516) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 981894675970048072) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902398014) (lf 134705745166440) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1187977) (lf 1144030862645379156) (lf 999907982081507396) (lf 1187977)) (node (lf 9224227823600260169882) (lf 954873077803057192) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008928926708908190) (lf 9371954915616207143002) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522857) (lf 828752500516749320) (lf 3522857) (lf 3522857))) (node (node (lf 4228112411) (lf 5771788312) (lf 4228112411) (lf 4228112411)) (node (lf 14295834821) (lf 981879282807259180) (lf 14295834821) (lf 14295834821)) (node (lf 57731273269289) (lf 134703463104524) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490145) (lf 828752500785184780) (lf 3490145) (lf 3490145))) (node (node (lf 1368103) (lf 15704342568) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 1144039658134208564) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 1103489671583268896) (lf 2007251) (lf 2007251)) (node (lf 9060401176) (lf 8560009908611962896406) (lf 9060401176) (lf 9060401176))))) (node (node (node (node (lf 155659) (lf 14227767303) (lf 7453250302382673575962) (lf 155659)) (node (lf 102816082665643) (lf 704564) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839167571) (lf 1116994970223034426) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 134703463301156) (lf 2007253) (lf 2007253))) (node (node (lf 352267) (lf 136348770959412) (lf 108864000540710) (lf 352267)) (node (lf 1387172460461703204) (lf 15301656676) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1117015867454554312) (lf 9371999941716876279880) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211529) (lf 1130525565817438282) (lf 3211529) (lf 3211529))) (node (node (lf 10182981044251920580612) (lf 1117015861950873696) (lf 1044953867785797712) (lf 10182981044251920580612)) (node (lf 140200686117023) (lf 1008926169741606952) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709958062240) (lf 1117021358502264934) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244351) (lf 891820487486242824) (lf 3244351) (lf 3244351))) (node (node (lf 10625612834976808763408) (lf 109958008471576) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933166948361) (lf 981886979388424244) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411765419) (lf 1103486372243030036) (lf 131407411765419) (lf 131407411765419)) (node (lf 3162479) (lf 6051252713483388846100) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1597579) (lf 16643981319) (lf 828753601639006240) (lf 1597579)) (node (lf 1351139264859291684) (lf 128655343566906) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 46734814781461) (lf 7822320312737077985344) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456473) (lf 1130507971215212582) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 647215) (lf 1053944576715079738) (lf 972886382572404778) (lf 647215)) (node (lf 16577454231) (lf 1053936877918584872) (lf 16577454231) (lf 16577454231)) (node (lf 122610245066907) (lf 9371954912317672259668) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 666607517010395144) (lf 3178773) (lf 3178773))) (node (node (lf 48929945346069) (lf 15033171992) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575585) (lf 900814488306352172) (lf 12953575585) (lf 12953575585)) (node (lf 59930162520101) (lf 1130496974085505032) (lf 59930162520101) (lf 59930162520101)) (node (lf 3342667) (lf 1044909887320621064) (lf 3342667) (lf 3342667))) (node (node (lf 11208532131) (lf 136347495612440) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874296258756) (lf 109958008471604) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 69826438291503) (lf 138001058545686) (lf 69826438291503) (lf 69826438291503)) (node (lf 3473785) (lf 828753600833699860) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074084997) (lf 119856096297000) (lf 1044943975939375136) (lf 11074084997)) (node (lf 4228243499) (lf 123158724870216) (lf 4228243499) (lf 4228243499)) (node (lf 1098997070629994644) (lf 8634085138372831739968) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2056379) (lf 1130531061228175402) (lf 2056379) (lf 2056379))) (node (node (lf 7600842271574581133446) (lf 1008916276754251848) (lf 1044953873154637912) (lf 7600842271574581133446)) (node (lf 105016045559979) (lf 102260353220648) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701855) (lf 1144037459110920278) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211553) (lf 8559982879317617229832) (lf 3211553) (lf 3211553))) (node (node (lf 120409073868947) (lf 900814488306286616) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 9371810775139363586092) (lf 15235375299) (lf 15235375299)) (node (lf 9003056068993060733092) (lf 1130484879725854732) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359067) (lf 666609716033650700) (lf 3359067) (lf 3359067))) (node (node (lf 55528894308389) (lf 1144042956669141016) (lf 55528894308389) (lf 55528894308389)) (node (lf 15772377291) (lf 139646433148980) (lf 15772377291) (lf 15772377291)) (node (lf 974931) (lf 137999044706330) (lf 974931) (lf 974931)) (node (lf 3473791) (lf 999907978860281876) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1122313) (lf 1053936877918584843) (lf 1044936279626416164) (lf 1122313)) (node (lf 1581231) (lf 15301640278) (lf 1581231) (lf 1581231)) (node (lf 66526426882073) (lf 1053952271081717832) (lf 66526426882073) (lf 66526426882073)) (node (lf 1148555360443678942) (lf 1130514569895690302) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1812111379) (lf 125351037157387) (lf 972885277557784644) (lf 1812111379)) (node (lf 105565801365676) (lf 109958008471592) (lf 105565801365676) (lf 105565801365676)) (node (lf 1144036915530023070) (lf 9150639022727563657306) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260715) (lf 8191093033839028895752) (lf 3260715) (lf 3260715))) (node (node (lf 6375858207) (lf 900822184887795736) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 8265123224305089069100) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500509225) (lf 137998105182220) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391845) (lf 8781388846397831544844) (lf 3391845) (lf 3391845))) (node (node (lf 10847144907794660253702) (lf 102266124582956) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7449862223) (lf 1144050653250650164) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 134700912476192) (lf 2023635) (lf 2023635)) (node (lf 136348502523928) (lf 8191093041535610290198) (lf 136348502523928) (lf 136348502523928))))) (node (node (node (node (lf 548899) (lf 704523) (lf 882790194729222170) (lf 548899)) (node (lf 102816082649251) (lf 835636) (lf 102816082649251) (lf 102816082649251)) (node (lf 5839151123) (lf 8634058113476532584506) (lf 5839151123) (lf 5839151123)) (node (lf 8121147479) (lf 137999715794980) (lf 8121147479) (lf 8121147479))) (node (node (lf 1400971) (lf 900822189115768890) (lf 999900283486847014) (lf 1400971)) (node (lf 12819308723) (lf 15704342630) (lf 12819308723) (lf 12819308723)) (node (lf 136354476007624) (lf 1026937269984608340) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326217) (lf 138004682096720) (lf 3326217) (lf 3326217))) (node (node (lf 116558232961156) (lf 1144039658134208523) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200551866543) (lf 1026943867054456872) (lf 140200551866543) (lf 140200551866543)) (node (lf 7181475939) (lf 134704670924888) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 8191237149027105013768) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454623) (lf 116554004594712) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874249) (lf 900825483422728244) (lf 57729796874249) (lf 57729796874249)) (node (lf 1126030764498567338) (lf 81372115501076) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3482023) (lf 891800697081954324) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 17046757502) (lf 8560036935707285307424) (lf 7158066364012550996100)) (node (lf 12684992683) (lf 116561118134336) (lf 12684992683) (lf 12684992683)) (node (lf 102762974726248130400632900) (lf 8043735284817523802176) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121531563521933528) (lf 1130525563401519142) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1302673) (lf 954868683179196480) (lf 999906881764573252) (lf 1302673)) (node (lf 1107989974287270038) (lf 105557411659816) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1126021967331803290) (lf 9371972926716181774420) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227927) (lf 5903633718300100444168) (lf 3227927) (lf 3227927))) (node (node (lf 18143619751945) (lf 16643981336) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526433) (lf 1008900880973856812) (lf 12953526433) (lf 12953526433)) (node (lf 59930162274341) (lf 1130507969201946632) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342673) (lf 8560289124092278980616) (lf 3342673) (lf 3342673))) (node (node (lf 11476983971) (lf 1053962166686400536) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874296242312) (lf 981901273039798324) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 17114718443) (lf 137998776270870) (lf 17114718443) (lf 17114718443)) (node (lf 3219847) (lf 108864000393236) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 9060532264) (lf 8191327234213792120864) (lf 13221601413)) (node (lf 7449600047) (lf 136352864600136) (lf 7449600047) (lf 7449600047)) (node (lf 12618104419557713788950) (lf 9372062987713613070400) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1711434936395595868) (lf 16443293880) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 5435957261) (lf 1117002667811340360) (lf 891820491110121534) (lf 5435957261)) (node (lf 103916399583387) (lf 1116994970222805032) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195727) (lf 1144039658134208598) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162407) (lf 828750301493461000) (lf 3162407) (lf 3162407))) (node (node (lf 981886983751221386) (lf 1026915279751708696) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55531042054213) (lf 8265042159511796252716) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012188368994) (lf 1103472078054785036) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3490139) (lf 8781316788803793485836) (lf 3490139) (lf 3490139))) (node (node (lf 125905692565667) (lf 12885426216) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713357) (lf 1117012562409111604) (lf 13624713357) (lf 13624713357)) (node (lf 1007667) (lf 1130534358689366042) (lf 1007667) (lf 1007667)) (node (lf 1105944) (lf 999880487445594132) (lf 1105944) (lf 1105944)))) (node (node (node (lf 79790579942186610048679940) (lf 109955995041803) (lf 972886382169751588) (lf 79790579942186610048679940)) (node (lf 1581201) (lf 17046683734) (lf 1581201) (lf 1581201)) (node (lf 66526426865737) (lf 8634058121173113978952) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 1130531062570352702) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 1008926172627337306) (lf 8560289157077627813956) (lf 12013707411)) (node (lf 69823350956063) (lf 981901273039798312) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018385) (lf 8634103170363527299168) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457325) (lf 747672310303211528) (lf 3457325) (lf 3457325))) (node (node (lf 14966595743) (lf 900825483422728216) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 8412724198492798189612) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835899593) (lf 1130534357749841932) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539301) (lf 972886380559138828) (lf 3539301) (lf 3539301))) (node (node (lf 57727112241189) (lf 11543429164) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972615) (lf 9371810782835944980538) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 1130522264463933472) (lf 2056371) (lf 2056371)) (node (lf 327691) (lf 108864000409622) (lf 327691) (lf 327691))))) (node (node (node (node (lf 1204357) (lf 15033171979) (lf 1044943975536721946) (lf 1204357)) (node (lf 8633859947400709554314) (lf 105565599039546) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916691) (lf 9150593969139103825978) (lf 14295916691) (lf 14295916691)) (node (lf 17114800375) (lf 1103509463061299236) (lf 17114800375) (lf 17114800375))) (node (node (lf 1206973497100812292) (lf 981886979388424203) (lf 972886382303969318) (lf 1206973497100812292)) (node (lf 12819308695) (lf 139653681234026) (lf 12819308695) (lf 12819308695)) (node (lf 52232909905947) (lf 1144030862041071700) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260685) (lf 891789701160206344) (lf 3260685) (lf 3260685))) (node (node (lf 10256524826167014998022) (lf 11543085080) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9371810785588751483038) (lf 125351171489832) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6913024035) (lf 1130485978969063432) (lf 6913024035) (lf 6913024035)) (node (lf 3506497) (lf 972886380290703368) (lf 3506497) (lf 3506497))) (node (node (lf 123158188531870) (lf 116555078336536) (lf 123158188531870) (lf 123158188531870)) (node (lf 110514274869385) (lf 1053947873035026484) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742765) (lf 1130531059751780372) (lf 7315742765) (lf 7315742765)) (node (lf 3473779) (lf 8560009907512451268628) (lf 3473779) (lf 3473779)))) (node (node (node (lf 4630585349) (lf 102258474024971) (lf 999900283084193824) (lf 4630585349)) (node (lf 103915460059277) (lf 125357211287616) (lf 103915460059277) (lf 103915460059277)) (node (lf 102762974726248130400518164) (lf 9371900858127027437632) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056315) (lf 134702523826218) (lf 2056315) (lf 2056315))) (node (node (lf 1433739) (lf 105562176798784) (lf 122059079745630) (lf 1433739)) (node (lf 16711688377) (lf 119852807651368) (lf 16711688377) (lf 16711688377)) (node (lf 6241869909) (lf 1008926169741606998) (lf 6241869909) (lf 6241869909)) (node (lf 3408153) (lf 7969669054559328321544) (lf 3408153) (lf 3408153))) (node (node (lf 10330573015638421438472) (lf 109955994943512) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 13356277955) (lf 1144008871808237612) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 137997836746760) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473749) (lf 6051198665889813790732) (lf 3473749) (lf 3473749))) (node (node (lf 15235113123) (lf 1053965465221333016) (lf 15235113123) (lf 15235113123)) (node (lf 12175328513094792527882) (lf 1053958868151468084) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 17114718383) (lf 1130491477735243802) (lf 17114718383) (lf 17114718383)) (node (lf 3441021) (lf 855765298430066708) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1105927) (lf 94561490010123) (lf 7969741127546529169444) (lf 1105927)) (node (lf 1958063) (lf 123159530176596) (lf 1958063) (lf 1958063)) (node (lf 48934106603593) (lf 954873079011115080) (lf 48934106603593) (lf 48934106603593)) (node (lf 2089087) (lf 16845832272) (lf 2089087) (lf 2089087))) (node (node (lf 9731940489) (lf 1008922873824018516) (lf 999903577189777470) (lf 9731940489)) (node (lf 9224227824150620029098) (lf 1008911876090232872) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202833862815) (lf 1144050653250650198) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309863) (lf 7969714090555602108424) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 1144008871808172056) (lf 2214846487) (lf 2214846487)) (node (lf 125907571876035) (lf 8265096202707324796972) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498697) (lf 1130496974353940492) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293535) (lf 891797398010150924) (lf 3293535) (lf 3293535))) (node (node (lf 1026915284114751620) (lf 14630469672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13557596300) (lf 1144037459110920244) (lf 13557596300) (lf 13557596300)) (node (lf 111830139851395718072385586) (lf 1130496975696117792) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 9060122648) (lf 891800697216172054) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 79174032212100) (lf 5771788299) (lf 1044925280483409956) (lf 79174032212100)) (node (lf 3557187619) (lf 128657491050586) (lf 3557187619) (lf 3557187619)) (node (lf 53332287234073) (lf 8634085142770878251080) (lf 53332287234073) (lf 53332287234073)) (node (lf 3252619) (lf 16443293776) (lf 3252619) (lf 3252619))) (node (node (lf 14161207443) (lf 1117012563684425818) (lf 127556637229136) (lf 14161207443)) (node (lf 96114251527134608856825886) (lf 1053958868151468072) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12986944728738600517712) (lf 1117015860944093280) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424565) (lf 909828288926007304) (lf 3424565) (lf 3424565))) (node (node (lf 12819095703) (lf 1008911876090232856) (lf 12819095703) (lf 12819095703)) (node (lf 109964519030918) (lf 8634103141776224976940) (lf 109964519030918) (lf 109964519030918)) (node (lf 61030211084331) (lf 1103469879568367636) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342697) (lf 6124994653782087483412) (lf 3342697) (lf 3342697))) (node (node (lf 1333122667058085896) (lf 11543560236) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 53331750412361) (lf 9371846811632964010042) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056518695862450) (lf 1130534359092019232) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1105972) (lf 108861718134806) (lf 1105972) (lf 1105972)))))) (node (node (node (node (node (lf 155653) (lf 12885426187) (lf 828752501724708890) (lf 155653)) (node (lf 90067113590792198824411146) (lf 12885426228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396644407632502259728) (lf 1008908577555529786) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958517) (lf 1103486373316771876) (lf 958517) (lf 958517))) (node (node (lf 1138699) (lf 125351036878859) (lf 7969759143044550311974) (lf 1138699)) (node (lf 12550824099) (lf 128657893703776) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930389) (lf 1117002666804559944) (lf 136904298930389) (lf 136904298930389)) (node (lf 3514795) (lf 134706147934318) (lf 3514795) (lf 3514795))) (node (node (lf 46732801122323) (lf 123154362843232) (lf 1071984267951456360) (lf 46732801122323)) (node (lf 12953575583) (lf 125351037157416) (lf 12953575583) (lf 12953575583)) (node (lf 15101313240) (lf 1144039658134224996) (lf 15101313240) (lf 15101313240)) (node (lf 3391803) (lf 891817188951310344) (lf 3391803) (lf 3391803))) (node (node (lf 53330676293663) (lf 981894675969933336) (lf 53330676293663) (lf 53330676293663)) (node (lf 57729796874309) (lf 9372062976718496792620) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176132714901618730) (lf 1130496974890811412) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3539307) (lf 8191029990041315360788) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597575) (lf 15704342535) (lf 7969732118148251156512) (lf 1597575)) (node (lf 24741897609229) (lf 123157785346106) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369429) (lf 9150639005135377612858) (lf 48933972369429) (lf 48933972369429)) (node (lf 1693419988264583272) (lf 1130496976098770982) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 774698310208405636) (lf 1053944574500093959) (lf 8560289140584953397286) (lf 774698310208405636)) (node (lf 12013854871) (lf 94563771711528) (lf 12013854871) (lf 12013854871)) (node (lf 104576584816600607743361050) (lf 8412724220483030745172) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260687) (lf 828743704423596040) (lf 3260687) (lf 3260687))) (node (node (lf 86871553228934) (lf 14227767320) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953575613) (lf 1144050653250650152) (lf 12953575613) (lf 12953575613)) (node (lf 15772442787) (lf 1130493675550572552) (lf 15772442787) (lf 15772442787)) (node (lf 3342661) (lf 8560199052099731406856) (lf 3342661) (lf 3342661))) (node (node (lf 2617548835) (lf 123151745466392) (lf 2617548835) (lf 2617548835)) (node (lf 119310502109321) (lf 981894675969933364) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030076833871) (lf 1130494776001740822) (lf 61030076833871) (lf 61030076833871)) (node (lf 3408249) (lf 7969732111551181389844) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630814725) (lf 9060401192) (lf 8191237162221244547104) (lf 4630814725)) (node (lf 846771849111306380) (lf 116561655005256) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098997070630109380) (lf 8634058116775067467840) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2089211) (lf 1130514568553513002) (lf 2089211) (lf 2089211))) (node (node (lf 1433759) (lf 954873081225707592) (lf 118759604551760) (lf 1433759)) (node (lf 11585104751532957909018) (lf 864793387331960872) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701915) (lf 123152148201558) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293467) (lf 7231817306008113594376) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897410068490) (lf 139646432772120) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 8412580083304722071596) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 1130531058946473992) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424599) (lf 7231790286609372577804) (lf 3424599) (lf 3424599))) (node (node (lf 29140078370853) (lf 1144039658134208536) (lf 29140078370853) (lf 29140078370853)) (node (lf 15772278987) (lf 125351037157428) (lf 15772278987) (lf 15772278987)) (node (lf 1949928) (lf 1130507970409906202) (lf 1949928) (lf 1949928)) (node (lf 3383707) (lf 909835986312708116) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 1008900883591462956) (lf 101166076264484) (lf 1237127)) (node (lf 16040452263) (lf 139652204838996) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348761) (lf 1008916274136924232) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310388959) (lf 134706147819630) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1319057) (lf 119855827861590) (lf 1044943978355294276) (lf 1319057)) (node (lf 12953559227) (lf 109956934729768) (lf 12953559227) (lf 12953559227)) (node (lf 1144037465621479582) (lf 8634103167064992415834) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162411) (lf 891802895299936264) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 125351036878872) (lf 6375596059) (lf 6375596059)) (node (lf 15369576645) (lf 1008900880974135340) (lf 15369576645) (lf 15369576645)) (node (lf 66527500738633) (lf 138001997987852) (lf 66527500738633) (lf 66527500738633)) (node (lf 3514795) (lf 7010501415318493364236) (lf 3514795) (lf 3514795))) (node (node (lf 56628003282983) (lf 16643981352) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449747535) (lf 139646433280052) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 134703463268384) (lf 2007219) (lf 2007219)) (node (lf 123154362794008) (lf 6125057705276382412822) (lf 123154362794008) (lf 123154362794008))))) (node (node (node (node (lf 286731) (lf 14228185172) (lf 882806692369694746) (lf 286731)) (node (lf 102815948431523) (lf 14630469684) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107603027) (lf 8265123232001670463546) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 138001998184484) (lf 2023543) (lf 2023543))) (node (node (lf 614411) (lf 139647037456436) (lf 909828290939273254) (lf 614411)) (node (lf 1387172460461703188) (lf 128658162139236) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123159866671304) (lf 9372062992111659581512) (lf 123159866671304) (lf 123159866671304)) (node (lf 3227913) (lf 1130534361910591562) (lf 3227913) (lf 3227913))) (node (node (lf 10000416900) (lf 1144037459715145824) (lf 1044957166320730192) (lf 10000416900)) (node (lf 12819325103) (lf 119853613269032) (lf 12819325103) (lf 12819325103)) (node (lf 15101264032) (lf 1144050653250650214) (lf 15101264032) (lf 15101264032)) (node (lf 3277119) (lf 7453367386077380771848) (lf 3277119) (lf 3277119))) (node (node (lf 10625756950164884619280) (lf 1053952271081603096) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57729259970569) (lf 1026922976333217844) (lf 57729259970569) (lf 57729259970569)) (node (lf 129207851638955) (lf 1103489670777962516) (lf 129207851638955) (lf 129207851638955)) (node (lf 3285391) (lf 6125039689778361270292) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 16644104312) (lf 891803996422193184) (lf 1335443)) (node (lf 11068532857727317475340) (lf 136351925076026) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51133264076869) (lf 8043681241621995257920) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905775456441) (lf 138001998200870) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 81605370723245044590002182) (lf 1116994971498381370) (lf 108864805994564) (lf 81605370723245044590002182)) (node (lf 16577257623) (lf 1116987273641295912) (lf 16577257623) (lf 16577257623)) (node (lf 122610245001371) (lf 1026937270118940756) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227925) (lf 7969660047360073564168) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768329) (lf 15301640216) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559225) (lf 954857684640104492) (lf 12953559225) (lf 12953559225)) (node (lf 59930430971973) (lf 134702523547656) (lf 59930430971973) (lf 59930430971973)) (node (lf 3178833) (lf 8191327221019652587528) (lf 3178833) (lf 3178833))) (node (node (lf 11476967587) (lf 139646433148952) (lf 11476967587) (lf 11476967587)) (node (lf 972888033719779464) (lf 1117002666804314164) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13503584176538449985582) (lf 1130507970141470742) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3506553) (lf 891803995616886804) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221568645) (lf 123154362794024) (lf 972865486348484640) (lf 13221568645)) (node (lf 7449468971) (lf 125357748158536) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 1026926275002662976) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007725) (lf 1130534359763107882) (lf 1007725) (lf 1007725))) (node (node (lf 1187857) (lf 1026930675263766600) (lf 1071975470918910040) (lf 1187857)) (node (lf 105016045559963) (lf 981886979388424232) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451415) (lf 125351171489878) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244321) (lf 6051252706886319079432) (lf 3244321) (lf 3244321))) (node (node (lf 837756402512576650) (lf 954857684640038936) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1613893) (lf 7822320301741961707564) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 1103466580496564236) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391835) (lf 7969660049559096819724) (lf 3391835) (lf 3391835))) (node (node (lf 55528894341157) (lf 11543085096) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314800843) (lf 1008926169741606964) (lf 129207314800843) (lf 129207314800843)) (node (lf 974899) (lf 1130522264061280282) (lf 974899) (lf 974899)) (node (lf 3506559) (lf 1044943975134068756) (lf 3506559) (lf 3506559)))) (node (node (node (lf 22541666230281) (lf 102258474123275) (lf 891820489365291044) (lf 22541666230281)) (node (lf 12953428113) (lf 835670) (lf 12953428113) (lf 12953428113)) (node (lf 53332287332425) (lf 1117002666804428872) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148555360443678910) (lf 138001460625470) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1812127763) (lf 136348502523990) (lf 999906875724660804) (lf 1812127763)) (node (lf 1564735) (lf 1117002666804314152) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 9371999951612480929882) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 8560027915313891016712) (lf 3375405) (lf 3375405))) (node (node (lf 10805829787) (lf 102260353220632) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 8412697176895033917484) (lf 15369674949) (lf 15369674949)) (node (lf 13282128667113555558440) (lf 1103503963892465676) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424613) (lf 828753600296828940) (lf 3424613) (lf 3424613))) (node (node (lf 10847144907794593103878) (lf 105564659515436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893198023) (lf 8043645209526441345082) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 137999447359520) (lf 2023603) (lf 2023603)) (node (lf 139647037456408) (lf 8560027923010472411158) (lf 139647037456408) (lf 139647037456408))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630469643) (lf 8560172040397571784730) (lf 77978150488493595035746308)) (node (lf 129205167055019) (lf 15704342580) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107586579) (lf 9150566947541339553850) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 1103500666968145956) (lf 8523800679) (lf 8523800679))) (node (node (lf 1663115) (lf 954865381221548043) (lf 1044936279760633894) (lf 1663115)) (node (lf 12416606375) (lf 16643981414) (lf 12416606375) (lf 12416606375)) (node (lf 1117015867454554312) (lf 116555078352980) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178765) (lf 1103509466953613406) (lf 3178765) (lf 3178765))) (node (node (lf 116558232961156) (lf 1144042956669141003) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200551866527) (lf 123152148201512) (lf 140200551866527) (lf 140200551866527)) (node (lf 6778806339) (lf 1130480481410842632) (lf 6778806339) (lf 6778806339)) (node (lf 3375425) (lf 8560172030501967134728) (lf 3375425) (lf 3375425))) (node (node (lf 123708011454609) (lf 981901273039798296) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333745161) (lf 981890277923356724) (lf 57730333745161) (lf 57730333745161)) (node (lf 1126029114627145898) (lf 1103500665894404116) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3359091) (lf 720657309608706068) (lf 3359091) (lf 3359091)))) (node (node (node (lf 872488965) (lf 17046683659) (lf 108864000491552) (lf 872488965)) (node (lf 11611234445) (lf 12885606464) (lf 11611234445) (lf 11611234445)) (node (lf 102762974726248130400632852) (lf 954868680964603968) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1121531563521933496) (lf 1103509463195516966) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1433745) (lf 105562176667712) (lf 111063963467850) (lf 1433745)) (node (lf 1107986675349635222) (lf 109955995041832) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1126020317460381850) (lf 9150639019429028773972) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277079) (lf 828744803935240200) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233365) (lf 17046683672) (lf 48930482233365) (lf 48930482233365)) (node (lf 869299194305118368) (lf 1026915279751774252) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 107598678076773038304280644) (lf 134703463071752) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375445) (lf 5534689831825006821388) (lf 3375445) (lf 3375445))) (node (node (lf 12013854883) (lf 1144034160575987736) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1008922871206674484) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 1130525562327777302) (lf 16040943823) (lf 16040943823)) (node (lf 3375485) (lf 101165002522644) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11074183301) (lf 139647037456424) (lf 8560289137286418513952) (lf 11074183301)) (node (lf 1433771) (lf 139651399532616) (lf 1433771) (lf 1433771)) (node (lf 12618104422856315822102) (lf 954873077937373256) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 2056381) (lf 16845947064) (lf 2056381) (lf 2056381))) (node (node (lf 2214731785) (lf 1144024265575612488) (lf 108864402489406) (lf 2214731785)) (node (lf 105015911276699) (lf 900825483422728232) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862875) (lf 139646433280086) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211559) (lf 7010483398720960593928) (lf 3211559) (lf 3211559))) (node (node (lf 8043618172539877081226) (lf 94564845453336) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11953868501719538221060) (lf 8633977040986658373676) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214782563847118798886) (lf 1103473177566429196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539291) (lf 6051225687487578062860) (lf 3539291) (lf 3539291))) (node (node (lf 125905692565637) (lf 13422362664) (lf 125905692565637) (lf 125905692565637)) (node (lf 1654980) (lf 1144034160575987764) (lf 1654980) (lf 1654980)) (node (lf 811091) (lf 1103472079396962336) (lf 811091) (lf 811091)) (node (lf 196619) (lf 1044916484390387732) (lf 196619) (lf 196619)))) (node (node (node (lf 79791760533807327459983364) (lf 116553870114827) (lf 999907979934023716) (lf 79791760533807327459983364)) (node (lf 105564794618000) (lf 123159932829786) (lf 105564794618000) (lf 105564794618000)) (node (lf 48933972287513) (lf 9150566955237920948296) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195139) (lf 1130534361105285182) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 1026940568519524363) (lf 1044946177512767562) (lf 14161191059)) (node (lf 69823216705583) (lf 1008922871206674472) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018337) (lf 9150612004428334268512) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522861) (lf 7969741112153366380552) (lf 3522861) (lf 3522861))) (node (node (lf 10671579287) (lf 954868679756480536) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 8634085127377715462188) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016073) (lf 1103464382010146836) (lf 16712016073) (lf 16712016073)) (node (lf 3359079) (lf 1044943974597197836) (lf 3359079) (lf 3359079))) (node (node (lf 57727112241161) (lf 119858310889516) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714439) (lf 7822320309438543102010) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 1130525562998865952) (lf 1859795) (lf 1859795)) (node (lf 11543085063) (lf 101165136740374) (lf 11543085063) (lf 11543085063))))) (node (node (node (node (lf 1335429) (lf 15301927012) (lf 1044919782925271066) (lf 1335429)) (node (lf 8633913991695816810634) (lf 109963645616186) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14698569923) (lf 9371954898024021098554) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 1044925281758674980) (lf 2040055) (lf 2040055))) (node (node (lf 9887652990688889487364) (lf 981886982677020730) (lf 1044943976342028326) (lf 9887652990688889487364)) (node (lf 16577454265) (lf 139654620758136) (lf 16577454265) (lf 16577454265)) (node (lf 52232909840411) (lf 8265123246295321624660) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 7969624018563054534664) (lf 3326221) (lf 3326221))) (node (node (lf 84023517438318590189256710) (lf 426008) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1581121) (lf 1117018059967332392) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 1103466580228128776) (lf 15772459235) (lf 15772459235)) (node (lf 3522881) (lf 999907978054975496) (lf 3522881) (lf 3522881))) (node (node (lf 1008911880453079184) (lf 1053958868151468056) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107668906183) (lf 1116998268757737524) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693613) (lf 1130534358286712852) (lf 7315693613) (lf 7315693613)) (node (lf 3506547) (lf 828752501322055700) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1409392645) (lf 105562176487464) (lf 855771895499833376) (lf 1409392645)) (node (lf 12684992677) (lf 12885737536) (lf 12684992677) (lf 12684992677)) (node (lf 119311307530437) (lf 981890277923536960) (lf 119311307530437) (lf 119311307530437)) (node (lf 1040507) (lf 138001058709546) (lf 1040507) (lf 1040507))) (node (node (lf 1695883) (lf 1053947874981527616) (lf 127556637884520) (lf 1695883)) (node (lf 16644571321) (lf 123151745187880) (lf 16644571321) (lf 16644571321)) (node (lf 6510321749) (lf 1026940568519524438) (lf 6510321749) (lf 6510321749)) (node (lf 3490073) (lf 8191029983444245594120) (lf 3490073) (lf 3490073))) (node (node (lf 1269787) (lf 116553870016536) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 8043618180232095678508) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304034852) (lf 1103500665089097736) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3490133) (lf 6124985642184786214924) (lf 3490133) (lf 3490133))) (node (node (lf 8338730055520019054755) (lf 1117015860944044056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175328519692063694858) (lf 1117009263874179124) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 140203773485263) (lf 1130493676758532122) (lf 140203773485263) (lf 140203773485263)) (node (lf 3473789) (lf 8560145015501272629268) (lf 3473789) (lf 3473789)))) (node (node (node (lf 73735) (lf 837764092583575563) (lf 8191102056431446442020) (lf 73735)) (node (lf 11745452199) (lf 125358553464916) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882133) (lf 8634031099575349706824) (lf 66526426882133) (lf 66526426882133)) (node (lf 69826438225983) (lf 134704671424600) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805715085) (lf 1026937269984591883) (lf 8191327250706466537534) (lf 10805715085)) (node (lf 9224227824150620029082) (lf 1026926274868150312) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612367) (lf 8412724223781565628506) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326247) (lf 8191075019440519381000) (lf 3326247) (lf 3326247))) (node (node (lf 4228128799) (lf 102258474123288) (lf 4228128799) (lf 4228128799)) (node (lf 14295802051) (lf 8412670155297269645356) (lf 14295802051) (lf 14295802051)) (node (lf 57731273498665) (lf 134702523580428) (lf 57731273498665) (lf 57731273498665)) (node (lf 3318163) (lf 7453178237092054122508) (lf 3318163) (lf 3318163))) (node (node (lf 125355399856260) (lf 15033172008) (lf 125355399856260) (lf 125355399856260)) (node (lf 1605772) (lf 125351171489844) (lf 1605772) (lf 1605772)) (node (lf 2023669) (lf 134702523744288) (lf 2023669) (lf 2023669)) (node (lf 102263641554968) (lf 720658409120333846) (lf 102263641554968) (lf 102263641554968)))) (node (node (node (lf 900799099506311300) (lf 119852807651339) (lf 8191327236412815376420) (lf 900799099506311300)) (node (lf 3557187603) (lf 136354072559706) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769369) (lf 9150593976835685220424) (lf 66526963769369) (lf 66526963769369)) (node (lf 3318163) (lf 16845946960) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 1144034161180262490) (lf 130855172161616) (lf 12013756563)) (node (lf 11732696719620923834398) (lf 1117009263874179112) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 12986944728738600517664) (lf 9150639026026098540640) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3473717) (lf 101164197216264) (lf 3473717) (lf 3473717))) (node (node (lf 14966579351) (lf 1026926274868150296) (lf 14966579351) (lf 14966579351)) (node (lf 113263121064070) (lf 9150611975841031946284) (lf 113263121064070) (lf 113263121064070)) (node (lf 61030076604459) (lf 1130491477332590612) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359083) (lf 828744804740546580) (lf 3359083) (lf 3359083))) (node (node (lf 1333122667058069512) (lf 128654404042796) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 53331750363153) (lf 954865381355978810) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 1130494776941264932) (lf 2007157) (lf 2007157)) (node (lf 425995) (lf 972886381230227478) (lf 425995) (lf 425995)))))) (node (node (node (node (node (lf 286725) (lf 13422878792) (lf 7453223280784909303834) (lf 286725)) (node (lf 90068884478223274941366282) (lf 13422362676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513262256791027728) (lf 1026922976333447226) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2040053) (lf 1130507971080994852) (lf 2040053) (lf 2040053))) (node (node (lf 106507) (lf 128651921014836) (lf 855785095410728998) (lf 106507)) (node (lf 12550824083) (lf 136354475212896) (lf 12550824083) (lf 12550824083)) (node (lf 136903762026697) (lf 1144024264971436104) (lf 136903762026697) (lf 136903762026697)) (node (lf 3383707) (lf 138004682817646) (lf 3383707) (lf 3383707))) (node (node (lf 46732801155093) (lf 1053965467167572064) (lf 999910174259544138) (lf 46732801155093)) (node (lf 17114341567) (lf 6845808680) (lf 17114341567) (lf 17114341567)) (node (lf 123709958062240) (lf 9150639028225121796196) (lf 123709958062240) (lf 123709958062240)) (node (lf 3440955) (lf 7969849198544423469064) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293657) (lf 1008916274136809496) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120437257) (lf 900822184887795764) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962059) (lf 134702523645972) (lf 131407411962059) (lf 131407411962059)) (node (lf 3195245) (lf 8559964871516177481748) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1204363) (lf 15704580202) (lf 8191093047033168429088) (lf 1204363)) (node (lf 59926403915789) (lf 125356808634426) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995625029) (lf 9371999934020294885434) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988264583256) (lf 134702523793446) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 385035) (lf 1053944576446644282) (lf 909835987789103146) (lf 385035)) (node (lf 12819161239) (lf 981879282806915112) (lf 12819161239) (lf 12819161239)) (node (lf 104576584825607806998102042) (lf 1008922871609426004) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293455) (lf 7231790284410349322248) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768341) (lf 704536) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575609) (lf 837764092583641132) (lf 12953575609) (lf 12953575609)) (node (lf 1053967672365564066) (lf 1130494775062216712) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3162443) (lf 972852292208951304) (lf 3162443) (lf 3162443))) (node (node (lf 2885984291) (lf 125351037157400) (lf 2885984291) (lf 2885984291)) (node (lf 128106595131529) (lf 1008916274136809524) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438324303) (lf 1130496975025029142) (lf 69826438324303) (lf 69826438324303)) (node (lf 3424633) (lf 8560027921910960783380) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9463472261) (lf 5771689995) (lf 108862389223456) (lf 9463472261)) (node (lf 1433647) (lf 13422477384) (lf 1433647) (lf 1433647)) (node (lf 1098997070630109332) (lf 9150566950839874437184) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056427) (lf 138000118448170) (lf 2056427) (lf 2056427))) (node (node (lf 1695903) (lf 109960223178824) (lf 122058139484240) (lf 1695903)) (node (lf 11585104751532957843482) (lf 900822184887795752) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701911) (lf 1053965465221333078) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326235) (lf 891797397741715464) (lf 3326235) (lf 3326235))) (node (node (lf 120407194820755) (lf 94561490010136) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235342531) (lf 8633941012189639344172) (lf 15235342531) (lf 15235342531)) (node (lf 1099005867797004484) (lf 1130534357481406472) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3490135) (lf 891794099475218444) (lf 3490135) (lf 3490135))) (node (node (lf 55528357437477) (lf 128649974824984) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698504387) (lf 6845808692) (lf 14698504387) (lf 14698504387)) (node (lf 1007735) (lf 138001998102554) (lf 1007735) (lf 1007735)) (node (lf 3408255) (lf 108861583917076) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1368199) (lf 1008900880973791243) (lf 972878685588357156) (lf 1368199)) (node (lf 16040583343) (lf 14630469718) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882121) (lf 1026930672914841672) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204310257855) (lf 138004682702958) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1204243) (lf 123154362794070) (lf 909834882237677636) (lf 1204243)) (node (lf 12685107373) (lf 1008916274136809512) (lf 12685107373) (lf 12685107373)) (node (lf 9371954918371161129118) (lf 9150612001129799385178) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195179) (lf 738665111048454152) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 128649974415384) (lf 4228112407) (lf 4228112407)) (node (lf 13490495621) (lf 1026915279752052780) (lf 13490495621) (lf 13490495621)) (node (lf 66527500738601) (lf 1130514566540247052) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539297) (lf 7453223273088327909388) (lf 3539297) (lf 3539297))) (node (node (lf 10846892702916925472774) (lf 17046683688) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6375989323) (lf 1117021358502264884) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 138001998151712) (lf 2056439) (lf 2056439)) (node (lf 125353386082328) (lf 828752501456273430) (lf 125353386082328) (lf 125353386082328))))) (node (node (node (node (lf 286739) (lf 14227767307) (lf 108864000442394) (lf 286739)) (node (lf 129204227498147) (lf 15033172020) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107619411) (lf 8412697184591615311930) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 1130514568150859812) (lf 8523817079) (lf 8523817079))) (node (node (lf 1155211) (lf 139646432870411) (lf 101166210482214) (lf 1155211)) (node (lf 11363716796102272647188) (lf 136354743648356) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136354476007636) (lf 981901273039814740) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260681) (lf 138003608223824) (lf 3260681) (lf 3260681))) (node (node (lf 116558232961156) (lf 1144037459110920203) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819325087) (lf 1117012562409111592) (lf 12819325087) (lf 12819325087)) (node (lf 1859683) (lf 9372063010803357253738) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 882780299124572168) (lf 3309887) (lf 3309887))) (node (node (lf 10625756967207516225552) (lf 1117002666804314136) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57730333810761) (lf 1053944574500094004) (lf 57730333810761) (lf 57730333810761)) (node (lf 1126030764498763978) (lf 138001998053396) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3309935) (lf 6272613642368306118676) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597587) (lf 16643981323) (lf 747685504442744864) (lf 1597587)) (node (lf 1351139264859242508) (lf 139650460008506) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 48933972254741) (lf 900825485436059712) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775325369) (lf 1130514568285077542) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187979) (lf 1144016568389681163) (lf 909834889216999492) (lf 1187979)) (node (lf 855785096216887446) (lf 1144008871808172072) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1126021967331868874) (lf 8634103163766457532500) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162391) (lf 8191020976244990836744) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233367) (lf 835608) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115557171361) (lf 94563771777068) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930430971941) (lf 138001058430984) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211601) (lf 8560262102494514708488) (lf 3211601) (lf 3211601))) (node (node (lf 12013838499) (lf 1008926169741606936) (lf 12013838499) (lf 12013838499)) (node (lf 1044945627757707400) (lf 1144024264971190324) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13503584176538181550126) (lf 138001998069782) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3539321) (lf 7453250299084138692628) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000375941) (lf 123151745089547) (lf 999887084515360800) (lf 10000375941)) (node (lf 4228243495) (lf 13422608456) (lf 4228243495) (lf 4228243495)) (node (lf 12618104422856315822162) (lf 8634103152771341254720) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1007709) (lf 134702926594110) (lf 1007709) (lf 1007709))) (node (node (lf 1140957193) (lf 109960223309896) (lf 1044957171689521246) (lf 1140957193)) (node (lf 103916399648939) (lf 1026922976333217832) (lf 103916399648939) (lf 103916399648939)) (node (lf 105785658228184424664121374) (lf 1053967664244621398) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277089) (lf 6125039683181291503624) (lf 3277089) (lf 3277089))) (node (node (lf 981871590588432522) (lf 94563771711512) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 46734143692867) (lf 900814489246040108) (lf 46734143692867) (lf 46734143692867)) (node (lf 1099005867796758692) (lf 1130488178260787212) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3440987) (lf 8191020978444014092300) (lf 3440987) (lf 3440987))) (node (node (lf 55528894275589) (lf 426024) (lf 55528894275589) (lf 55528894275589)) (node (lf 129207314768067) (lf 1026940568519524404) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007715) (lf 1130525562596212762) (lf 1007715) (lf 1007715)) (node (lf 3539327) (lf 1071965572898340884) (lf 3539327) (lf 3539327)))) (node (node (node (lf 40133852274697) (lf 105562176487476) (lf 8560172045895129923620) (lf 40133852274697)) (node (lf 1581229) (lf 15704342614) (lf 1581229) (lf 1581229)) (node (lf 66526963769429) (lf 1144024264971305032) (lf 66526963769429) (lf 66526963769429)) (node (lf 1148555360443547838) (lf 1130525565012131902) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10134659219) (lf 136348770959446) (lf 1044942872669454404) (lf 10134659219)) (node (lf 69823350956091) (lf 1144024264971190312) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690051161) (lf 9372063002007264231514) (lf 53332690051161) (lf 53332690051161)) (node (lf 3391789) (lf 828753600028393480) (lf 3391789) (lf 3391789))) (node (node (lf 10805829783) (lf 981886979388424216) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 8634058105779951190060) (lf 14295801989) (lf 14295801989)) (node (lf 16712016101) (lf 1130525561656688652) (lf 16712016101) (lf 16712016101)) (node (lf 3457381) (lf 828755799320117260) (lf 3457381) (lf 3457381))) (node (node (lf 95668720124038) (lf 109962706092076) (lf 95668720124038) (lf 95668720124038)) (node (lf 14966972619) (lf 8412580091001303466042) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 1103500666699710496) (lf 2056419) (lf 2056419)) (node (lf 327687) (lf 828753600967917590) (lf 327687) (lf 327687))))) (node (node (node (node (lf 1106053) (lf 14630871130) (lf 108861986570266) (lf 1106053)) (node (lf 129205167022243) (lf 16643981364) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698586323) (lf 9371927876426256826426) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 1103503965503078436) (lf 8523800663) (lf 8523800663))) (node (node (lf 1155085) (lf 102260353220615) (lf 1071957877524906022) (lf 1155085)) (node (lf 12416606359) (lf 17046683750) (lf 12416606359) (lf 12416606359)) (node (lf 1794139) (lf 1053958868151484500) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 1130534363252768862) (lf 3195149) (lf 3195149))) (node (node (lf 14228299908) (lf 1144050653854679160) (lf 14228299908) (lf 14228299908)) (node (lf 17114325167) (lf 1053965465221333032) (lf 17114325167) (lf 17114325167)) (node (lf 7181492323) (lf 1103463281693196296) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 909835985507401736) (lf 3408193) (lf 3408193))) (node (node (lf 105563922088080) (lf 1008922871206674456) (lf 105563922088080) (lf 105563922088080)) (node (lf 119310502125765) (lf 1026926274868150324) (lf 119310502125765) (lf 119310502125765)) (node (lf 9224444022773874507946) (lf 972858891627593748) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3391859) (lf 7969714097152671875092) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409359877) (lf 94560953106443) (lf 101165807829024) (lf 1409359877)) (node (lf 103915460059301) (lf 119859653066816) (lf 103915460059301) (lf 103915460059301)) (node (lf 102762974708232082422267924) (lf 8634031095177303195712) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1121531563521802424) (lf 1130531060959739942) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695889) (lf 1008911878707740736) (lf 13289062480) (lf 1695889)) (node (lf 1107989974287171734) (lf 116553870114856) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9224371956382669815962) (lf 9371999948313946046548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293463) (lf 891795198718427144) (lf 3293463) (lf 3293463))) (node (node (lf 48929945329673) (lf 94560953106456) (lf 48929945329673) (lf 48929945329673)) (node (lf 1597507) (lf 94564845518892) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 138001997955080) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391829) (lf 5682263784414951669772) (lf 3391829) (lf 3391829))) (node (node (lf 15235080355) (lf 1026943867054456856) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 1026937269984591924) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040943791) (lf 1103509462121775126) (lf 16040943791) (lf 16040943791)) (node (lf 3391869) (lf 972878684514615316) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221666949) (lf 139646432772107) (lf 828753601907441700) (lf 13221666949)) (node (lf 1433767) (lf 14227783764) (lf 1433767) (lf 1433767)) (node (lf 1777753) (lf 8265096218100487585864) (lf 1777753) (lf 1777753)) (node (lf 2007229) (lf 138002266783818) (lf 2007229) (lf 2007229))) (node (node (lf 5435957257) (lf 1144024264971190283) (lf 972886383914582078) (lf 5435957257)) (node (lf 105015911211163) (lf 954868679756480552) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195679) (lf 1117021358502264918) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 891800696276647944) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 1053936877918584856) (lf 1302559) (lf 1302559)) (node (lf 11953940559313576148996) (lf 954857684774584364) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 1130494775330652172) (lf 1908841) (lf 1908841)) (node (lf 3342685) (lf 6272586616372495335436) (lf 3342685) (lf 3342685))) (node (node (lf 94569074278532) (lf 14227767336) (lf 94569074278532) (lf 94569074278532)) (node (lf 13557596300) (lf 1026943867054456884) (lf 13557596300) (lf 13557596300)) (node (lf 811059) (lf 1130493677161185312) (lf 811059) (lf 811059)) (node (lf 1138712) (lf 8191327227616722354196) (lf 1138712) (lf 1138712)))) (node (node (node (lf 79791760605864921497911300) (lf 5771788295) (lf 1044943976207810596) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 125358956118106) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 9371927884122838220872) (lf 66526426865689) (lf 66526426865689)) (node (lf 3219847) (lf 1103509465208782916) (lf 3219847) (lf 3219847))) (node (node (lf 10403111059) (lf 1053962166686400523) (lf 118760544075856) (lf 10403111059)) (node (lf 69823216705567) (lf 1026937269984591912) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332689952801) (lf 9371972933313251541088) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375413) (lf 8191102041038283653128) (lf 3375413) (lf 3375413))) (node (node (lf 12819095707) (lf 105558888153112) (lf 12819095707) (lf 12819095707)) (node (lf 927851487757353094) (lf 9150593961442522431532) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136355080077512) (lf 1130485979774369812) (lf 136355080077512) (lf 136355080077512)) (node (lf 3408231) (lf 972854491232206860) (lf 3408231) (lf 3408231))) (node (node (lf 57727112224777) (lf 123156845821996) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040845519) (lf 8043681238323460374586) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 1103509462792863776) (lf 1859763) (lf 1859763)) (node (lf 11543830572) (lf 972878684648833046) (lf 11543830572) (lf 11543830572))))) (node (node (node (node (lf 1597573) (lf 15301640203) (lf 6125057710773940551712) (lf 1597573)) (node (lf 8633913990596238000266) (lf 116560715481146) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698569875) (lf 1026922976467779642) (lf 14698569875) (lf 14698569875)) (node (lf 2089207) (lf 1130531060825522212) (lf 2089207) (lf 2089207))) (node (node (lf 9731940485) (lf 1008908577555300359) (lf 1044926379995037734) (lf 9731940485)) (node (lf 12416508055) (lf 837764092583575592) (lf 12416508055) (lf 12416508055)) (node (lf 104576584825608357357961290) (lf 8412697198885266473044) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162383) (lf 5534689829625983565832) (lf 3162383) (lf 3162383))) (node (node (lf 10256777031044749778950) (lf 12482723864) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 21475369022) (lf 1144039658134208552) (lf 21475369022) (lf 21475369022)) (node (lf 15369789635) (lf 1130488177992351752) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 1044943974328762376) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453079184) (lf 1117009263874179096) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 119310502125705) (lf 1144019866924613684) (lf 119310502125705) (lf 119310502125705)) (node (lf 1639370194860933164) (lf 1130488178931875862) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3539315) (lf 7010501419716539875348) (lf 3539315) (lf 3539315)))) (node (node (node (lf 2483134469) (lf 109960223064104) (lf 8191210140623480274976) (lf 2483134469)) (node (lf 11611185293) (lf 128655746220096) (lf 11611185293) (lf 11611185293)) (node (lf 119311307530389) (lf 1026926274868330560) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007723) (lf 1130507971483648042) (lf 1007723) (lf 1007723))) (node (node (lf 1302663) (lf 1116998269764829248) (lf 130855172767854) (lf 1302663)) (node (lf 1531963) (lf 6845530152) (lf 1531963) (lf 1531963)) (node (lf 1567305453124927572) (lf 1053962166686400598) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 3162395) (lf 8559964864919107715080) (lf 3162395) (lf 3162395))) (node (node (lf 10404224882845061103626) (lf 5771690008) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 14161584323) (lf 8412553061706957799468) (lf 14161584323) (lf 14161584323)) (node (lf 128108474425541) (lf 1130522262853320712) (lf 128108474425541) (lf 128108474425541)) (node (lf 3539285) (lf 6272559594774731063308) (lf 3539285) (lf 3539285))) (node (node (lf 1351717) (lf 1144037459110920216) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 1144030862041055284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773485231) (lf 1130494776270176282) (lf 140203773485231) (lf 140203773485231)) (node (lf 3506557) (lf 891820488291549204) (lf 3506557) (lf 3506557)))) (node (node (node (lf 188423) (lf 981879282806915083) (lf 7453250307880231714852) (lf 188423)) (node (lf 12819226795) (lf 14227914836) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603545) (lf 9150539933640156676168) (lf 48934106603545) (lf 48934106603545)) (node (lf 14093884496544902529118) (lf 134705074077790) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1187981) (lf 1053958868151468043) (lf 108864805142596) (lf 1187981)) (node (lf 9224227824150619963546) (lf 1053947873035026472) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202699612319) (lf 8634085152666482901082) (lf 140202699612319) (lf 140202699612319)) (node (lf 3408169) (lf 8560009900915381501960) (lf 3408169) (lf 3408169))) (node (node (lf 6375612447) (lf 109955995041816) (lf 6375612447) (lf 6375612447)) (node (lf 15369543875) (lf 8634031084182186917932) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755017) (lf 1130507969470382092) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408225) (lf 891800696545083404) (lf 3408225) (lf 3408225))) (node (node (lf 1026915284114751620) (lf 15301640232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 1053967664244621364) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 138001058627616) (lf 2056437) (lf 2056437)) (node (lf 109960223064088) (lf 7969714098252183502870) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 900799099506311300) (lf 119856096297012) (lf 8560262117887677497380) (lf 900799099506311300)) (node (lf 1532083) (lf 139652607492186) (lf 1532083) (lf 1532083)) (node (lf 66526426767385) (lf 1026930673049174088) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326211) (lf 134704671539288) (lf 3326211) (lf 3326211))) (node (node (lf 14161240211) (lf 1144034161448697946) (lf 999917877820375128) (lf 14161240211)) (node (lf 11732696719070832476190) (lf 1144030862041055272) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 12986944728738332016672) (lf 9371999954911015813216) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3506485) (lf 972878683709308936) (lf 3506485) (lf 3506485))) (node (node (lf 14966841503) (lf 1053947873035026456) (lf 14966841503) (lf 14966841503)) (node (lf 113263053914246) (lf 9371972904725949218860) (lf 113263053914246) (lf 113263053914246)) (node (lf 109412288176133265261609034) (lf 1103472078591655956) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391851) (lf 891795199523733524) (lf 3391851) (lf 3391851))) (node (node (lf 1400875) (lf 136350985551916) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 954865382429720634) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 991349) (lf 1130496975964553252) (lf 991349) (lf 991349)) (node (lf 12483354682) (lf 999907978994499606) (lf 12483354682) (lf 12483354682)))))) (node (node (node (node (node (lf 548869) (lf 13422362635) (lf 828753601236353050) (lf 548869)) (node (lf 90068884532267569981440010) (lf 14227767348) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 1053944574500323386) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 1103489671851704356) (lf 2007269) (lf 2007269))) (node (node (lf 221195) (lf 136348502523956) (lf 882806693175001126) (lf 221195)) (node (lf 29140480991253) (lf 139653010145376) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930377) (lf 9150639012831959007304) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 138002265931850) (lf 3178761) (lf 3178761))) (node (node (lf 46732801122309) (lf 1053965465221333003) (lf 1044946171204337738) (lf 46732801122309)) (node (lf 140200686117039) (lf 136347495612456) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101313184) (lf 9371999957110039068772) (lf 15101313184) (lf 15101313184)) (node (lf 3522875) (lf 8560145008904202862600) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293649) (lf 1026930672914726936) (lf 53330676293649) (lf 53330676293649)) (node (lf 57730333745221) (lf 102260353220660) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411962027) (lf 138001058529300) (lf 131407411962027) (lf 131407411962027)) (node (lf 3244397) (lf 7453178241490100633620) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1335435) (lf 15704342539) (lf 8560027928508030550048) (lf 1335435)) (node (lf 1351104630041640972) (lf 12483084346) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 51132995624981) (lf 9372062984415078187066) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693419988130267224) (lf 138001058676774) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 647199) (lf 1053944574500093963) (lf 108863060312106) (lf 647199)) (node (lf 16577454247) (lf 1008900880973791272) (lf 16577454247) (lf 16577454247)) (node (lf 122610245066955) (lf 9150593983432754987092) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 891794099206782984) (lf 3326223) (lf 3326223))) (node (node (lf 13745439023113) (lf 14630469656) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691389089) (lf 864785690750517292) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 1103475376321282056) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 999873890375827464) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 128649974693912) (lf 2886000675) (lf 2886000675)) (node (lf 128107668906121) (lf 1026930672914726964) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438291535) (lf 134702523662358) (lf 69826438291535) (lf 69826438291535)) (node (lf 3449251) (lf 8781388850795878055956) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 119852807553035) (lf 972886381901316128) (lf 10000343173)) (node (lf 3154468903) (lf 119860189937736) (lf 3154468903) (lf 3154468903)) (node (lf 1098995421161226388) (lf 8412724209487914467392) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056411) (lf 1130525563669954602) (lf 2056411) (lf 2056411))) (node (node (lf 1695919) (lf 981894678989979720) (lf 999917876880851032) (lf 1695919)) (node (lf 11585104749883086422042) (lf 954865381221548072) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701903) (lf 1117015860944044118) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178785) (lf 693629114774667272) (lf 3178785) (lf 3178785))) (node (node (lf 120409073901723) (lf 837764092583575576) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161633475) (lf 9150449846254446313516) (lf 14161633475) (lf 14161633475)) (node (lf 1099005867797004452) (lf 1103463281961631756) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342681) (lf 7453151215494289850380) (lf 3342681) (lf 3342681))) (node (node (lf 29139809902597) (lf 1117021358502264856) (lf 29139809902597) (lf 29139809902597)) (node (lf 15772246211) (lf 136347495612468) (lf 15772246211) (lf 15772246211)) (node (lf 974947) (lf 1130514567479771162) (lf 974947) (lf 974947)) (node (lf 3441023) (lf 972886381096009748) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1630343) (lf 1026915282100977708) (lf 999900283352629284) (lf 1630343)) (node (lf 1433773) (lf 15033172054) (lf 1433773) (lf 1433773)) (node (lf 48934106505241) (lf 109958008586312) (lf 48934106505241) (lf 48934106505241)) (node (lf 140203773386943) (lf 138001998397502) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1543675923) (lf 125353386082390) (lf 8560199085085080240196) (lf 1543675923)) (node (lf 12953559213) (lf 1026930672914726952) (lf 12953559213) (lf 12953559213)) (node (lf 1144037465621381278) (lf 9371972930014716657754) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244331) (lf 7969732104954111623176) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 136347495333912) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 1144008871808516140) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139051561) (lf 134699570298892) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375461) (lf 8560027917512914272268) (lf 3375461) (lf 3375461))) (node (node (lf 88859811084653856798556166) (lf 11543150636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 1144042956669141044) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 1130514567882424352) (lf 2023651) (lf 2023651)) (node (lf 128649974185995) (lf 7969732112650693017622) (lf 128649974185995) (lf 128649974185995))))) (node (node (node (node (lf 548883) (lf 1106006) (lf 101165405175834) (lf 548883)) (node (lf 129205167038635) (lf 15301640244) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839151171) (lf 981886980193992762) (lf 5839151171) (lf 5839151171)) (node (lf 8121147495) (lf 134701180911652) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269899) (lf 864793392096739386) (lf 972878685722574886) (lf 1269899)) (node (lf 1387172460461588500) (lf 139653278580836) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 136354006204616) (lf 1008922871206690900) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293449) (lf 134705744511056) (lf 3293449) (lf 3293449))) (node (node (lf 14228299922) (lf 1053967664244621323) (lf 14228299922) (lf 14228299922)) (node (lf 17114325179) (lf 1144034160575987752) (lf 17114325179) (lf 17114325179)) (node (lf 6913040483) (lf 137999045009434) (lf 6913040483) (lf 6913040483)) (node (lf 3326271) (lf 7969876220142187741192) (lf 3326271) (lf 3326271))) (node (node (lf 87046201075363972919787536) (lf 1144024264971190296) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933703852041) (lf 1116994970222805044) (lf 48933703852041) (lf 48933703852041)) (node (lf 1126030764498763946) (lf 1130514567077117972) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3342703) (lf 828750302298767380) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597603) (lf 17046683655) (lf 7969741125347505913888) (lf 1597603)) (node (lf 11611234469) (lf 109964048269376) (lf 11611234469) (lf 11611234469)) (node (lf 51132995510293) (lf 8633977051981774651456) (lf 51132995510293) (lf 51132995510293)) (node (lf 136904835801273) (lf 137999850012710) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1187975) (lf 900825487650652224) (lf 107764488208452) (lf 1187975)) (node (lf 1107989974287270054) (lf 102258474123304) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1126021967331868826) (lf 9150611997831264501844) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211543) (lf 8559955857719852957704) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346057) (lf 15704342552) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559201) (lf 981879282806980652) (lf 12953559201) (lf 12953559201)) (node (lf 57731139018789) (lf 1103486371437723656) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 8781623031379431981064) (lf 3244369) (lf 3244369))) (node (node (lf 15235063971) (lf 1026940568519524376) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874296258696) (lf 116554004594740) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 110621361574202983892762670) (lf 1130514567211335702) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3187075) (lf 882806691967041556) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 125353386082344) (lf 1044923081460154400) (lf 11074117765)) (node (lf 7449468967) (lf 128656283091016) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 9371972915721065496640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 893021) (lf 138001461477438) (lf 893021) (lf 893021))) (node (node (lf 2214731789) (lf 1053952273028038728) (lf 1071984267011932264) (lf 2214731789)) (node (lf 103916399648923) (lf 1053944574500093992) (lf 103916399648923) (lf 103916399648923)) (node (lf 105785658228184424395685918) (lf 1117018059967332438) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227941) (lf 6272613635771236352008) (lf 3227941) (lf 3227941))) (node (node (lf 981886983952621706) (lf 1008900880973791256) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 55530236715075) (lf 8043681230626878980140) (lf 55530236715075) (lf 55530236715075)) (node (lf 61029942616103) (lf 1103469879031496716) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473755) (lf 8559955859918876213260) (lf 3473755) (lf 3473755))) (node (node (lf 88255274378863047984037892) (lf 12482723880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058124478159274122) (lf 119853613269044) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1007699) (lf 1130531060154433562) (lf 1007699) (lf 1007699)) (node (lf 9059893259) (lf 972858889278717972) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 40134926082057) (lf 109960223064116) (lf 108862657658916) (lf 40134926082057)) (node (lf 1417361) (lf 16643981398) (lf 1417361) (lf 1417361)) (node (lf 53332287332377) (lf 981894676775387208) (lf 53332287332377) (lf 53332287332377)) (node (lf 1148555359906676926) (lf 1103509464806129726) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10403094675) (lf 139647037456470) (lf 8560262135479863541828) (lf 10403094675)) (node (lf 69823350956079) (lf 116554004594728) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690051105) (lf 1026943867188707424) (lf 53332690051105) (lf 53332690051105)) (node (lf 3440941) (lf 891803994811580424) (lf 3440941) (lf 3440941))) (node (node (lf 12819112095) (lf 1053944574500093976) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 9371927868729675431980) (lf 15369543813) (lf 15369543813)) (node (lf 15638241481) (lf 1103509461450686476) (lf 15638241481) (lf 15638241481)) (node (lf 3506533) (lf 108861047046156) (lf 3506533) (lf 3506533))) (node (node (lf 22542605918217) (lf 116559775957036) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 8633941019886220738618) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 972865488697360416) (lf 2056403) (lf 2056403)) (node (lf 1105960) (lf 7969741119849947774998) (lf 1105960) (lf 1105960))))) (node (node (node (node (lf 1138821) (lf 15033491552) (lf 972886381498662938) (lf 1138821)) (node (lf 6862972516324592599178) (lf 17046683700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916739) (lf 8634085135074296856634) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 1130525563267301412) (lf 7986798679) (lf 7986798679))) (node (node (lf 9887652990688889487364) (lf 102263641784378) (lf 108862791876646) (lf 9887652990688889487364)) (node (lf 12819308711) (lf 136355146301546) (lf 12819308711) (lf 12819308711)) (node (lf 52233044189211) (lf 1117009263874195540) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244301) (lf 5460866824533992112136) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 327704) (lf 1237015) (lf 1237015)) (node (lf 17114325151) (lf 1117015860944044072) (lf 17114325151) (lf 17114325151)) (node (lf 6913024067) (lf 1130484879457419272) (lf 6913024067) (lf 6913024067)) (node (lf 3440961) (lf 108860778610696) (lf 3440961) (lf 3440961))) (node (node (lf 123156108132496) (lf 1026937269984591896) (lf 123156108132496) (lf 123156108132496)) (node (lf 128106595147973) (lf 105559961894964) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742821) (lf 1103509461987557396) (lf 7315742821) (lf 7315742821)) (node (lf 3424627) (lf 8191075026037589147668) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483101701) (lf 9060122664) (lf 972878685319921696) (lf 2483101701)) (node (lf 95119232770189) (lf 123158187999296) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726246480931749908) (lf 9150539929242110165056) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1121530463204868280) (lf 1130534359494672422) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1302667) (lf 1026926277217255488) (lf 118760544862296) (lf 1302667)) (node (lf 1107989973884518550) (lf 5771788328) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510321755) (lf 9372062998708729348180) (lf 6510321755) (lf 6510321755)) (node (lf 3326231) (lf 675614716265152520) (lf 3326231) (lf 3326231))) (node (node (lf 48930482233353) (lf 3489988632) (lf 48930482233353) (lf 48930482233353)) (node (lf 5033730115) (lf 1116987273641361452) (lf 5033730115) (lf 5033730115)) (node (lf 107598678058756990325784612) (lf 1130514566271811592) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3424597) (lf 5903624713299868942348) (lf 3424597) (lf 3424597))) (node (node (lf 12013887651) (lf 123152148201496) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500754599946) (lf 116555078336564) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718415) (lf 1130534358420930582) (lf 17114718415) (lf 17114718415)) (node (lf 3416479) (lf 1044936278552674324) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 94567060111404) (lf 747687703466000420) (lf 13221798021)) (node (lf 1564847) (lf 119860995244116) (lf 1564847) (lf 1564847)) (node (lf 53332287348821) (lf 8412670170690432434248) (lf 53332287348821) (lf 53332287348821)) (node (lf 16779215036) (lf 16443179088) (lf 16779215036) (lf 16779215036))) (node (node (lf 5436088337) (lf 116557292945492) (lf 1044943977952641086) (lf 5436088337)) (node (lf 102816351084699) (lf 981890277923356712) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862863) (lf 1144042956669141078) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 720650712538939400) (lf 3260711) (lf 3260711))) (node (node (lf 2214846491) (lf 1116987273641295896) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853827) (lf 8043735273822407524396) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755045) (lf 1103475376589717516) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277151) (lf 828747003226963980) (lf 3277151) (lf 3277151))) (node (node (lf 125355869642914) (lf 704552) (lf 125355869642914) (lf 125355869642914)) (node (lf 1654924) (lf 1117015860944044084) (lf 1654924) (lf 1654924)) (node (lf 679987) (lf 1130494776672829472) (lf 679987) (lf 679987)) (node (lf 9060024344) (lf 828750302432985110) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 79791760605869320014209030) (lf 9060401204) (lf 972867685371740196) (lf 79791760605869320014209030)) (node (lf 3959857203) (lf 14630568026) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 1008916274539659336) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 138002266898506) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 1053962168901124186) (lf 122059079008336) (lf 12013723795)) (node (lf 11732417495893935505438) (lf 116555078336552) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332287299617) (lf 1053965465221382240) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391797) (lf 108864000294920) (lf 3391797) (lf 3391797))) (node (node (lf 14966579355) (lf 981890277923356696) (lf 14966579355) (lf 14966579355)) (node (lf 927851487757353094) (lf 9371954890327439704108) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1925227) (lf 1130488178797658132) (lf 1925227) (lf 1925227)) (node (lf 3457383) (lf 5903633724897170210836) (lf 3457383) (lf 3457383))) (node (node (lf 1333122667058085924) (lf 125355869110316) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1071978770998051014) (lf 900822186901176378) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1728691) (lf 1130531060557086752) (lf 1728691) (lf 1728691)) (node (lf 11543085067) (lf 999900282413105174) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 1204359) (lf 1106022) (lf 828752502127362080) (lf 1204359)) (node (lf 8633913991695749628042) (lf 12482953274) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 981901281160872082) (lf 8634103149472806371386) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2039929) (lf 1103512761596231716) (lf 2039929) (lf 2039929))) (node (node (lf 11611021453) (lf 1008908580172857402) (lf 8191327237512327004198) (lf 11611021453)) (node (lf 16577405095) (lf 864785690750451752) (lf 16577405095) (lf 16577405095)) (node (lf 104576584825608357357961242) (lf 8634058127770183745620) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211535) (lf 5903624711100845686792) (lf 3211535) (lf 3211535))) (node (node (lf 10256777031044682629126) (lf 12885426200) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 175926223028256) (lf 136347495743528) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 1130491476527284232) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 1071965572093034504) (lf 3195205) (lf 3195205))) (node (node (lf 123158188531856) (lf 1144030862041055256) (lf 123158188531856) (lf 123158188531856)) (node (lf 128106595147913) (lf 954873077803057204) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 1103469879702585366) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 891802896105242644) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 116557292929064) (lf 8560145022098342395936) (lf 4630618117)) (node (lf 12684992653) (lf 136352327729216) (lf 12684992653) (lf 12684992653)) (node (lf 117112149942421) (lf 105559962075200) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007707) (lf 134703463350314) (lf 1007707) (lf 1007707))) (node (node (lf 1433735) (lf 1116998270033264704) (lf 111063023091786) (lf 1433735)) (node (lf 34638576050203) (lf 136347495333928) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 1117012562409111638) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 5903651732698609958920) (lf 3195163) (lf 3195163))) (node (node (lf 10404368998033136959498) (lf 125351036780568) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235326147) (lf 8633913990591875072044) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425509) (lf 1130525561388253192) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359063) (lf 828743704692031500) (lf 3359063) (lf 3359063))) (node (node (lf 29139809902627) (lf 125351171489816) (lf 29139809902627) (lf 29139809902627)) (node (lf 13893198019) (lf 119852807929908) (lf 13893198019) (lf 13893198019)) (node (lf 1144045712696787118) (lf 1130496975293464602) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3539325) (lf 882786896194338836) (lf 3539325) (lf 3539325)))) (node (node (node (lf 319495) (lf 981879286095626284) (lf 882806693040783396) (lf 319495)) (node (lf 16040452267) (lf 128657088397396) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348809) (lf 9371900862525073948744) (lf 53332287348809) (lf 53332287348809)) (node (lf 14093884496544902529086) (lf 138003608961118) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805715081) (lf 1117009264881107028) (lf 972886384317235268) (lf 10805715081)) (node (lf 9224218816401005428890) (lf 1116998268757737512) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1144037465621479630) (lf 9150593986731289870426) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3457321) (lf 6125057697579801018376) (lf 3457321) (lf 3457321))) (node (node (lf 2080595991) (lf 116553870114840) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 9150539918246993887276) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500754985) (lf 1103489670241091596) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440993) (lf 6272631652368769122316) (lf 3440993) (lf 3440993))) (node (node (lf 125355869642884) (lf 835624) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465227) (lf 1117018059967332404) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 1130507970812559392) (lf 2007267) (lf 2007267)) (node (lf 116557292929048) (lf 8191075027137100775446) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 109960827576454) (lf 123154362794036) (lf 8560289139485441769508) (lf 109960827576454)) (node (lf 1466531) (lf 125359358771296) (lf 1466531) (lf 1466531)) (node (lf 103971162662587912732344344) (lf 9150611991234194735176) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3416479) (lf 138003609075806) (lf 3416479) (lf 3416479))) (node (node (lf 7748434236364146507923) (lf 1026943869403299936) (lf 1044953874094162008) (lf 7748434236364146507923)) (node (lf 12953575611) (lf 119852807929896) (lf 12953575611) (lf 12953575611)) (node (lf 12986944727638820388896) (lf 9372063005305799114848) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522869) (lf 999900281473581064) (lf 3522869) (lf 3522869))) (node (node (lf 8191210140627843104918) (lf 954873077803057176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 9150638997438796218412) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261609002) (lf 738671711003901972) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3441003) (lf 675621313334919188) (lf 3441003) (lf 3441003))) (node (node (lf 58827831877675) (lf 139649520484396) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513254010252492816) (lf 8634031091878768312378) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 958565) (lf 134702523777060) (lf 958565) (lf 958565)) (node (lf 12482723851) (lf 1044943975268286486) (lf 12482723851) (lf 12482723851)))))))
set_option maxRecDepth 524288 in
private def p36576 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ac8e952678512468c16152658f861c02931c33b07b5474e8e98dbca4c3191c322925fa2e239ea92ec60305124704311525b89d2391a92cc15902be36e292bc04700f50c9e2f885e5064e0aca34ac7b10d294956323864524a7371c928d1711b8944a62ec865122521e4a342c6850cc1493e2fe86852385493673d924b1d19480e2ec92030ecd1b4e36987b10dc9489691286d4a473017c91c524b87e248da924c15701560264923c69d0f5e1a4a922c08d008a028a921c9f91422072c544524187ce39da91fc6a1015548f602f8e2aa477068410f5239834e079a91bc6470c8613a291ac02b043d47ae04791eaa46745c473f523180e2000c08c522f808e01e290bd217015548b63cf86b0a4571ac4912c79f0d41485e351915d0231484e2bd8daea423021c0448dbea40b02348f351ff8f5e1ab28f7c05d242547a60328078a3c301c405591e90d0d19e63c586c08ce3192432281b1043d077e0ef82971cc9077e8f08e210ce2489471b81df03de47ba0efc1df23c2388471b81a300be19c40469225242e192432182570466392c044824723fe19e418c832503ca1b543cf92190d4203241ee80aa8cf3485c33882331c96091c044805f02fa3a548f280ab0d4219e436a91eca3ff19c490e8df9244a034c8f7cd45008a44f28f0c671047a485a368d2050da11abe0af81188ceb1ebc36846718ce202dc8ff46719ae2485c90e8df9019e021432991e11c96090c8ff817d02f205d474a8db71ba219c40958125245519c6075805d23ca47bc3228643242202ac08c86ad0d5e19c433a86c70d7e062c09f813d0986080454c522b9b3635140299174a4531ec435f51e19ae2485c90e8df9019e47bc12b80850442192432386450c8608bc10f8e21005600bc01e91d31ba2025c34986710d7a478418c80c502fa05e41e78e951b6e3a2c913c0eb093604fa912d2170c92190c05880b304d60c62911c6470c8a45c4742522187da13a290fc7b10d3d48760b786490c86095c90dc3290631485e90b8e64a42303ac02e9210a43317c42f2806300ca0aca90bc6490c86095c1928319242b02c413943278c92190c0b783270631484e07580ab24231a7434f86a10ce219d433c86c70d7e1ac40c5813f0982046a907c0d900f1474e0ba91d2a41b013c051520b8d661e2c36b5209823201c4903c6ad240b1ebc34352038f861e4a900c6490c8a47d604891f4a2a3024c8a8467b8cf61b628ffc6490c8647848fec257063147ee0228078a3f31f143bec7b70ef947de36c80ab0cf61a928f5c6490c8e47aa8fac25d0435077e8fa8dd102be36dc14c8e6483af075c00d81dea3eb05548f9c6490c8e47c6047814e87470e8c89951ef82aa1924323815702b237446db808f23d547b60d381e4a3d703d40a951e98f5e1a728f3c04d01454796323864507ca478e74291711d1547861928e64a3bf17b42ee80490096152a8eec0e1009601f28edc06706720de28ecc01d005e07528ebc65f0d0b1f0434287b38f6619428eac0df00f1474e324864723a3023c0a951cf87e213a288ec60d2239473632486450c8609942df91cb818a0c628e4c60906c2110a8d1d1a30e0106ce0d981b50bf11896219873b0c4a1a0e34187aaa38f182432b51c58c1e157431051c38c1a469a8cad1950e0147063d191bf8f6e1bda340c7a50d0246f638b831ca37719c439583fea373185c22651b782fa0c648dac0c709cd46ce30d8605057218d28d8c1af006146be3428712a35b061418f51ab8ae6170a8d4c7350f6e1d728d3c63b0cc11be637c831f0d021c5a8d2c7c123471f0c37a51a18516455e32891570df1467e2fe86248f2f1e5c2ec47378f4e1cda8cec6430c3219aa35dc6830d75466e0378ef6a3331ccc3a4c7c30e91465e3a491958f861e828c9c0e304e5464630285730c611cfe3e1873ea31f192416d82dd050608628c6d1870bf1462e3d386f8a31309c413480c8a30f00ac0168524a30b06e412f8218a307097410b518184b608628bfc36b07a545f61e483d2a2f713e43afc7a50f4e1d7a2a2c6070a8945e63008459081210c28a1c3f1228545de18082daa2eb01848b9c0e100f145c604983eb06820f3a8b7c0ed021545b678c91611e2d0b7e32482e505bd45ae32482dea2d302c405a84e0a2cf05ec270516585ce195a8b1c0b5018a065a8b0c38d1e39457e033837480f7018406f807aa2bb1e2c359515b8bfe14ec8acc6510ed6455e3d387b8835f06b40d785f8a2ab019c1f58374a2a7024c3228d3f22a30fb41e7514f8c32137a8a6c0df229705b40ca51498b8609648a3c3f501914516079841ea28705c4270514181be05b40cb513f81be44f60308078a277037c03083a300f50436076810c833f02bc05e819a8333067c05881988c6f121c31b51398c0a18da89bc6050c3218d289ac0c3033544ce03080e100f944c603083a500f944be3d7872a89c734dc24d8d3e89bf138c06284dea21f194418e87b50f6e1c5233fc7b90d021be43da867f0f46443a896c49d225719443a491298f861eca893c25f043544960d88216a24717f4311853522431e8c3b4c7b70ed1447e2f785e10cad4476311865f22371e8488cc7c30f81445e2fe861108d2189207ec0fd029944562fe856908ee189a889c417083200c2888c5fd221f18942e58288a21b12dc31f84c1081a1272310c5fd0c41) (ReplayFast.packedGroup 6 0x4b8a972c2590b7d4b869708dd0a58706ac96152e380c605ec09152e1857e392a386c161010e1c3296ec06301da4b72390c79f0e414b7e03192dd82da048a96cc24525b6388c12592d8a5b7023432286490466086a96cc5c11c6d1c3617b813d0e1a1d6c36152d7a48e02aa96ac04f046e4b4e0d581d4a5a31ec4967c69f01554b3619882baa25f02ac201912f0d394b2e12c85c2a59302443f352c797ba0c82962c0dd04e54b0e3228649012208bc10e52c18056054295fc325056d4abe07592ad8256271a954c2bf02794a7e02d80cd253d4a9630f82baa53f025c0399289a4da1a5a943c0eb023147f615f8202a35f12dc20684c1093d35ee2608cf49aef190c324817523f935d604482029a1f07dc36f87a8989317f4954414f811e191c324825504e602c40a74b99811e191c32492ae93930bb418e4661823a4a34330496584a6087a3f3c6450c921f9a330c11d23d6023c32386490cc22594098812b250e35d2330c11d173205dc330831b23d6191c3218645139226c46878d77189236ca6bbc649023a023c32389c701ca0542687c6470c8a26c432189c91be63126261850713712e668f9811c8e071edc38149c780b6034c0ac8189023248b436547898f161ba2330c11d0c8a271c3c4897d063a1914324896f0c86272431c87150e361edc38e87030f9a0b0c2e592a50cc1271e8f58965026204ac9448d7492cb47ac6d08127251235ea17ac061008e475208ec2f51aee0474338c061008e45ca08ecd1d023a46bc08e82f51aee343c94f85f10bca190c32286490ce2367415882b705720cc46dc812b139225bc4e3896504ee0a2c37f871d0f5a4aa40fa8dbb00a606a4345c26d03a919c617a8d7701da4a7c5cc8dbd03de312208ed29f0d1604743388b990be217941578dbd03e6373c93fc62f05752e6614e8dc08ce34a7c08e8b9900d6370c02d8d9d252a04ac12a8db901c609cc11086710329477639887110d3519c66ce8165016e05c43388dcd1b7e48441248dc500ca191c32291711b8e0f94055869f0f621b941028dcb834207b208ecdcb00b6191c32186450c92487412b8db9063249fc069815502f205f46ce8dcd025601cc34387af0d5a1c9408e81190012003c6e291711b8e0f941de84cb1391372e94f86430c9201bc5cc8257063205f49528dcc9733370c3c4c6430c8a19248ee468b9b961e24345838f1b911e266e586430c8a192490e82571b720c640bc817d1b3a373428292ac8d172e646e78dcb05ea35dc94f8dc30f121a2c6de929503de03b4624cdbb182f014c085468b80b6095493f92bf0d1601cc0978dc1053a36723c4cdcb0c86191432480e31b9236e428584f7182e33f41768c488d171a2c3cf872f0d0e1ebc3c485c11b92374412883e30b56100c32d84eb09ee37346dc817103354afe06a8dc8a4ff00cc01b8d4d241b36ec8efc0dd047a09ca5ccc5dd0bca155431882bb1b811bde04680dd047a483217acdc10dee36ec17a86430c8a19245cc8d1d00c2012403c80b3016228f454c8a2906320bb46e14bdd8f4a1c5a5cccbdd05ea190c3228649171a2f9c5cc896505da049c6e182991b392f7617a8dc10576477c5ee8d1ca3bf1bdc17a929f0576477c09381351b3a372c14e862f1b7a07cc6e751df8c72190c3228649139225bc4be82ed24cd1bde17a929f0c86191432486f71b820aec5ee8d1d03de36f414b829d1b86367409391dd939225bc176897c97bb04042ee86450bde018495d8445088e12148ee46f785ea4a7c32186450c922e345f38b9912ca370417682bb1b860a5c14c8dbd1b3a07c40948dcf0c5e372a17ad29f0c8a370415c82f51a3a01848ef896517ca1bdc5ee8dcf066203846dc807f02660e9c6e551df85ea347494f86f71b760724030864501c201e48ef8a8a8def0bd437b8d1c8fcf06c412d821e8def4afc8ba42f59b820ae40808d0f253e190c3228649258227244b787e712ca271c17a87b70f464aa42af89c485eb09dc02d8d0f253e18e437b870305120b0c16381bf038607bc17982f5040a36f4373829d0f3e3674358927ea58304c41988db8a57f04042ee86450bde015c22392bd94264aee497810514bd4ae627584dea56f188c95ac6510f461edc3da52b38df61b7e3c886dea56301e4957c01902a14ab622584f319894aae05880bd245d18962fe840b08ea12e431246838d061cea3afc75f09f54aa63068622a54f1f143a5c7b70e952f762ee85ed0c8a15542b2854717b94a9632386430c8a27244d884cb134d4a8e91686e68f4b1e9c3d252a18d4a02aa94fc64513c14a768f58dc0a5371d143b187ca8e6b1edc39a52998c0609dc1455297843e38f294ac5f10bca0ada8d7c3251b811c068d78700a52718542628660a52309dc144528f9cd20f9c739467f8cfe1942946c16b23e54a2e2ab9122a3d705cc8f55289811e191c324928781de0542942c0db24091f063e187c123854a0e6df857b1b8d138e2718d1ca48b036492251e7816202dc8f352678c06499a940c0b50b7d499e13b9266a4b349646ce81571b4149fe08c80eb01ce35da93ec05f0d461b5c05585a703d549ee10292798156487c37246e38f5e1b8a93bc6470c8a390c93ad1711c8149ce3cf86d49b0736946c18d2924e3049c08c526f8d9649b63cf868aa4d745c47154e2f87c638ba934c05d015648ac08f51d381ca)) (q (ReplayFast.packedGroup 6 0xfa4193926b0c8e19146b286611b7a37dc92892829bef49ac0aa80c5018602f405b805b0c8a192410f92db258600bc6a68dbb010a00cc0f780ab0d3a1ebc6e28df18d0e49f26b2c3e9064e055402d8087015637c46fb869d0f5e1a4c08b8179018602dc322864923ee196c8e9849b1c86086c96d82210dd235928fbc087018602dc32286491c7a086c96d82210dd235728e9c6470c8629f2727c65b093629f26fbc0c5018602dc32386450c920ecc1e7802f043e49da6f8c3270c8e191408b817902da0fa40aa805b010e02ac34f87b10e4e1a8c3c5870b1be245c46f286d9022e05b428386450c8e05e41f4815500b6021c055869f0f621c9c351878b0e1637c48b886430c92399c32d82bf183613d49304df1810e0fa40aa8da11cd2126c6d1c57b0775368632d8d9d857e0bf26aac57b18210c9e08b816d25fd045e08b80c3016e191432483271b4a087c01780c5017a0df46d645a3a3ee079a193c117018a030c32186450b46045c6d182470db236cc979926b1b3a021c0aa80c300b6191c32186451aaa36bc24d857b19d6196c6d583271b42034c055869f0f621c9c1dd4d558c8e191497846d98be217940be86ad82f60ada2d1c5bf1b6d045e2f885e5022e271c2d146a58c8e19141f393088b471ab42d1811724d6030c6fb92550d4a377c6e180870db207bc0f98e4f0662355236cc6a50b46377c08b80c31bee495436c8e4f066249ac6e186470c8a399c8b88e6909362b5a352c0c3022e168c6fb92550d5a49ac1938db90d4a49ac6dc80eb010e05540f781f31be11b662d1811724d6030c8e98df70db2370c1938db89bef05c40be8dde8db303ac04391d306361ab42d1811702aa030c92a86d903de07cc6aa83271be337749808df725fe091c97d83e924d2112c6f8862f25d135560aa80b10186016c6aa8e051ce209cc96191df0b824be41108e3d1aba39cc12380cd07d249ea36cc0c3022e168c8e992550d5a031405b86470c8a192435286d9010e055406280bd00b6191c3228e6b01aa0f84055869d0d3e1ebc3d886870e4e399c8b88e6909360edc19a800724fb0ddc1bf8074a41345c473347958f6e1e542ec46d9848e38f410f92db005e0f3c1eb46a58d5a168c08b80c3064e49f435282471bb24b6c1eb46a580b649f46f383e5010e055490486d90eb61a9497e80aaa4fb191c3229306a4ab39b41938df2a3a7045c2f885e5138f0bac15b46ad8b46045c06185f10bca375c19382b68b471ab44e385a323a64ab22d1d26b255e370419285a29b9f016c0f7803700e1271e356812b24d6373c4e38dc29b9f055493e86ad0256034c126868f03e64a5c4e3926b0c8a030c05b8649043619846e78dbf0b8237442bd9254a52f49f413685a2a4fb49ac356812b1b7a271e07589c6a41b0afc17b4e359c3a086a717c0eb010e1b5c09e4dfb8d96062a6aac0c3016e191432481a1034e4a5a36bc6470c861afc3d886c90d674ae40c546ad863604ac069926b02aa02c4061805b0b4636f404392870d5a1acc3d7878b0d261a1c35186d7015638bc6fd803700e207d471a827325b2088404b8d549c5f49ac6de80870636034c05880c30dee09cc6aa8e1d84421ba601980968daf031406186430c8a38bc98945a38256034c9358155018a02dc3238645241a168c33086d71b764b0c6df82470d1e07cc6e785c11ba24bdc94146d78256034c9358155018a030c321864503de1a3c12785bf1ba1168e02d812b02aa4a1c359878b0d5a1ebc3438693241a034c06280c30c86191437485a30d1e01c412780370b7e4bba2d1c0d30162030c02d81ef03e609cc11086d70b46093c97785c11c924b0c70e46d7810e030c05b86450c920684002821f012e35622d1c6a3010e055405586d7018a030c321864503d616fc97785a324fa2a62977ce4b25863882374c05b0256055494386b30f161ba436b86a3010e034c06280b10186190c32281a7048e02ac0f582730b7e0884102820325de168c15f817d1ce5483609580d302aa02c4061805b241a021c94386b30f161a8c36b86e9260a07bc0f992db04e6477c1108dfd1c3a069c12385c1040a02ac0f585a31c414c1609580d302aa031406186430c8a1a3c123824f25b64c6a906c12b01a649ac0aa80c3241a1a3c12392db1b7d483693580c303de4832935c0c3016e191c3228649260a4c64935531b8b7e392a98cc0c3017a02dc323864902a24c5e01581eca62b031406186430c8a0f9c2df8e94a58315ec744526ba4d64b04711526ba60a04ec33080c50186190c322926b1c5a15ec989c5bf1c6d49ae98286470c8a49aa988c2511c954c3e27a8402a61b196c2d6523b818a030c918c6430c8a16fa904c0c3016e191432491ed03ca48ec6ec468f80b61a3c3ad86d903ca003400292088d1f016c34786b524614c2e1f491e4a44b48940f452fba5f637da984cde7260f45c46f25305a3d605d42f885e503c20ada981c78b0e154c066ec92c31ba94bfe06992fd81aa37aa97dc5c11bf14be69618e3d018a030c05b86470c8a477c2e08e730af639a497bd263079d4bd61108272a5e7191c32283e51b5e4bc68b88daca5834b0410f52ef848e069c04486430c8a1a8c36b80ab03d6168c2df91e51d29487e00980ab243e19ca976c5f10bca04c40958d871b5203b4975c063024605e415752e99bbe0c9415d52e781da) (q (ReplayFast.packedGroup 6 0x126c9858163010e016c74380d51b42091405586a30f161c2c1298e4324aa095c7344da189363a1c06a817f1d164c2c0b1808700b6489c6f88e43049602ac351878b0e16368260dce870c8619242838de709ea306a6d0c1170c8619246d08e551cd137c602d86450c9202443f3821f1c5a008401781ab049e383405581ef006e1a743d78df11ced489e24d8e8701aa05fc745930b02c6021c08b805b0c8619249138e43049602ac351878b0e16495497d8e5586320c9472a525589363a2c6d0c16304963682913c0bb02fe126c745930b02c6021c02d86450c921f9c10f8e2d034206ac1278e0d015607bc350879f0daa07928f7c259246105fe12c817f246136ae1928e5e82ff36ac0bf51bb815646ec34e4dab84b236aa0a0c141015536ae32186451b5616fa717d189064a48626d5c49b07e60fbc73b46d787de16fa1bad2d7012d05fe1f98e7e82831a849368074822f49ac0a080d51b92050406a80c50186191c322864902fe05bc0b8926106ea48c408b86d71cda3a2474a82bf1aa91b5e08b837502820354930817f02de191c32186450c921b5c6088c151b56196c97b4dab818603140a080d524623a4236bc17f02de050406a8117057e39aa08bc117028203549648e4486eb050406a92611d0e05fc24d814101aa05c4746417fa5fe050693580c50186191c32281411b8a45c491892d8828349ac08b92c92422055406280c300b605fc0a0816d02de05c490992fd01561a7c3d886bf0dca1c9c91886450c8e16948b886d706ea4c1c0758143057e49521bacdb706ea39ca36bd2771b4a489c72345a59b5a3904733837581d60afc0a1414182fe49ac08b92c92422055406280c300b6191c32186450c920dd40be817b242648ec36b917123de050435f87b10d3e02ac954928f057e30546088e2f0b4a37e20a0c13f028203ac15f8daaa3df030c062811702fa484c93592c92422055402d91ef252e02aa983cdab1b5e00441de4375822e4b241ba923b0186031490981df04960a5c71d4375a476045c97e817f24d64b24908815500b602ac983829702f2077c72993111bba1914323917124d6045c964921102aa016c055869f0f621c9c34e87af0d0e05fc6d4812b06ea0ef472a4375818a02f402d8335000e0dd41bf8072a623045c984d2c91c754c1e34f87b10e4e1afc90881550c8e19140a0813f001e4c1415f8e671ce645c41de8e68a60b1a7c3d8872726030edc93b52c1a2e249566d18e688d4f196c96046a58d4e02aa0bfd26b022e4b249088155018a030c02d86470c8a05fc0b6816f02e24bec90992f925fa0afc055869f0d461ec43c586bf0e1648ec352917124aa36cc24d8dae8d673a5424d91e28d4b4b2497c82bf1d0a4bcc73f417f822e055406280c30c8e19140bf817d02f6484c35993010dae45c4918928f057e4aa471786a4a55336dc1f38dae8daf05ec0be926b022e4b2490881551bca36b4954812b0dad4c06964923123dd484e9098249049648c47395213a59238f4918927c8d6705fc0bd817d24d6045c964921102aa0314061805b0c8e1914055869f0f621afc37292a922e248c494b86b3027a00340758207242636da359c17f252e1a743d786c702fa12fc0aa86470c860afc3598ddea52f1a843cf86b1022e4b2494b8dd8a55336b47208e6701d64aa2352c6a51bf14ba61bf8374a3df49dc1f38e4a9bef49f46fb43b580220ed20bfd26b022e4b24908815500b64be497e92e902fe48ec0ef824b01561a843cf86b123de36cc8f28df2a3df045c96492f924d64ba40bf923b03be092c97e921102aa191c322849b260245c46f391ef1b5d4c069358117259248440aa8de51b5a47be09591eea5d3045c97e92c925f249ac908815500b6191c322817925f60afc12480ab0d3e1ec435f86e5247604f40068203040e08849748e7f1d2a45c496052e9a4d6045c964921102aa016c05586a30f161c2c05880c30936478c32d92e905f14bf606280c30c8e1914918930b1cfe4c5492051e38c8e19148f152fb8c8e19147338e6d22e2126c73452f9a4ee126c72352f78af639a26fbce3d049639ca359cdf702561aca979c65b05f94bc6220848a85ef09cc18d82f6a5d30c6c13952d9822e4b2493592b98cc24ab69418dd0877b15ec1de5297a4d6045c9648dbf02aa016c0bd91e51b49393e32386431c9d49f61249310a25f13d48975251a4da1cba1dac57b0771004612482bf001e00440a183b5040d38be0958e2e8d4b0f9c32386450d4a0fa4928525581d604f2928c17123a549068b88e88a3ef00441dc51e582564a1a710d2411d0937de736817b1b55359634e80aa822f031406186430c8a16fc08b4327857e302a08bc11702f20c9c36cc6d9049e094471446d99c6e09347394327864e045c0bc86d924d6055406180b700b619143248d651c6e37447398e9523ca021c05586a10f3e1b546fb8e4b043e06840d58e2103de07926fbd26b1ba2021c0aa805b23ca02ac34f87b10d7e191c32282bf0282126c8f14d65864e045c0bc86d924d6191c3228d651c6239b46e68df71c8e0afc8fb83e723a547de6fb8e47034e49ac6e6808702aa016c323864501561a7c3d886e5040e15ec8e9d2331d1137de9358dcd010e055406280c3017a02dc02d86470c8a192410f802f03560f3c70b8e8903de00dc1f380ab0d3a39fc3d78df09acb) (ReplayFast.packedGroup 6 0xcd619a8e6b02fe045c32386430d4e0f7427483dd0c8e19146d1930b1d2a0f9c9208e849b470f748f746a78d4e0cd49308e0c8d4f0cd46d191ef0db205fc32386430c8a192470291711b5637c415f8c110d4e30526f8c6450c8e45c40b080871d1a393c93b82531be136ae0b0808700b602ac34f87b10e4e1b9435f817f1b5600448f14e0582fe045c7424da382c20cd40bf808700b6191c32186450c9202ec0638da30db202ac34e87af0d263a34748865b182a0afc7228e351ad1004600883b69b470cd41ddc3f31cf50cd61dd8335022e358e323864309d22c3e1f88e668b471ec439343bb87760f741f183df23de478a1ddc335022e191c32183bb09d10ef6048825301910eee19a83f50db2021c0b0805b01561a7c3d887270d3a1ebc34983ed07e2031c05d817f0c8a192470e8e7707760edc2bd80071ac50cd60bf808700b6191c3228b0f1c160ef47368e291cce058c03391711cd2168c36c80ab0d3a1a7c3d787b10d0e1c9c1db833525d238122d1c11704b217046d18e711c7a0e4412385a29c17191c32283e107be474a1decb0f02fe045c8f786d91d0a021c0b0805b0156191432391710d3e1ec4393817f010e190c32492ef25fa0afc60a8e0b077a4c1a705c117064e382c73252fd80ce1a7c3d8872702fe021c08b92f726014bbe34f87b10d7e05840bf808725dd382e0718e0a9d0b191c32186491cfe3a1432d8c1511f60afc72092f784a6368a2d1c05b2375001602d80ab0d3a1ebc3438075000a168a6d1c6450c92024410d8d5d84de0322587c17f010e016c32386450176031c1ee8b0f1cda399c0b1917107e639a436c8e7301561a7434f87af0f621a4c39383b7000e35746d18e3c9abb19143248da104364bdc6ae4e058c8a191c8b8805b000e01d40f78e0525f31bdc1eb4b0f87ba05fc043805b0c8e190c322864902c24be436c80ab0d3e1ec43938b0f22e238ac97e92ff057e0ef460a93078cb63a2297fc3b725ae49da97ec05b02fe4be41ee808702c21b640558b0f25fa0dfc060833506f138ae34f87b10dca1afc0b0808723c636ac0088e2aa5fb1a743d7872b07ba0ffa715c69f0f621c9c1ee817f010e0edc8f14e0b86620652587c17f0c8e190c3248e7f1c563a1432d8c15057e39049618e0b03de2c3a97cc16107ba031c05d80870c8a19241f783f31cee38ac12680ab0d3a1a7c3d787b10d261afc3728727076e001c0088d639c82368410d8d6325ef088404d43278a0e05fc32386491d2a37e46d584f5064d4bbe007813ea5b713ac05a85f10bca067496cc331055d4b5e6d083d6a55f03040918161010e039409f418d84ca16fa0bfc17f0c8e190c08b818d09d1496609d815724b20a946ef52a9a43a39aa94bc6470c8a49ae04983ce831b045c32180c70c9206340bf83f124d54a3e18c83251cb106360bf8117031a035493ac4bf249949861f88e7aa467019412a80c89ad335a46d08e44876b1afc372872707690636323817f0c86045c910818ca4470e141fe4e558126191c32283cf0676008c12a8e37a44e03220c6c17f022e191c321818d07ba13a20c6c18d049205840bf8087022e016c323864301561a7c3d886bf0dca1c9c72a83b51c6d39560bf81170c8e190c70e84e89c4309549184e1d87e20fd474243b582c2021c1da47e787ea3a420c6c17f031a191c3218117244106360bf8117031a38743f34e0d822e48da3f3c7e704a205840bf8e0d1c4138de8e78e769c1b0244043805b015605fc08b86450c92094c6d0821b0442492c34e87af0d26021c7064e21822e191c32191cf1c811f9e0bf818d022e1f9c70ed24b1c411f9e72580910fce0bac36c8161010e016c0558dab8d421e7c36a8e4b01221f9c71b82eb0db2016c97781ef034607920c6c6470c86045c1fa84e882ff06343228647246606340bf80d51d19368612992da82ff0634744817f1cda06346b6c1170c86192412b8dab063105fe0bf818d1d2a0f9c043805b02c20944055869f0f621afc37287271ada4b241da8e469adb05fc0c68e9507ce021c0b0805b04a202ac34f87b10dca38c46b68e470af60afc0d382069adb06340bf8e9507ce021c0b0805b04a202ac048869d0f5e1a4c0c680870c8a192412992db043638746b6418d82fe368472a818d2446095c97d52238c8e191412291712616058c043805b057e488c05580d524c1488e12281630d461e2c38592f31d090636911818d01a60354735921d1bd506360bf930b1caa488c73986450c8e36848b88e7b010e058c125805b031a02aa935ce6724ab0c641928e52831b1a743d786c7022e399c0c6921d09ea37920c6c6430c92399c18c921d063606346f2522382fe19143238da122e239540b18087057e0924911925501aa39ea92ac65b2616016c05586a30f161c2c17e522781ba0f6a72ac1170c8619249138e55259238f41308319054a0c6c90e8da59b4a4abc6ec4e55a4d6094c935817f244e39cc6d081170c86192492a8e550db2093c18c83251c4d395632386450126192410d822122e24c2c0b1808700b602ac34e87af0d263952739c1df1ce549ae322864724ea3682913d22704a64be2913d255244e4b2497c5255819a035472292db1ad1489e0bf82eb0db219143238da122e2024c9858163010e016c32480ab0d3a1ebc34992f90436088472ad2db1c1b1ba46b14da182fe)))) (q (q (ReplayFast.packedGroup 6 0x1f9e0088d2901c2018c12c87e70192009409147e787e63902358c0d11ab21a86022920e8cc3198412482471c5119866aa8e3c83bf0fcc91e83f507ba4844055869d0d461ebc3c5872b0e16077c33086a11b9236e46e684f508011a861ee83f3247a02ac34f87b10dca1afc1fa80b504b209cc11086a1057e399a350c203001a069c0a18e2d093638c2330c31b07e619849068dc48cc30fcc73341df8d3e1ec435f8e3d1c8636fc723811789364aba04dc3f523dd004608b91f30136077c14b80111b810f3e6bb83250565077e04d8011022e17c42f286430c92095c18c8325253a0aca04dc0110cc2191c3228c15013639cc0ef857b241239a20efc09b1136094c71e409b8136004408b86470c8a19240ef809322e20f3c6e2802d02a5077e60a809b022e47cc00881171b8a077c03392f683bf004495c409b80221984323864501361a84964885f1c8a15ec0ef46a18022026c358806b018e02ec60a81170c8e191432486d91b9247ac0a9802b01ca03bc10f925f197a1a82358c0c70176004433081170c8e191432487e707da372474381530af600ac10f8e448137031c06080bb182a004408b86470c9223e403586b1259249f46b4809a8d63004447c806b182a1b6435848f9818e02ec0088661022e387492583ed11fa15ec73b46b181aa0f7406380bb022e016c32386450c92026c8f5815300560394077821f0d420ecc8b892771b5a36340448127242d1a861ee80110cc2016c47c808901561a843cf86b11b0615ec6d792711b1d360e02d8db724e2366a47cc3dd018e02ec02d806911f2022c055922b1b05026e06a83dd018e02ec008866100b6191c32286491b8a37448b892831b8e4b0c6d0821b011636ec6a68221015600dc923809a9adb47ac94a4d69a62e054a6aac24d1c4530560088117182a47cc6e14c15997a30548f74cbd8022045c06a91f31b91305600883f500d60fcc1ee80bb182a0924044805b01561a843cf86b10022045c02d86470c9237148f581531b5a039407792711b19226e00881170c8e19143248dc31c7a023c44d4c15a3de096405d83f311fb004408b86470c8a19246e2889b1c8123e600881170c8e19143248dc71c86226e91a815280d705940b48db323d63732008c06b0022034c6f8417f8e3a1c6c190406b80220354066817f0c8e19247358d69057e2b2c008817f0c8e1924035896c866b191c32291d283bf39ec8b88e868023045c19a92c904aa00441ee81df2462226c73983e711f1226e985817f022e49d444d48f99caa3a1a0efc3dd07c60f7c71091e280230cd400881df02c24aa492c41df80220cd412a92c9010e045c02d86430c9223e490e831906360a9460a923103be23f46d24c15810e016c722885f11fb092c05586a10f3e1ac402d8deb23ca36c247cc011066a0954964817f077648c473588f91c8a23dc74843bba4c20eec722885f1cd6226c47bc6470c86192415f865b1829217e1dd8e90864f0fd47464011866a045c323864300220c9c0b09259243a13a43634327864e0cd4008885f052e383472f485f864e32f419a81170c8609543248319243a00440bf86470c8a12fc28388491c5e09b447b81ff10bd0c9e0088335022e0c9c71088f91ac639b247cd2c902fe045c323864309d2226e32386450c9239fc7238e9522e20afc6aa8e88864f021c02d8011066a095490980ab0d3e1ec439392c902fe191c3228d6d11f2004419a8255259201940bf813b022e191c3218649064e038c064889b11fa196c97043278d461e2c3ab84bf066a4b240bf86470c861924193865b182a13346d4c2bf09ea37626d1c08d01260f5a6b6c33504aa48c4008c33525920044175921d052e49641528d6d03be021c02d8e3b049602ac350879f0d6236a4943812b1bb935b61f98e52997b0cd414b9308961f33ac66e84c51979212632386430c92305460584c5180100460088161161e1b1a008c335259200446fb817f010e016c323864501561a7c3d88727109223e671e8e67258239ca424c335259200446fb808700b602ac351878b0eae02d40bf81170c8e190c32286491c56212447882bf182230542d08c0e91e3391c1f88e4090934b2432386430c92196c60a84cd057e13ac27a81971bb1004619a92c902fe021c02d83f507de0fcc3638e671c8239dc12480ab0d3e1ec435f86e50e4e0042363c16102c639b2100c18109ea141c10042f39bbe09246ec42018c8e190c32286491816338466e820105e638f219ac117066a0f7436391ef26164932363c3dd246e382a19ac6c7066a192412b81170c864a3a363cdab0c920cd412b81170c860c6490e817f0c8e48dc28386c71bae38c427a88f11c5d1b1e90e8da30c92095c08b864306320c94175817f0bba191c2f286390d8e39cc2e08e2f0c6623f442488f903e617f488e46c79be2045c32182570c920c6418d921d0a0e1b1c6b64df1822e190c12b864906320c9490e8ddc8d8f021c02d824f01561a743d7872b0d8e05fc32386430c8a13d46708cdd031e16846f8806f261d36ae19a81170c86095c3248319064a48746d581571bb936ae6d5833503be192412b81170c860c641928e27022e190c19a82570c920c64192831b243a021c02d824f01561a743d78ddd0d8e4bb40c44df1a44a02aa6d5c33507e6192412b81170c8649526d1c16302ae37ca353c24723d9) (ReplayFast.packedGroup 6 0x16fc0f680c50056054a2eec6450c9225922d2c0111a590eee6b68078876b07248914203811e191c32492b08287096400886430c8a16fc1f98d3480f3050c03c80111a3a019407083348287080c03c8143002234c406f806506690dde0b8850284c7098c179c06503d9080e0a1807905e60ddc12a80650406006c0f64377a59200446a2837702e21ac2179c0790286038c03282f3066b47ec1eb42f782da0322179c5dd064d080e07191e884030f7c1f38e9083bf02c405a84e88287050c03c81df002234c4070806507ae170c022833500f9050e0a1820105ee004469b807903be3a2c9648e4302c237dc12a92111d0e21241f180ab05e6080a17bc05d1b5e305473b420381c2095434f86a30f621e2c372870b23fa080c97a42f380ca372a100c1df028601e496492110402038412a80650c8e190c2e181ed003601f41d3875684070afc070816104aa09b417b420182c24b246fb80110c8a19246a28d2907ce15ec15f88a3076a1ec434f84cd0155077e0a1807904aa190c32283f50b7d050e03c92c9028639a471e82011ce615ec0ef42018bba399a0a1c0792592050c72182bf1d12379c32386490a0e3a1c60d84f51816132c601414380f2050c3f386c72592484447882f3040237cc06b83df04050bce746889b1c89080e283927d0c8a192433082011d2a391c15f857b034a228c93c82068403141c32386430936226c725885f1bb1050e363807904aa4b2490886b301c2177434e889d0402080c139822105e639640a180d71bb9050e055869f0f621b9435f8e5f0936050c72042f3a592080434e86c7077602ac34f87b10d7e0bca0a1c2bf23fa00340a142f39cfe1b1c964849b053a1692101d2c9040222742ee869d0776080a100c24905e6391c722849b0401227612a83dd24610eee28392c9113a3a341dd8e44913b4b2406b8dd9077637ca34ec5070c92390473f8e7b1bca0afc27a889c8bbb0fcc710420391e2038436392c92422177432385ed0c9202ac34f87b10dca170413685470d3a3a347228e1109360afc0d28c0d15960714101469d8bda17742a380ab0d461e2c385869f0f621b9434e87af0e56141c96486470c9219846a6849b197a2b2c6d48b089a9b09549648e47057e0bda65ec6470c92126c65e82bf034a080c0e28c0c997b191c6ec8e4909ea4c3c2b38cda8cc3191c3248dfd1c2e375415f849b0cc11ace0088d29057e1aca60ac17b249523f6048912691f30184024807c91ef036c0ca4377802234a427188f71a7d047635180aa822f0114030920e8137012489f40798c8a192404d80b70186055403c8dc31b8e36f4045805f049a48ec08e8dd12586368410d83e71b763534110803d06ea03446e44079813601e408b80111a62031405e83d306720e641bb48f1809245d203cc07925291f9e0088d451c9e34fa03cc09b02f605b43f3811700f223c244dc49b11ee226a03cc0c5016202f403c48f18a0e004432386431a8a138c69f8d391a3e217e32d84f519c101e603c801d06f91f9e91d809a8eaf142c26f46b38a0e0044323864909c634fc69c8d1f0cc313d460543bb857e1d5a08bce671cee17942f88117056d0cd61d283d2822f026c06291ef018602dc322864902da05ec19388f91c82087c070811681374b5c04d41178042006c03c409b822e026c08e81611ac61b1a04dc3351b86026c035433581361b1a0efc6470c8a4bec53c41178be2179415b811703be047442f87e7022e077c08e83bb11fa492c33086470c8a0cd473492fb1ce615ec53c4335a496047490882bf0d6630544788334982b0afc92586470c8a19241f3857b1146304424d83b51be61ec434f80ab01ae4932359c2bf2496191c32486b31441226e44d8e9491fb217c47e914d0be2179496c48fd9cce39dc323864309d223e615f86430c8a192447c857b184a196c73f48f99d2a126c44dc50711363a4208ed2ad02390eee0ef811710be1f9c08b81df24220eec9258e7703be484408b885f0776492c25f86611cce493415f923d07ba23e41da87b10d3e02ac06b8de491f30f740318df901ae02ac34f87b10d7e04f400180e92492366c6b8804d241d0eee1dd8e691d123a2c15f88f18cb6306a1ddc50707ba19841dd8e6d1c623a546f98e8d00be035c96883b48777191c322849b0776226c6ef8e7309ea15ec66e489b8c8e192415f88f7181613d46fc485f8022191c32286491a6234dc6a282bf0af6304427186b1a49634d20efd1ef03be1ac43f3c063024600648ea46b187e60c9e0088d3483bf0964031866100220c9c68e8dc91b72038406b81df1b460322193d1ef022e19841fa81df0d6221243f38df301ae0c9a424ce8701ae379a3f3c2bf0a0e1d5e24d88488d6339ac06b8dde899b004468f80d71a71045e0318661242200446948e431b7e388c02f87e71c960f9c08b885f0d62191c32186a30f161d5c92d80111a52390c72583e71b7e38f432d849b099a13ac8a0485f802234a47218e4b07ce388c02f80630cc2217c358c0ab0d62391242fce4b1c7a1a8c3c5875711e20f9c32d849b25b6133208bce430fce392c1f38e2300be36fc33092111bb2045c42f86470c8613a434f87b10d7e392c1f38e47093604fc0079304822f37647218e4b07ce388c02f8661022e217e05580d71c89045e08b88f08103012c04041178d3e1ec435f81171c79)) (q (ReplayFast.packedGroup 6 0x375630e86689ba3121c15d4dcd868a0d0c2fc46d18da2079a6e5c32f0cad37263c0874d0939371e89f816d0032048a6e2c5b70cd1370e12b80e3065209ca6e0c1a31b9e1b440f24dbf873a01f26dec0dd240936ee015810a9b730cac32b4da580660e146d24db7871e01cc3488731080536ce28d85449b6316c42c84daf896e1e4a6d6c25904e536ae1f191ba85ef018c17b4da9818606526d2c7bd00e5081e0718c14829f0afc124814f0dc6369400682069b4b0afc0b0813c982b0ca460a4da1847e195a6c1c17d1b05366e2d980c88d93062c04c86950d91363e65e83729b1b0fc41be4d8384ca451a6bbc3f106f535c628d85929adb1aac34b4d69867235961f8915e9ac71a5c04c4d5984ee0b02202c7310809355601781da9a9b0e5c8af4d458482195a6a1c6050cad34fe19c837c9a7b00840ea4d39835e077269bc0750da21a9a69ad26d00e934c61f98d2d8672457a694c3f30191349602780db0482028a691c66709cd347e8ac85389a3b150c1b94d198e8a1e1a68bc33906e5344e328871b063d32f619f833d0bf1306e1f183fe982b05bc0ca4c0b808e44f2601c79d0ec213e23e1c0ed2556048a3dfc0ed02451ef6344869501311abe1cd837a856b04ac35742ad855a17ac15a47bb87d24c321bac08506e91a1631d86848407017c10147b9811247f23dbc0d524451ed61f0930e8f6318ec92747af810a4a7a3d3c63b22391e7e2aa916c8157056405546e9810a1ba23cdc64124cd1e5e1c791608f2319248bb478f8c8e454a31bc6050c6d01d602d807480e3016c038407380b601ca03bc05b00ed160e31e85828b0318f42c0457f8c7a15fa2bec63d0af9129631f84a4894318fc250449d8c7e127229bc5ff0a6d14e62ff8538827b021c09e41e580be0792102c089040904fe043813e812f021404b43b981160ee20f5c05f03d5079e02f81e683d3017c0f4411f80ba047a08dc05d0235046602e8118876f022c1db4099810a0262146c60305190a2e301828a851f180c14744358c0210d221cc601087110de30084368867180421942898c060a22103c089040d188e2fe86228cbb18ec32e42c18c820b02251c63f0945127e31f849e858f190416342c58c820b12161c6410585189e2fe862688631804218465f8c76197a29dc5ff0a7514ce2ff85328a6b17fc29a42fd8c860bf23c6c063245d1e063d387968e871e9c3a1476b8f4e1daa3b1c7b70f351bb63db86ec8cef1e7c33b46cf8f3e1b3a355c79f0d551c963d78d648e3b1ebc392471b8e3a1c6a383c71d0e0d1bfe38e86fe8de71c7437946e18e3a1b823b0c7630ec11d463b187508e8b1d8c3a2473b8ec61cea3bdc7910f011dde3c887768edb1e443b647558f861d523b9c7c30ef51c463e18772897b1c4425e478b8e221e3a3bcc7110ef11d1e38887468e631c4439847238e221c8a3adc75b0f191b363c586cc8b3b1ec42ce46738f6219ca38fc7b10e3d19463df86508f3b1ef4328479b8f6a19423ccc7bb0ca11e4e3dc86508bb31e742ec47878f3617623c2c7990bb11d563c985d88b3b1e142ce467d8f0e167225ec7550979004e33e80128cef19dc00946738ce6004a353c05f0d4d1abe075805d0d5d2e66301929096c318fc8d749658c764a4a451c091230922760489180913702448c145478c0e151a2c7c6450b1d087e048821e842f024410b42198122086210dc0910435217e0489124843b024410e466f8c8619ba335c6430cd50b6e32482da8cd3190c334466d8c8619b2318c6050c6111163048444895f191c25745938c8a164a258c647096112ce32384b2895b191c256407f80c201fa051c08d0145048e03181228a9b181c2a645498c0e15222a5c6070a95112630484488887182422144478c12111a2c8c6450b21165632285948b1b19142c6407d80c201f2319c6050c6518d6302863485c3192417042dd8c920b7216cc64905b103f604780fc829b023c0a6414b811e052a0a8c08f02a112d632384b486f3019c1bc437b80ce0dea0a1c3b30285177604885dc80d705840354849868245523f3c04922651e26025913a8eaf00446a24729802234fa393c0111a791c2e0088d388e13004469b46f1802234a2372c0111a491b560088d228d8f004468f46c18022346235fc0111a2d1af60088d128d67004468e46b1802234c2351c0111a851a8629080308d3f1bec34ec7910de119860b881948be3058402f928689c71cac20043cf809a042a1ddc1710a02065a1bec06706f90cd6280817109cd0bf62d8866e85f71e243604203849a058415f91ed05fa1b543cf8708828701e42f885e5028647ac1e74153898a2d820a1c15302860f5c90c86a083db1c4439441538b4a050e324807904ae190c1928319016202f419a814300f2192412b8643064a0c640be801109c6191c3228a7882874b5c0a1414f8f5e1af20a1c64900f2095c3218325063202c40a18273017a47ec32988f10485050e0088d290af6050c6a240ab81ce049408c407980f24a341dd8079015600446988b9900ca45ca055c3bb00ca01e405580e1040502ae1dd8079002234dc0a98d4500224b24694857b07ce09248f58d1900ba347c0ad808b099a02ac34f87b10dca1c9c0f6814f044247dc10241ed8d461e2c38582490022347c0ad831b05f6196c69f817723e5054e12a8065011e191c32186450c92) (q (ReplayFast.packedGroup 6 0x210c43b88e703923b7e76f812f1fc54e969d293a711ca11e446253a788c6119c46453a58fc61f7422f87e0a72f030405e9396a747042c8c053a18e3e0d4a9cfc06721ed4e7603380611e354e6e43393852733030405e8635272f186427353959dfa04b47595391a71e4e44751806300c24e4e0928eb2a723018c9c780611da14e3e9c7812b02623dea9c7cf8f024e3f5a905c0671f21047e0f5920b023d3ade75b81251d514e3600f801502214e2e32386569d7704ac81c4ead80c6018475d8edb024a3ab29c4c84b030a20ea9c3c0bd015e065a9c2c06721714e0e30d8632a7031924738537f863a4df638d87cca6eb46fc145502d91921f740c288ae9eff04ac0988f7e90cf4dd431782b90fde219c40087d1030a205a433c0bd015e06748164857a6661f42427c84f10ae070c0e48866a6f7019403093799f323e2c0f98e9ea0af4b0c94c504f80ca018c187827d056d40b603280611dae40b40f9904e9dcb415c0f98ee4a6ef019c03180611fe23bdc0959032a6eb019c85a5373837a07242a688caa6e307bc794536f80ce01849b6cef726d707bc8305369802a00840ed4d198c2e34648dc53678ada076a9b2c06500c60c141565363820a484a6fcc6551bf14d861d3807ea6bf17cc2fb81baa6bb09f49adc2e505b54d660b98122a6af29a42308a7e9a6b068c12781e681b30ff469a872e808b011406c43a380960e8a9aac3f322bd4d4e06280b503394d4630e866aa5e705a412892f2a69f057c075811ea69b01740b392a0a697036c0515349869217e29a3c01b02154d1612381ea81b3036403e534386e2014c2a553418326141a99fc7990ef615f299ec77b0e9d4cee70583d6a6731dcc37a533782460ada911c2e324454cd6507892b020a296a999c7f9020a202a427d333109e070c44053338396071441b53318f461da4299532f8c920b8c32b532d8c1e1882995c04722654ca624291c8a3cb0d448f284350ba6175c29c92f70515479639c873d0eda1bfc8f2532786a24c962888532a64717242e592d0a6431874182866ca47705bc91d531f8c1a1882214c5d3085214e298ec3c907b14c6e25b84c309390da63b387730af90d661ac836900614c662cd81c50459455e30191568da31b4403a48a9812602442d0859111514c46049809126214c5e0e2853aa62b15cc3195247a48e13ea989c7870e7610c2988c5e70b254c3e270866ea61b167c32f530b8b3e0bac33553098f4646fc94c530785164c1637f87ad233d4c0604680170122009c0ed8242a5ff159489152fd8902110a97dc53525ef1db437d52f5a3162e628abd15717314bbe3038656a5db1e8c8df8b98a5d3144429a52e18126023c26984b0a5b711bc96cc40b08654b06049808f25814b5e204845d08654b4621992c985164b0e37f873ca583105425952b9802e009c0ea52b1811a02441214df99bf2090a957c7990eda14ca956c2432557005c01381da9cab39542bf52a98c821d8a953c093012236c294fc03300e64a243744e8b9d161e4a94ed1af08614a563b487630b9a14d2949c25b03620bca948c255250d4a3e2e385d308994a360db81b90bf14a1e0d482f29a9b0ce46a6528381c60cc4139527d849a05a491f44cf89e2133a93cc17505aa052a93bc6130cbd49d6071816f019149c607181710191499e1f9837aa4c3094c117925f8356085a92dc7150e2e46fc3d29110a2b715648ad47c18f821e8292cd1210c4549562888538a49f3d2c0978f32a49b4a9c24f524b80a60442924c25704e5491e3b0879ca48315ec2d5523b81220974064523781ce03ac79a46738ce61a2291ac54303b548c6914813ca45f015c018522b8afe0bac0fe82d8a44b462c38b522385fe09f416c4e2385d6388a90cc50f0a69484e2048457086548463888766a41f1d843e5520d8e6e1f1a904c5650c410456077814a821f045400c810ea3fb0bac4b251fb86c211228fbc5f30a8947ce20a91c8a3df105422151ed8ada18c28f4c76b0efd479614691e38baa14e28eac6310bce151a8e9c56d1c8d46be39d879ca30b130c8c1c4b709f5460620a8444a2ef165c7185173899612928b6c415088d0b1617682c4a2c3191432b51558ade15128a9c415229b0dac22345818f321dec2c046eb8ee61baa8a3c36b0a954506382918b253144fe10782dea277146c2c6513185d60b6a893c3c9095944963ae84f8a23b147c0184e958cba3a462cf85c29d1b130c2504e8b8e6e10ca744c60d233d3a1e12e83189d0b061427f4e7f869614ca73dc51f0a3a00c273bc415095935761338d5c9ce30b9432b4e178972385a736c5b9019139ae379822a9cd30b2c32b4e6588b638b272ac77b0f31393e175831e9c97083c2c74e498ca217148cf4e478a36151a722d2b50c41390e10782d89c830c0471ec5b10cd50b1e13b82c69c7712148c84e3583560862718c08b01123872717c7a50efd38b695a919e9c572d84714ce210e99388e0c083329c431e948cf4e1d8a22160270bc40b0945384600c81d49c1b0ce41ca915e8f0b1ddc3c24e0ba4c649aa702c05303b537f601d805d019e025c0558693a3fe1a4a6fcc60703b537de0b980f5029512a625480fc9be703846f8c04b226137ae2fc81af006214740ee4de782ca04626f2c0ef02d6052a6efc44b023d1a8629186a09bbb00b41be4dd98a4a17e26ebc0e30329) (ReplayFast.packedGroup 6 0x1c668e8059081e018c0338ff1024e039c0388d6d1eba140485c816727313d7668e80711eba02f4057832903353d7603180650559378e17582ac9adb016403393b51a3b34740384d639ac60e141c590f89ac743741c890e29a7b08ec69e4d1d86623f0a038c059081e019c83b903300e2019c6f18061064e35b2038c067006a3d740668d6300ce3d7406680631fb2039c032902b02024e5c01a837f24da1aac0388dcf021207cc8108421209234748208385208941de02c840f02621f4269ec0151a79416606780989f8702f4699c0af032901660308067081e018c75a8ef700b2049476a806100ce34cc19380bd015e3df67be865680b301840338ef7017a02bc02c8fc31efb0cb40ca405980c2019c78b8f7d09d6103c76a80d700b13f0e03080671a660c9c32b405980c2019c0318eb502b201640c586cb245a02aa3ebc03b019e1f5a7becf7d081d3ef62a28fab8be6111a7bec06100ce018c75a837f274a3c6424884fd1e2e3df49c38ed49efb049427a87e2881f3df4207920b00c241dc7544f9182163e427becf7d070a019c9058fc49efb103c033920b1f7935b605f80af1b723684139440f881e019c6b68fc51efa13ac27a93871f213df603380611d4e0e447e58fab00c63df40b383e101aa01647e1938c9f9b068c0f24fab80ca019c7d5824f0b823f327e1c067010a022c7a283d11f8535b66b690588d071a0c3134ef38256034c77953bb8dfe0a3a9dcc611233d3bce0758ef2a76f188c8e0828aa0b3482c03390591f8e0e3c7e253b5a16e0e3c85a5289a512373a9d9d3b321be0e4c87153b387120e2c87f53b18b36072c14793afa5ee14ea91cc247247137060f78dc0a75b1f0462453ab8c3218c29c6c72509c54c16060806500c2008c94b814382861c22827c61d209d4b6625c92d8881f482c207528fa60a4a626b6c441271919ce339838f072243fa339d0f5072643e2207c40f00ce01847538d6d2755103e03380611d4e3f141c8838f070a035483b837f00c2019c75380631efa3f247e385011f2204ac7e58fb10c5e01947d587e9091e1f3c02c836b0fc21f9430886210f461e843b4873f251e113429b840f082200dc0d186731b9d4eae3f1806f10954ea631087550f414e9e34186209adb13ac6b6539f8a22165c29a4edf8cae0cac15d4d6d9ada3b7a9cdc50f0a654dce126868e9dbf13f49b98edf00ce43d29b7d1bf051d347601180151a393bce01980990d2e48b408c4edf9dbe4dbc1c28391071e0dfc27e80c1017a019c03184911de63fec7e384e1024e46043f487e10fbe189c25d868322f13b7e05e80af032e3b7a9ccd1ff02313b7e080936f07220e3c1bf84fd09223b7c3f487e10c22189c3d187a1237e1cfc3ec828b0bae11329cbc06700c63f640938f90a723183432e5385879216329b7c4fd26de4dce23b845f11d54dbe03380611ada3c629b4c6670b854c2617691c2a417007c00a810aa35346fc144502d83922e627f7d3090c4d35b61bf84fd0921210e05e80af033a40ba3ebc0991ada042227ec0bd015e210c7f784fd033a18bc033806521124ddc3eb856d26d24dba7f1cfe71ded20fe3b4874089fb02f47f780af0fa2067442184fd1fc640b40958127107e1214457886f2416110441e9373051e46fc38a8320907f40b43e891a91fc6049c09580bd1fde02bc0ce884308aa019c030801f002a122c1d6834b270a4e44088937b107d4e46204843527131cd43ae9366a70b007c00a811126f6212a9b3c4bb09f546a67f187d1205a049c09584fd108611540338061118a239424283ad11ae0d2c25d84fb235210e2816cfe309fa02f47f780af0fa20674421806700c63f640328063003e00548168131090a04447c28f7903e64e227f1c4fd017a3fbc05787d1033a210c0318061003e00549b38eb1205a12140888fe2a6cf02f47f780af033a4e5c27e8fef0fa2210c0338061003e00548168125090a044475344fd9fde1f4427e80bd015e06740339391270a4e249b39396a70b02f4057819d00de4e5c0c2938512054e5e03380611da94e16033806127094e460338061107622e403793858ac23c729b3c39120914d9630c8632a66700e403983550e3e1a2298bc59b262d47b620491b8a0ef019c82c83851f79416603380611d4d40be031806127213fbe42188e70c5e4d9406080bd09ce4e127f3c38521553f8e9998e9c91cf186c15c863290cf041421c484390ce3bcc9cc9397108618c447383250b824672473c0bd015e019c0328015004206747f18edf2132239c3eb4fe380ce018478c4ef380ce43f276fc06700c63fec0959046938f102421848e78ada07bc0ed9070916f21b40e488b690cf019c03093a50ae60eba41bd2f7051113f69cf886709fa239c41b4843818202f42734837a72e018479287d7002a008441b81ef0c624d9c83b4837a3da3b7a27ed39f272e219c8f68fe3017a02bc0ce939f272e219c03080150042076c42188e71de63c94032806303de212c41d8837271213f47ee875d0eca049c8df871b05160c7c13a89c69de7018c0308fe71dce04ac81148e7a72e46449d24843802a00840ed8ef311ce210c231884b10fe072447f4ef380ca018c0308ef31fde04ac8174fe385724e6a76fc7d90fae019400a802103b61f940e4905891cf019403180611dbd210e00a802103b6019403180610fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x97410f802f24d603141368dd48b030fbc12f947282270efc5c6858100d7094ca1a856f280e181c12d91710442087c00d802b005e06e40d5811324d6152c05a80c507de0f4403e823104da195c18c86bf0e161d5c91e86d90d621af4035803b06e950d6a1a821f018e49ac1a4833b0a89501e3219406a86b06e40d585468b0307f41d985810c0250d2a39c21f005e49aa714c60d08da38a4a175429a8521f1aa38c45b08e231a28d2d1a50cbd51be2aa931ea8db0ac4a35c17301ea0532a34c46d1c594fd68cf87a3237e1cd49fa54678bae10caa0dc63b283551963d18622a8c73434674863b28b551863d98749093a517e2658cc4a8bb46bc21b545ba25650ba99ed33d285d51663178ed0a8af1dfca25d18b051d511626184c519194ff60828932a4c711bc9fe43bf971a0efc9315443a6de1e8aa17c40b26354666205931b0c1a510a3cbc4c521f90efe1f783bf018a02d4060826d05ca1924a29879717730654283479784660f6c32482e51a8609b40fe83b328ae2ee4a2292ef233119ce3398796a333180c1a5944b27ee296c53f828523324d6c1758a8f151a1834236942f0639466609d919908ae11b4667519994ea102c8cc8e16a89728e451f8a4113a2165c288860d0769511632482e525de19241728d4314be2a0c51e8285288a4d6c175831d0e262a6488c896514d9511609d919795322a5c3069444977319241728d4303fa4bbc5dc82eb141a285c5058a15141e512c4e64bb997720a149ad813b141a221450b8a0b142a283c4e691971c2d46668cc8430a8af08cc1ed820b012600c41b783650c920b946a194558aea170aa29d43f1b895146082891ea89f130c9d651978c1a465aa26c1c91515510632483132881512e26185652759498e5c6926b0466498a1dac5650769511654b8a8b13c21594a225197a32e4822a24c61b0bf1511e00e81daa88b29e454b8e172887465c31154418cda50fe2ed8656a86b50d450942c7858e468c5cc5423a84650e2a1ec7c1233d50ee2b68546a87314542d08582a86f18445e45435a7ee283a5c6cb8d095e17843239404a8670d941ed54318dfe0a2aa17ce210e2d50b60e9854aa85715bc1b183aca8531e946245427a3160a2aa12c1470329508e3c0877ea84317f43008bbaa83f1554311541d82d60322a0dc7630f463122a0cc1051251505e31d87630f464c7aa0ac05910dd38be717932ca82711b422b88eaa8230164402540f88725036961828e97732ed45dc94098bfe4fda9fcc8571fa92e369fc94091719502e0c2891a84b706c412d821ea81302cc058821f0056052aa03c607280b08c432b54038c3219b2a00c0ef02254ffe235846d08ae31aa9fec46b08ae26025c6c3c127f2191c1188b8ca7f706ac0ed4b8d8126195c12985db0bc62e346fb821f03620ada9fcc3c10c8e024c17282d705aa195c9fc826f24f14fe62ed806300ca0ada93cc209028e03225c6c25d24f205d400f80c88b032ed45dc8b8d0bfe16029fbc63d0b03165c2c04fd59f2a3f3c27a8fd4a7eb10cc2eb828a8b0314442c053f38c764fc63068e2ca56b4ad43134b8d8c8218f45c653ed88d611b45d549678c7618f45f3488588da11bc4b348819102165c44240d981aa036288dc55722351b2606786c8a7bf037c03f527d80be49f2267c3e1099d36761248d9ca78f0fcc6ee536389764d8a96dc4b925b54c9e2cb93269153167c4544ddf82ce377a9dac0d1013149d612b9274a2e710348b94e8d896e3a326d2c0d11b491ee612487b88f6b035c3da47af80661eba3d3c5fd0f4d076602b81d8a6b30f7c9e344e582ee13927f3c1771fcd495606e93b4a0b300ec82c52538b2e4952909c0f526b11e4625d92128157017405546e9819a1ba23c7c2e30f210046008878e9203021c32286470116494a451c6470c920544016864523e20314935817500f112a60bb84a88b0f161c451485f84b6217a432d3ed010a0224432890127be241a718c0850112209c3fb8e3110394fbe19d8446a7db21940e58900a7d712bc2fb916aa7d3021c04482c6a7cf0fd49f2c25f01914f8e1f88e0ca7c3072c1154e6b8902140a718ce31039639ac3c153df84561bac71853dd84fa0aba9edc10525ad20d60e48834a7b3120c31a53d78ed614d29eac30526a14f4e2ad81c50b3648629e8c7690db94f3e015801903b54f360959372a79717dc1595345a40e01ca3cfc1a7268919ce339879e8f2f19cc79487971e5907661178543035607629e4c415095d04560bb811486eb03441f18374a78f0cdc1db489d836222729e2c16d11ed010e02183830a5e0d526eacdd5063113961f684ab09c94f0e29083c70b194f069e093c313ce07244fb53c38386071450753c1939627740e589cca77f179c2ef85ed0be606cc9dec25505e54ed611993a580a2028a9ccc45d08c611a46535397a2ca06529c3c0e126c14cc603f9133016a48d600e915ea237183c28793310c451b3e36788d908c2235a367c46d08b623920e7c6970d9e073a83bc4b9081610c2815c65d2236467a364c03b0d913fc68bf848e9fcf12ac0a64f5d83aa152a6b6c41f0bf1347627e87e8881f1d8438c40718bd217dc15b405980ce016468e80711fce42d2038c05900ce347403890bb072242d2038c40f00c6019c68e8ff100b2049c0329089002a008485a80d500e21a1c6e7923520c1) (ReplayFast.packedGroup 6 0x51be0bf8770a8d33d74508529d8c024a728d1cf5d15111fd632489fd293a27aa3c1c649142a527450145c9947252a45464539833e1724545860114262a0c54c89fb097618ec0e5859b0a7219441a586f307b6025411645c9885e067c2e483b30f061fd48d184bb0396506414794bd0df54c9e28885970aaa14d454091e38ece1dcc7ae51a38396165c31e86012989206e08289208feb18044ff89f509764cfc2d089f88f07165c31e8601142a283425d933f0f32167c3b691ab140a4c9c2b389cc8b93180453f89f70976166450793c103ae4cd4a5a442f833e51bc3c187f50a06115454c89fb151618ec30681cb0b3617248cf87a30ed246fc1478289085e478a3faca8b15062a644fd84bb08da18ec2cd85c88f0751bc1e0819f01261e0c8d185030a0e115440d85110b2e024c1d987f5039652fc3b387730afa167ca6185c28feb1fd4a5689ea9037141c51c881b2959468e3c1946f033e51a430083b32346072ca6384bb146e5064a5854c78b2e18f4a62c799297b1db4a5f51a38c0227ac4fa92230976468a3c1d46f033e0ecca5e85030a0e11540c094c10b2e14443c194c38a22165c2aa8627296f1e8c3b494b6a9832a3c963c60d258d52f6a3494bd08b611b453354bd8b2e18f42e484bb150e27d430681cb233e1e8c3b491bf24a610bc14754698c7a180453f8a8f13ee12eca34546fa8de284aa5bd3c10a6951be0cf83b3141e279ca5e850308aa51bca5b94be8f07170c2cf8782a97f14442cb92530a6a0d2c2aa83db0b8602542cf857d0dd608b2a37c5110b2e1d9c3b687730f5215f42cf85c328de285aa5ec601142e283425d933f2977168450854b989762832a5bc1c5139952d614786ff0ca2043c6bf54b3a8ce0a32a58d22303fa515c70e54afa5924f6aa56c191231152ae2cb879323161e9439b828f0516175c2e584370a5e188aa54c605265d529e2b19326a8d318342cc9468a94b186433443698b3e0da2a51c487232151f6307947c8f071e0c2be541fa83e170a29cc6010f261dac29c850f152152863008a95150e183ca345349868e4d229ddd3bb0ca1527e2b685c2a93b0b8c6a1542588b611b46604209805e007410453eb818e49e605a82729ebb14542d0857c9103155498685c2902f0b8c13e82ff05b5202e27a8cf084130d2419d8f5c833f0f0403582e50126067c9f5814704da08244058d5c841312ec0498881102e35720cfc3c10126082413792791016067a93cc26d00d612ec04982e504de0f0493c8507223e509425752798412205c0cfc0c924f20c340cf549b8aae4cb29fad32327e9526622d8bc0a92f15542e145c98c0219443ce87631c5a1bfc39d87a30b9218343139111086214bc547549586921492a49c2eb06391e0e0bf8782a9231834a34548f883a0524257548b83924862a3ec5570c45514e37e86ff0e7619442e78436a88b0c3ca09c61d0cd94fe63018e2ca71313149c48790a35f46bc21c47b1898a491a0cfc4af0bee4d6a035c5fb00d6067c13682e50f62141c9c093f90bc60b7ca3e8194a803165c3b153f982d605bc16e5197861a0b623d8c7b105ca01ac64d8175232d326e1728c9b05b11ec6172806b0f62465e8b58c9b8bc64e023d8c64905ca350c035819f04da04ec0a6802d050a49ac16c945305d6465c5038a5f27f2326c6518ca71952323c2cb84cb0f614fe630193f92802165c52d540194c651143d853f9994232dc6578c97098618549fc5197876618048cb863d2802443c18e85970e2a29d43a58e16a80318f43008a390b2e1e743a88e1714694fe62cb8684833f067c2fdc6072701067e03582e527d6051c1e0819f1016024c6ae419f812601ac1e082e527d6051c13688810bf619246a1948b002a500441288172826067c0338061002a008430193f90912076c12183d1075a155440d87ef0392523631e85110b2e34ce8ac85349103141c6998d5c8bf7281c049806b07820b949f581470bf621fc6ae45fb8c920b946a194210bf6259ca45888b1102221ca0993f0a91701ac172809307824faca20c1471ab917ee17283c101260ecca2093810bb619a42cf8d5d0bf6209440d933f8c7a14442cb933ea9134fa43ff547d816251f2a43c7a30e964432a42c5690aba2c62a41c609270147068e08626a90318542658684a41f483c27c53ef812600c408593eea8ff117c66a4237846e0f6aa3ec14d016a00b49354cbb898a32eaa3dc14d018a49aa710c7050c1a3882a3cc2e71a8551de223947581de042aa39c5fd0bfe2f7aa1ac361284603bc2234e718c8e182473848d180b22342457c059115d233e02c88cea8470d840858446a80f0db41ed53f782ea0c62207c40f064144963a59124877f0404145402380460efa963d2c7233d48f62308c90a34707f49fb4625820a189270ec5971c39465615d8dfe971b00b400e8110877f03049354113869249aa035cb8d077e01ac08946d98c7a1454307879528c91ac68d18d5880d7180c0fe83b300d61b649fb8a5b00d61ac436c83b303fa180c9fb8a7508162a3c5128277151218f428a861328451b6652f806b0d6229e40fe86d915162a5c54c8a29232a155c548519584da28f46eac2ed189246546ac46d9881618fc30186d90aaa15cc4f08a4f15162a645148a9103920d4413b850f0c26480c29b46d98b02170a35fd29923823122358c5810cde)) (q (ReplayFast.packedGroup 6 0x38bc0cf8ca900d548f68bd931ea3f315f48fc93909953165c301863d076632a46508ca7096e1e743a8910d192d482613e82e09953295c1d98ca922b312dc52c4ca98b2e180c31e933f0f261e948ac8ca9293a31228acc6030f261e942cf91592333525c62451598c061e743a8910d193144ae2cb9259264944a62308c9280d7067c2118e2f0c7a32746588caf194612dc894859900d62d6a894c60d247a4fe271bc5fb298938be2118a069a1b165c7ae85571c5d341e7ae91f9161133b62cd8762884751142114a9f8396072454f4ce3a4d60cec01180930cde0c441898e369703521c310467fa2b24c92211c19f19c619fc211819f19da2e0403591289703067c21183b317022a6431d8ced0c022a0c53c89fb151650bc2cd912a8cff19fc0cf8ce3970248225f3c10508652e060cf842314f212e4035467f8846067c1d992ff0cfe082493583ef0b862a0c53c8a99152e15548cc467f99da0ecc33f8b8117ce2dfc6828cfb0b364c9a5f3c40b0c7618047148cf116e6166ca304b818c7633b43008b6d19c633a466e859b292119fe6838ced0c0233ac5f38b811a1a33f431f859b039611b433f533d8dfe5372993c6011c52518a676c4b90976337236bc46b06a210c2211c423033e33b489486d724134d04a655129841249ac1f7949e8daf0ecc894859724124cf499386d70b854c9e28885970c0215549e093270a6a12ec3b394d528494cf630094d727e21554748933ea413283450b8a0b267a51a2894c63d0c0229fc5478a7513ee12eca684ced88462b5e30293808847067c21186070bf633b2211c19f08462b5c90485070a06531c22a83ef0b8644a4a2d84b914f615540c0931f0f5a1c6c19093411469516e2aa860128b627f4a678a8ca8b715540c08601263e1eb438d8321268227aca678a38a84b27cca678a74a25344a42aa860127e32a3ca6789fea4132b5c211819f0a061154a2d8a15142e0da431e860127e12b5e211819f07665094a5585070a06060422a8ad70b3e01ac32784b914ea29ec288860d0afa1dfc3d2920913b12b5e22a819f04da170c2aa806b0c9e12e456b8ce5188a2c3428881c9064214d438bc76b0e2d2b5e98f87a30f5a1da438d832118822b5c28881c90a6952ae0cf806b28b712e45055425833e01ac894c4b914f9108e0cf84230c0e4bfc676d32f298933862cc879c96131684309865c8f03132c66046c3838a448a211d2ff033e0ecc3618ce1084612e431e86010f02534c2cb87b30e9250bc5424781881612e431e86010c1a38a43c085970a2252ac3c98dad225210b43b5945a8f032dc42cc94251b59108e211864f0976337c5b48cdb0c1a072c2888b08884729ec31e86010c1a33b42cb851129561e4c6d684230ed61e04216945b850e494a676cb6b19b616642368dac99c3536467083690c7a1804676945b17ad33b67148a0c99c353641b4863d0c022f2ca488bd08d870ecc50b8ce11536102ca6b863d0c020af45478597267e5024a5587930f66092c08187a50e92127470b83e902c604f4361875b28fa16b2670d4d70c7a18046708ced19ce2dbc2368597039619faa6ec5cb0511536e25c84bb14e54bfe0cf94db00d612e45394b09a5fe2c22a6dc4bb00d5536625c84bb1795535e25c84bb19c14fd608293f4a9ab1d24a17534185c6024c9a0932f0a0e031c06285e30652463c16c814d00560862a63d26b298e382aa69c63d0c0233cc5bd8ce529a31664a2d54cba7d6532aa67c1cb291952ae31e8601295553362cc8b42a68349ac00e8e0b2682028aa65d26b1c16531c28346d7a5961b5aa64c3ef0b85531e00e934aa98b0824a61d3eb24d52bd60e18af4a97f4b2421c54bda9421e72556c1c9155952b6262865c833f51140cf528b891e140a8f1c55d08ca478c8cf47118e221e828f1c7a916671ddc2a845398c1e4a2a217c6490cde19a42f485db1cd212ba1b4c5970b322cca0cfd48f033e024c21783690c0e14e49978a4314c627bc52f8a310b3252b453091e314b2140c283845503024b1aa56c3c12959478e1d9860d08ee467c3d1877d1eba29721b4c42f033e0ecc5038a6313de297c52d859903960da428885550a6a478c52e511d8a9a151c1b7911c86d31444a5f83690b8552d697b828ea93b15945794dad8c7618349fc442f833e10bc049948f0a72181c9978dad085e0f04a4e94ada5ca527aa50c7450c2a52b2a4ed49d033e10bc049948f0a720ecca5094b50c9e12ec5248a85150611c4306919f0f461df47ae8a80a96b52f4a5a847108da2922a5ec63b0c020ecc54b89fd0b321e643bd8f5d152552d6306919f0f421cfc31d93f9296a166454194ad14d952d6306919f0f421cfc4fa89f1295b1024262844ca94327fc5438a9b153212ec31e8599294152760cf842f0126523c29c8607265e259c50b949d1b5b140c28380e31b5952760cf89e71426166430083b3141a12ec3cc877b28d114e632485389b5b123c6d6949e8feb15b430d8783891618c22e4c45b08e2318a29cc3630ade0f6c2a292450bea50ac033860706c615bc1ed85450a9a17cc2f3804f1bd510be1e083c5033e192421785390a06141ca5a85c90f061fd40e594ad152e527451e54ad8b36024c1d98511297e1d9c3b887730de615f42cf85c3045a02541ed83a106e60054a568a411eba28eaa5ac31b0a0e52c60718da904e5) (q (ReplayFast.packedGroup 6 0x51da1dac06b085e0ed46718d06999f130c58443b580d618249c083b5199e2f5c217863d166e16640358ce317a212dc1d994c528e61ecc3a4910d178d333e03583b5085e333ca418ce324f2105ca61527999f2180c2cb863d0f261dac93c834b24a64b1e0e581c9155549e62238dbd07b5478e06e80a2999f01aca418ccea333132c2618cc699f32a1425b8a7a999f01ac6718603076a10bc31e83b3298a33946798b7b096e16643d98749221a333a1dac3b50bfa10bc31e806b0c120ecc6718d0719f24e04a628e7106d21d8c3d987a30e92466499f859f0cd2182ca0f4cf980d6520c67c51a3a2d60b6c12e821899f30ecc0358ce3076a10bc6838e710c7a53141b491a3281207f42fe933f0a22478c20b8cf924d60c2c93c51e38b3e17f473887930ed6478c22a84430696525c29951e39ce217f4716860d286d468e2fe8e710f661d248cccbcd17aa44345e14e71941a12dc50543b580d60ed4671c609265d14e62fe8e2c876b10bc03586091a0e39c42cb8511076a4e046719199096e27cc29c8a76a33327d45408539839614e21dace71085e0ed2402c56308ee201429a511183962a921dac06b290601ac68383b50c7a165c2fe87930f4a462c1d9933f0b3e149c88891991c5f38bc54343b58a22165c898860d076a468c8e2c4b713b1468e1da89daa2632a1c25b8a7c9ce301ac2178d07288a39c2683c6091a0d39c6217806b0c124e0473894c525fe2a3c9ab8dac9ce301aca4194c51c8b29d425b8a7e9c6f17f47224d07a702532a671c5fd07664cfc2cf93eb19c533e62fb8417083251ec17048618bea0b623afc75f233d10be0358609265e10ba402d1210c4110be4028a1500d610542579259078220144308093085e2344a20442f99f2180c31e83b313fa2a4c2cc85150f661dcc7ae857d085e2a6a67cc415095e0f040498cf91056510267cca3f082a0dac2238101076633e4a228a930c9e2a6c8e28d070e2a13bc1904cf986d6105422391a30c9e04041d98b751ce2515c67c85150afa10bc71b4e7183862c5a402c86100d610542578093076639c41e09131100a0dac20a84470202110c22a864f095e18249638e69238a1e8c8cf860d10c947168df877d051e47147ae89f90386277a8e2c9ff03862792402c415100a5102898c41506d6110c22a84af24b2193c1d98a051422471428a87a30efa3d749f88a16885f167c2174e7190c218f4738806b082a0dac2238101088611542fe913127f21e4c2e59426a26301ac1b584150886115425792590bfa1e4c3d28a05238a2842738c59900d61054257925910c20dac22381010886115430491311ce24b1c73489f913da27fc28a860f0b42478c4f84e698c9239a433652c78bce182c8a3919f037a510a8d1c507250a0f6a898c59913ce01ac20a84af24b20f040a38093282a3572432c60f1529218603584151ce2218450a8a8d13fa072c4328415095e051c97d8415095e49642484865888646041a5810126812186738806b082a12bc1d992c70c9e4c9c92c8861147227ac51785110396158c29a87670eda1dcc3d4857d0b3e10bc6248a4090c339c496393270c9e01ac7188415095e051c92c82bd0766219489887a310c2468ca1ac47708f624828d1d47d0c4e158c52651318a2210543b491bf0efa44c470e857d0382072c0e6824b0fe627b46ba85630dce4c941a5834f088e19dc080827b0515219620a84af24b2292c4328a7f0a0e140c0c08455298229a421786111512167c5a8c51523c5219620a84af24b2292c23b8865238a2a22432c64f0f464f043be91bf07660a242ea857d0b3e10bc8d18a8e90c321942818e71258e4c9c035841507660af425781470c9e49644328443069646040809341039621845a88c7788ca2d8a432c45525f621864328861039644c43d186272936158c63b5131882a44c2430c511082a21845a885630c4e1e8c3b491bf0efa14d42998e1d0afa07040e6834b069e092c2238d7502021b9c145827b0ced50960e18b10a68352d492951318ed246fc9299131051d4c9e327806b082a12bc92c8a0f140a14442b193f1142e509499384772681509620a84af24b22814507851127e2285c2b1845526814fc62178a110b3e183c8f18a08a683283c288864f296e4c7a993c06b082a12bc92c8503082a110c1a5851107662e942b193250ece1db43b987a90afa167c2178bd9263e11945e052fb9bae141a963ce71258e01ac97f8415095e49642fe863d0f26462c3d2876b25f6444422a844306964f0492952fb94964bec22a84770a0629fa97fc5970b3227da921c59729994446a3e924322214bee9fc91110c1e490a963ce7107660da4508863d0bfa1ecc3b98f5d288a285a92cc361286a4566223804d07b544c61a58101088d44a697d828e900b005402c9435100939c6738806a9c6f33fc7ae8cf89c5f11845384d0d882a108e02b8053088d067e8e1813b226101ae2118a5f00d652a4686806b033e4fac935834706923292686cad700d53296302864904fa5122035c06b033e09b41348ca4995316643b14ca5a446205c10c802b005e51ea57ac1cb15e901aea22806a9873456452b46818d02188a035c19f1c6e01aa61bd129194901ae21183b300d632a47178c39186e140c22a8d0d186538be2118a6100d6141c281818108aa4b1c2118a629953108c52d406b8846) (ReplayFast.packedGroup 6 0x308c2d08c20aa2f242c47d84c111dd2ace2ae8ab2aa2b12fca1454d785da0b02a4ed4d7135a132c4d15263a4c652724d9c9b32a2713044d5551180aa0442a87c61b2a1503c607880f30bf1543607c82b69bd704146f5550b85020abaa84c17709cd541e5cc82ed0d615416425855f1205540e45e95019076157c45c54ffa5da3122a7bc063017a0c64156544185765102432c62318922192a14d4292721264e4c9845b08ea2682548c105152110ae30685ff225610aca0d5129839644a264ac3f1075d323664a845b08ea269a4c9c99308d232324cec99d29ee11cc22e8c6a9c17382c1eb54fd9912119466b54fb88e211f44c84b4da9f62d3423e894ca9f71194234894896ab2d5422d847512992d565aa84691295325664a8469133553e6a7c847108b62d32a7ccb5508ca2d2aa38d47118b6119464a499d992e26742338c5ca9ef263422c89a8a75f4ebc144442f839610baa7ac2f507554e361ef938c910314442be46218c1a1e8c3e288810c4132d631d863d196953ce1c88d20a9e3186ca514e2d8c2a38b432e54d3a9a608b2705c3ed1c15197e9be865ea9df168c396524d8c2a132c206924d0cb953b618885b90cd553ae26b866e8e1b03a438642cb859614d2a74c36107a52d8e2658b62833f132c0cf54e786b6111a716d29b089d127e2ff8e2c833f1e8c3d0874b2232067c24f543d8c1a50f2890c597224138ae2308e2aa9cb118423d89a0a9c71bb438a4b7f8b36165c5bf4e2d839638b2974c59b0b2e2d72890c62122424ba2a70c0952631537e18f8bdd222d532e20694cb093d537630a840d099649348d354d9a80653342704aad83962ab2888c1c922212ab65568b38a8cf11bc082879323421cdca3341538986054aa6bc4c3098a2682a6ac5110afd4bee0e592fb045519fe31e867ea9a71bcc3b84937838a24daa68c83725d1533e912828aa99b46741fa9402a997209422754c787da13829a4c3ef269249aa694c0671a51393e0c28e4ea98b12fc7279402a98723c41d654c19b9a0df2a46c5ff29194b2608292c8a96f013408854ab8a8a015c0ea53ef8c924fbaa4ed49d18a6118c4bf4c63a956318c22e898499c318f46704e2b8c2238aa987c0c704be4c3aa5ac12509f54fce2fe93f29d2b1d8c3e28e9482ff06140bf8650a95f0ecc1a583d2a957116423989a2a93b117c23c89909d2b18542628e94a5b7041496492daa92b0d642a25491913a523e14b82d8a90f507c259547f8c26319aa3dc02b005e107aa3bc105295d51ce05a84e6a8d31d8c3e2865ca31f0c048c753a78c224e9c8bc54638f521ddc2a95461820a4b6a6bac5b70b851b9e0d286770dce35d2a2dc1ab27e14fd623a93f49ccb18447325457897e19b28cfc185064145ee8bd919ea4f304144c64e498c7a49e2716ce490dfe0a242e885cb1c592bde57b855d0abe2b8257bcc590ad22bdaa25c63f0c7a327aa24c68308694fb69f68bab17ae11ac5dd53eda8924fb423b8b9ea8932e942388bb2a7ff0f041e947dd80b21f72653d40905b117262e493ff286a26749cc8c968b93329c2e49448994f323c653846518a9449625b9124a89331ec22c8cc6a88704147da544182460ab2892cb6109824492a13c3ed07de5292a0fc3ed09cd2576a0f895d08c62e82a0fc47908be25825e9d41f17a613045e4541f898a130c5df541588f611844b052b58bfa4ad286cc2db05ba0244a04503d811e024416e503ba07611a423e8c62a077261423289a289e713cc86c84f7207913ce27984f12075502614182850061463e16e82db012217ac8c751a18c064682724c7ad1c914fc61298218a31f0c048c782dd04be19aa9f7c2d90b0f161c2fc53a3860219b2983c60d260d48ae28a85a1245649da1dfc4070bae0efa9c4c61108ca4fe29bfc5e9087618c29a0d37f0cbd4cde17f827d266d4cfe0e18288877f0efc2235327835e075297dd44b0ddd49e631d863f19d5496613e830f05b5491613e830f05b1456e26284f89bd7115c9c44dada48a0eb2684d1bf0e81341e22688258e861d32402c2a505c110be62483b5a2461e8c2ea91a88597172c41b406ba886189a011c06b0596008a167ccc508d226e2165c06b19c601ac1658415095e051c97d42cb876a284c402806b082a12bc3248d430596500c16783b519c618249c0842f291e024c4128a8315322a2c4fd8a3d039634246838a6d033224bc08084c5030a111c812903906da18b46f54d09a652293c4248a6d03ae117c8384d07947a2a0c5368199125e13140c28f97204a34340854a9183920a3a402d4451009233e97b9218900b0ed40358415095e496446783c1291e024c6838a8315225104509834b15322014684947f190d3426230847718d1201631d88051b5a34145bf8c871a12166c0e5915a9b5b36b4734ca8b0b3627ea548c06b291e10545484d07882a0dac548c447079e0f6a402c64f15222a2c4fd8a97149e143c30981cb100932ee2418502876b01ac1da80228c53130c65d402380461824683926b005e00b400e834727dd0ed61da806b0c12105425786290c3239a2683d32f27024faa314c06b076a10542578d0706da0f04a47927925ca18a49d152e5a5ca170a93cc06b076a1054324948f095e182432b82cf085e0b2c0a385f9292a06d499b5159839607245534d07882a4564a3b442f882a15b41b5854d1a1a)))) (q (q (ReplayFast.packedGroup 6 0x9d49ce8ffd089a059420890f701aa1f3c093828a8f9f1f3c90b485381a602ac01a93448fc31fac3cb84550d9e21dc42981010fc223bc30680bd00ca007c9479337112d1f86477868108aa019403188b30fc24c1c74482750f5a0adc38d8e4e90a71e5c3f580c1017a139c44380bd015e214c3f0488780b2231430f88e3091a1054484482b803e005424281108fd7203c34087eb110e222c26284fc8fd7482c3f58797018202f42738681015e20ac45a8853832e018c75688531f2e04ac7c14853824e04c47ef482b817a1a0405784fd098a20ac0ce88c110860614317805910a623649bd8485020a2382415c0bd015e0ae448147eb91ca1a023cbc0c1017a139c367868100c6018490587970fd620ac47588e58fd2239427e48eb88c65572415c63511d51fae03180610fd61f8423d955c8fd7018c03084612aba23948634797818202f4273868100ce1fac41587971056482c05e80af00c601843f081971d5520ae7bc86810fd620ac47d84c508c6347247dc0590d9e23148c888ea90571fac90580c1017a139c367882b11d601648c888c490571a040338063098a13f49ce90011f92049c3f447eba416222c4778681017a02bc03180610fd6118c7558181033a0ae448a93b90f461eac39a876126c623848c088e3230623ea367c61b0d0220ac367926e9ef33de4340526f905649bc4755505a6fa54b2937c68108c61fa27fbc681117a13f430c88c1098a22ca0c3c18706413aee7fb8ebb1dfd242e1d9858c905717a4485882b0c3e007c00a810b088a508c248502f86c21242485c0c1017a1874273890b1056187c033848d21f92296320863d11491b3e2308059118a17a43674f7988c211ec3f042c384ee0b0a485c6810c3a203c262883092130d8422346cf88aa47243674905881211320c4c0d3031249bc0394903832e40ba471c6812a2e131426188e291ff016446c48e58fd613143f0482b8c3620aa46cc8c5098a234a464c36722a922d648a84c511d51d7e25d846d0ebd227e0338065211121fe09381251db9218e03280630bea179c159484b8c8209dc3aa47e3a37e190413b83bf0ea91b0e1d084468d03212c05e80af00ca018c00f80150d02242402c88c90ae6239c30d887f1c761f8c0ce88d9022204149bd88630d863de2431c06700c204ac75346c380c601847c281f31d391a06481860f2a0a016446488e50ade23fc3618863116a188c3d191bf2aee170430786230f5a1c6c3d1877d00b223242b788ff2ae6242c44f95790d01227e3d382eb05da227c13e82d903fa083ca6a8904aaf30bacabc889f05da4d444855579a09e09f448582d90b42083c482557785ca21fc816889e90c709b4361c90300b22324472856f11fe143c307950510c6166c36148e59206183ca8288e528c955cea49935091cb016446488e52aee23fa472c8e500b22324481861f2af655e41b09572aaf70164464806700c20eb2abcc73500b223241a5911b0c9e271c1b088d8aaef019c030942aaaeb1e8c39a89c69c870b947214fab9f56152aab9c6cf11be115c4844d9d82c23672440c597110153562cb94d4a9b7190c9774c39a9b630e22c0c5890b014c962cb9324984b18ec61247bb84a21eea90bc05d242d55c61c2803900e555be02491b0aadb17fc67651af8c0246ba94ac5ff25294b269ed82772591099630c866904ca500aab5c48f1cb555a6023807caacf13642834e6d8b6e39b2ab2c6430cad558e26b8dc4aac30964938430986120c1c064555f89a6141aa67d4cf2a5955767da8efd024e3fd23e0c7c1263d556e04683d981260f62865c5a121954ece0478093096533f69d98f1899d721241e94cb799ae33f42608cea86bf14741af8544991733646458459196d55661768b84aaaf487403c55558bea179c1585229a4521a22aa9c2f30559554628f81d10a8d44d60599134a14341f479681ef2141553e1218267043d300e2628c02a34b0bb48d28b98aa9b0a842fc539383fe08a29c7c55f1859319e2af8c66a6734e3c76893931d4515fe0ff9525267215faaa5c2772a79552615d90ba984b190431e8c24aa8f0d7c20b8446aa8b19149775543811e02448b5522585da48927eec0931fb955062048c60aa7f05f416d50c985764322a9ec2ed058502e605680b904e502fe05780bf04e554ee071819c964315a42ae8b2097e3070c5f8553984a6086aa9bc25304b2163aa9ac02b28810b060ff82c0aa67012c89952d38a36151c96980570a8948560619214aa63547c92454ab841249aa9dac03f276906b62fa81ad2955505e0ba91d09c2300ac7084fdd867600c27c0c5fd282d3aae75c8f951d5604ac7c0470f8b561e2c3874eb9aa5e3ae40988fdcaa5f04940938ed897cb2f9459b5297a52e01e2975d2eb05651be637c8288a843180ca1042bf84920afa386c26105e50afe15f870caa5b0bb418f5225863a48945cc552b8a3644ec2c981ab29ed54a61e283d297e32e745cc8bf0a86b32142af8aeca07750d481d55278386089a0fbc1c303ed54960e18b98aa470acca90c0f90bf1547e05980b106312f965c781ff17c954761c88ef6a9ef164c2da8216a5a7146c2c992d30a8d4a0613f951c96ef019405f94f696df02cc94046d98bfa1b625b3cb7716de13045b3551d850200c2a8dd1cd00f140ae306902aa0cb423c83281ef1df954660bc83189843) (q (ReplayFast.packedGroup 6 0x53c87c82391e3a358c33992cb02f605f40b881771ffe406485d85f101d6426a2f8c6450c0a230c21d8b5881d703540aa90d7209204ac0758087049a17c490b922d07f237ea0a7c14f0473038403f414f817e170c2d992cb1b4649c480086450c0a19cc0a78f171daa0e0c06b8f090472137c275848303be13a44618d8302aa05ec0bb8eef1e063e0c75a8ec5049a021c3548e991dee36e490a82211bfa043c75346a987a24e3478a4239847213f605f84d5229203741e483d6847340042e185b32a1207761e484b326fe122a0a7c6450c0a195c05f85c30b664b2c6d19271072241146b190010aee13f40ee8421088210ec27384df1f8a05ec0be8177026200d47fc90d3096640540738589214e04240a786a883bb02fc2e185b32596368c93890451186425c46681dd20de23fc1b9833f06760f5c2c9823911a523fe069805500a23f147b7813125124162469c3730676478c1eb41dd80ae08ec1b9802f03b923368008e4704764b4c1e484de9187191446144fd817e170c2d992cb1b4649c41c890451ac6191424184fd212e230e9488e471185231e00d802f06e5230e302861b0c660bcc149801b1b1d13f624183911ac611542e1859f097e40040f984fd026204ac7e28ff900aa043227ec941127624f44a186130812197494d91b8817f01643228d4309fa02fc448c48311fd02fe46680bf0a1e232c69e8e46817f230c9c18645118e400446988c50812180430a863b0b86167c3028db90cba1f143ca80bf10de09dc172889091ff186c31848c789fa231c31984bf017a02bc32286051efa141a463c4bf200217a4893805911a6231426588c689fb400427e88ff0d01560638d89c8aaff1204285557d86d6556aabdc27725b555e6049808d06c60f52abbc39107163efaaa1c2e32a85533e13b94ceaaeb15546b15573817602dc960848309c15586048808f04fa0b7a297cf390a5e3d0aa9fc091011e0c3c9045523812602442c955178122023c17182dca98b12148fd54c186c615bc1ed86f70a99515e11886cea86321241eb542d892247ba7d5c36b1f555096992912b0ee2172ca1853bf944612ec50e53b9805a106c472c4b311ca12b29d5ca6109762a129d0c64f1fb315947ec539d8976296a9caca210972287286cc031029243626b8c091012635c29c8c37128594dee28f81d1228d197e176865f2a5946a694993bf0b1d45661e1858c995f1814304848e97ab46a42ea853696634e843444afb995e072457d4abb95762f540e28b309aab015c6aa837296e34564a128b70a6eb07244f153638baa0a2257acaf50c0e18249b18aa095eb181c3048af4a6c707245ad4ca38c0e18246518af303922eca7efc59b1fbd4cde1079222a407480c299521b8c12249490d847514a94abe28792aea4f30354ab8521b8c0a486a62ecc5d24f22eaa33fc5970cfd486e5e386050c12486c64b4d178c0e182468b5307818a452294bc46d08ea26da937ca61020a2852914cf970b85486e08289a8a41711d44d251c1a76613824d9d49d136626f28c1c1c929fd40062d885c2868f0d1c253926a9feb04047fa4ffd855e0acc0bc952302453fd694c845523810456259811509593f7e0e582ca9fb307241654fc986d6110a7cbc3f52ac13e460bb953e9f07016c02e8eb4885f18342cd842e9ef318249c54b3d89864e42592cb3d164a072454e4f55a52e0cec03c4eb98c1a44aa756c0550885399607780f3095d393e24186309a6b2c6c55f81cb15552f7e0e181c517bd012602493269a3b00dc0394b5fa72a04dc0958ff496b30bcc14f81b292af03ac08d491581e2042a484d28d042d06260ac812b0311240e24a814c91374a3444d48fb8646195a477c8a30d6523ae019807291cb05dc0a548e38112021c7aa47238e461a6a470ca81125a061451d48d981be05b40ce48b594a629242618a46912f011c088488b81be06723bcc3eb06820df22b5c54f1a6a1b6c3bc856a910f28cc0c2892490ef29045438185126513e61f483e309f116be1f485ae90630f24259481f820a4dd21dac1010d7d0b2e1da85c705950ed61da8622901f0f7c1ff41dd80ae07723fec7fd129e11b44a5480196be2dd423789568ffb11ec23a8b588f0b1e142a847c98eee1f223fcc4870c611fae9d584550ec6491c38a94c48fd3116caba8e888fcb153c85d47e19b9606523efc16f2435050602d81408fb700d407480d3027e48a403947d985260a7ca6047cf81be142a3cbc0e902ae04fa10dc21b042e06e42c6469382be046a055d0590d2602aa3c8c51b0b1d1b3e2d8858e818303044074531a5324b0c3c8441185d6515a060c797097e02f406084e108221f7c27e87f9209e1ff4340904f0a621a043e786cf11a247cc46f46cf8d02118c05e80af00c6018436781971d7114c63ec87e90a621f6a3efc0bd01821e5c27084bf09fa123420a8491003e0054a11479788224c843e886810f2e061440047cf89764b223cbc0af017a06743e8806700c2007c00a87971daa049c7c84797815e02f40ce806700c63f62367c611251d14c613b86410c06118430893b9251e1e8c08091bf0e6a46045cc87df037a12ec2048e65138e1e54298834b0a1a152c3f244118ff2207c36787970fd61f8434080c1017a139c418845527721e8439f91190f4646fc308806700ca018c262896520560bac12885a7056e) (ReplayFast.packedGroup 6 0x7966e382ac823f0e7c9ef409b86fe0e2c8af83391e8501ee1f980df00c2024491d825f1e82032417b824d02e205ac7998f4d246e01ec35a867b0136068c0f281f11a7901ee6ef8f4b073a01ec00e93548137026c79c400b82ca0174005923f24d249cc00681ea80170024005811e9aaf3ccc1528f409aa703dca904d4f87c244ba6a5c39f1e8934f62e08f4e9a2f018407080c899e70f7c7a28ca38ef23d1a642ccbd245d320614e8f3298eb17047a84c61a4263cd262cc3251e7d1ebe00d80e100fa0e7c3d785c2985b0cc479f4c2b853a3cfa608c3ed068d2fce14b8f3e970b0e640404afb87c63d22368c54f18b2000400586d0958b022c1ef800495233ccc927868e93070e5c9aa44e38c7a138a49ec47d08ee265248cc923125211b4498489f95fa0bb45634897a06e3b440978fd6900304bc09a81371eed1ee63dc92a3269d1ff6172893c8fb71ff440046a9923227bc08289e689c718fc3208c10814f09b40538a910c0a09b415d84e31bb61aa472d87890dd3045c1ed46a98d5236142718ddb00c22e1490d92df09c6376c2ed85e31b4e0ac4225816f1ca239741f88c2c8d532e1435444e389c6029c13683a31521138e0c08b8504da138c30488970dd11ebe1f98263005e0df2374c605057623c45fc8e5b0a162bec6ff43a3822e0e8c1ed46a98c12225a271c0a704da2a421bac24f06e9039e0739216814f181413682bb0d5208cc04680a7170a1814304826704da1ba4a5b8bf91c724b7c6d384e315f6123472d44e38f5e395c06a84e30a0649c40338e508f5f13ac093803707ba395c06a8bf31cb6138e02d84eb0a0239741f084e31cba059c04487250492091c125889f1ca2393473183f324e91ba635480a7170a182413694b71bb62fe40988c2a8d53260c06a86a90caa029c01b860504da088415d87af012e1a5c936807503de2b1471246a98c0a09b43ed860506fe1824136838f057655aa053cca319e61aa4651826d0f5e260c6518cf30c0e4aac0538b8504de099c136822107b603543028609253e1ba434d82bb2a222fe4398812707fe369c1ee82f6930709b430287db8576395a3d7c6050576356a371c337101e15ec11ec72d0b460ee2053c26704da029c06980cd1ba6477c6a740a79902029c1bf86e3047a381c4b88e088dc70dfc35483d710923822354c37f0d520f6a053cb8504ce09b411080a71c1e37a48ef8c75253e359a053cc81170a09b41108ca3190a029c6f08d5f18ea1eba053c60504da0f5c630860700ae076c0d481a1004218241178983170a09b41108c7524964a7c6ab8d531a8e091c01a80730d0e1a443718731040a1ed41ff8d170aee35ac0538d4b22a212543ed4d178f6a0ffc6b583dd02ee30b2679c26d190932066408ca384da08f4642c605232932061a583da98eb1824098924b17f1318615d8dda98b3093c0f98004985b181c32a826f1aba0ef404692ac970b2e14304810e970b2e14302826d0576181c9e78dff17f230ae3038609266a30a648d81c9122d2e165c2826d0c0a0aec5fc826f024e04c46d3914b1bb52fe630282bb1b09198628586610a052fce06a8db695f72bec90d4b85803209bc1368bf295f718143048afb170a115c2308bba970b2bec3028b8519452bee303860515f6328c22d8cf303922c5a57dc6070c0a182422b846115f52fde1f9837c97e744f45484b8588b62f5a576d1dd07fd2b16949929104852a4630282bb1a55260e017801d1bf125c60288d168d53181c30480570d5125a612592409287250c834909303de3c024a1c94303e607c47704943a0aa07d4776493d85be05d416c493b925a29740828a1091ff4ff450b48d3835a075a27ec4fd122d233640f88c3a03a07cc765481f83ea07c476645f18976275227ec9db030a2742272c2f3056d053e5588a9f15b503ae206844c817f02fc2e185b3259603ac318931124e217a4800850b229e139c0bb883081d703ac2e1859f259612fc22a814f1b6613f424185f109ca19743e287cd0ed21c6c47388c3103e292c8df88cd11a62e145488bf2903f27246148b9104ee207a469cad313922b12466c6052702489c13948c38c0a26244c38971127227249e9896927022522316c23f07b517c66d9900118be32146368c810812263c5768bad0392156c082828f0df61bf43b6873b2432193c21944fd829e40048be84de89cb1854a3f41dd830a103c27d414f8b8616cc96580bf200217c40a78177019203740ee84e507ad07760a781770be2170c2d9900109fa13a20a7d533017e170c2d992cb0be249c41a5845501d6167c25f900103ba120c46184fd09d205ec0be862d131225fc4c789811306185c0a7462d8c8a40043168c5f18ea31b425c861b056e09f45d692c917f118b622a88d30c5a18cc99c860b020219743e2873520ee550421a462d88aa234c302862d1b72233432e87c50f9a1cd438d907718c230ac20483211c5a049421a48d398b2314c30b865d0f9a1c6c473861b056e09f461489c917e5077680081dd09bd23363098c5918de41dc47382b704fa1cf4616958117ed053e32e920d20ed03ae6bb814f017e170c2d992cb047219cc78e8d630be240040758d5d11a617c406480dd1ee649c482488cd003201549718fcb01563ffa469c48309cd233635492d30792077a354c37306760f5a2f8c017005235c4ab9837281d7))) (q (ReplayFast.packedGroup 6 0x6d66d1800104b206d4064400d801a3d122b5c04b227900362b5800d1ea115ae2cf85c31a9608e206cc0d905e5152628d854a8a5f30b479b41e983d205860b08f44899f3cf40d182d524c23ce2122c49503bd05860b08f3300ba09140168ddd07ba0fc41f58f4d1e8e3d240b3808b02821a94398837906fe203a264c19d1e6d05867a28161018e3772202c585077105860b08f4105323cfa11ec00103e6345c74b4161847a05821dcc4af24d50df66798f4882c3058417bc1411e9105867a880f51e6a021c122816118563cec02f8afb0d4a07b4950875b0cf600b41be8f4d05ee153c7a28f4f0ef20de47a383971e92126c9ac8f4285ef196c1758c2b1e7603dc07a8245005616bc2bb82f70f3e3cf21bec02d1b1a3d1217bc21f26b60862122c24505ee0d1e01582f286834d6c44e82e085ef3cec1278f51047b00b45fb8f44836b0fcc7a241a18cd2179c2c640df80b613c41f081410e4a1cac3db407b87c63d1c03d857b066e08f206cc02f06fa1de45fb837907ba0fc47a38f511e9a022c06c8f3b036206d479e85950af6037c1cd839f072e3d2c74b8f4309e20cdc11e87b681bf06c479e824b03523ce40da8f4d02823d3c06f8e9703ea00dc357816702d2355a06fcf4f1e9a037c1cc839d1e6e14242a4852f1015036604583f11e9a0dfc1ee81410342017c12780d91e9e079c74b80df1e6e05746a741e78a9e093c0f981e70db61cc43c582f681b30dfc1cd839f072e3d2c74b8f4309e20cdc01c87b701b21cb40f785a31e720ee40d5857b1e7907ae02f8f3d01121a1c3928f4102ca3ccc0b08c6083d3000409140a5850203e4aa6407b82823d1c021c3df07f900361f9800104b2368c68b400b81a604dc039400582d205747a08f3718b2375c000c0051d2e00041bf8f45018a02c42b5400580023d247a280c5071e0e143dd8f4a80033d240a08f45099e3cec00083e307c20f7c7a88f4d1e8e05ec0bb817106823ccc79a8f37000a3a5c3ac812b056a07cc8ae8f4f0d1a260cab88f42800b3d2400083df1e8e3d140028f4b073a2122002cf4900020f847a6817d1e8205ec79981711e6e05dc91b814109ee04b46f384050d6d00067a4815500f63cdc0008e97000a3d040bc817502fa3ccc91b8f4d001600347a5844b02360d1c35b400d80023a5c2d68f4480173d140968f4b073a08e2002cf490282010c0008e97000a01ec79b84cf1e76017c0aa824d00163ccc0bd8d4f1e99002e2678f3b00be3d240a0800502aa093491f92731e8a07ac00685ad242e04b47a540059e9205047a284cf1e7603140458087014a3d1c79a834102e605d40bb8f331e823d34005844b22be0e747a5400180f63cdc7a48141000a021c00080091e6a05cc0ba8f331e8204ac9a28de6800b01ec79b8f490282010c2678f3b02aa07a47a781f30eb200147a6824d1e821f6403b8691068f1cc43da41e998ea3d240a08f45099e3cec02f8155018a07a4127923f24da55c46a68f4280f73d240a08043099e3cec0aa807b02da05ac0b78e971e663cd491b8f41010e0934002921703e607a40f1cc751e9d050606a80d70da1010e7a28f4902823a5c06f8f3703c60e7c1cc839d1e9e3d0c7a584f719023d143bc8f49099e3cec02f815501863d1c19b83fd0e5e1cb439587210b461c9402183b9048e3ce42bb8f3d035608bc10c41e39e8a03141bd41419e8a3d242678f3b00be05540f1814110923d1c04591ba83c7133c79d824d03c63d043ec8a91099105067a284cf1e7603140a08f4b068e328c7a18d4d1e9e07cc34980010f71328e1a38f49099e3cec02f81552ae21a1c8ff8725010e002479a811902e63cca0a0cf45099e3cec0aa839b072a3d3c7a181f300720504640c08b19452a4690380768fb305bc0bc8f3702563cca3ddce0d1e851a4e2678f3b03e61d647a6839300ee1a1c93691ff24fa3d040bc81751e663cd422592370d251ee61a384cf1e76017c0aa91e1010e3cd40b98a908f5f4a3410f4759899e3cec0aa817b02fa05c47998f41279a3cda357c3910d5d1b4679b80df1d2d13260b7817902ea3cdc2648f328d6b0e4406a86af87c205022d6c0c501620e742b5d23500f907a60f483479e96493c09b816d1e6d07a60f48f4f018a1abc7a241e99e7e2bec0f48f3b0ad632020f4c54f03e6093c0aa81e91e6605b479b80d3068e1b420f4c24f02563cdc0b8816f1e9a3d040f486db0f161eea2b5c12b1e6e01742b580d51e9115ae0b78f4104a205c47a6865b07d205ac79a808702aa047498192931b3a3cf2267c0c51a92351c79f87d91e89132615a8f34868f0e447a442f7849e07cc1ee83f107d616b47a68f491e8e0e4406a8ac50992100a0f2c58f068d047e07182f681bf3d1406f8c2b00f5037e03d80df023e3d340b88da307e248ca08fcf330ad601ec5f98f411ea2196c0b281e51e96112c08f86b50eb2133a35ac07b25263cf42b58f5107d22fcc7a0865b0eb61ad41f589691e8d1ad603d8da301be48ca2b5c07b0f5e098a267c4cf1e91047e03d80c30f5e0bca03dcf3b023e3d3c06f807b1ea223c403f913d1e720dfc02581f10a5e15aa0f2c0df03c901ee06f807b03cb01fc1ce8f4480f73cec03d83310652079203dcf4b00c2368c7cb8f4d04b2037c8c982211e8a0fcc03d92751a2e0bdc79e8f4102d63ccc0d38f3508961ee208fc11f1e89) (q (ReplayFast.packedGroup 6 0x5a486f4d4b9fc642d26a4c5e70bea17b42d54d4786c60f4a69ec92f030a28f269cd3290bd238ea694c56d11cd348e1798d0da522147c2a34cf389b63712651c3b11a7e0eba64cd46f27a5325e30a82ed1392323e9be91a6990b120c2224c818906048c07680f9088931d630e925904fa0c3ca364c638bfa506a630cbdd2a5931662548b5898af0ecc1e94c558a1e15642a8416982d243d2629cd0d1a7130de05f92e4985b0dcc02883d69857446c1a5947d0f461f8c3d04b458b2e166c5a24bf38a2a16842a9415d82ba056c3e041a189ba06822ddc0c909b616ec0d04b5f8bfe180462b4afb86c645524c0cc9908ea26aa4bfc97f08ca53ea4bfc97f08d211d4629497f92fe116c4c04995a4c6318c62a899508ce323a196c32d03312b1622086a49523022493d41bb842a06ea4c1c441021d25a6241810e91870ac415982610135225e8148fed02563bb2428c1992671207e3008e8a86670ccc336480b8bfa4ada391c1c90fb100fe01f83530e4602623ecc6030f3219443b686ff0fb11f862cd81cb0ed246fc3ecd3630a69171e28685c7261a163a3ddc07b0be620c2277c2ed27e63a24a1e87ad09de1c6ca9647b9a5da3a223cfc4bb0c06519a3c5c4771d111d6e17689648eb31a842c940ab9f4a409c7b380ab1fd51cae2fa828104fe5252392c10514611c8611e8525230e4d1a371c50f0c2e176236dc277275d1b4620a83c9022a111a362c0e30fc10fe623b83f9098e48f2357c3630a991aae2ab860f24b90cce1998f970cd509661f6825882a3052c0a8817709591a9602a8b8d06e51a666e6915e8d2702cc6d4468f805600bc88e83728ceb16c49ea45b58ade391a2d7c0ad016e066a2d6c0ef02d605322d5cdcd06f1097e43b8199206d08762c983d10485085e0178217043a097c9e1429383920a4c14745958c3215d22a7c3c91b6114be22f86012979133e2368e368993148c03d4439a9a614d2201c20f05ca090a1dbc1c904ee49720fac56d23a6015c6d941f38c06443a0f8c3b703e2230c0f984f51dc907ce82d81f31dd107c640f81f503e23bd427a8ef0876f0edc813907f09ea41e21dbc3b7080607bc81884f52145100e76e84f51e610ede9b8909c86fb2f3455c8b2f27a62f3a17cc81724460bfc07a9293056d0bde2da8d9a856b0db4223429f8c222992149d2f70a6d096619d926a847b00b400e810a83db041450641eb94ae041450541e7a732079c23a847b191d07a694b8c3683cf4e64663939908de325a0f1cff31f66049c77d41d982ee531a0dad55d036a3dec09a8eb2836b04bc0948ea2836717a42fb82b08353098c2c7419f9e563cbc32d8f0482d30e1478c4165a4260ac20b0cb5f112d050682b8438827f10340cf41098d56042208cc1bd228d037e0be84e681b3083c2c940a98062148c10a807b8792164a03ac5f50bce0aba006c10f26710026077814c800f011c6df400587c2034424d813f0d8a19e40f68699076e001c04c40038b923ed2000c1b303d23ccc0068e9700123cdc0958005019601d479c8dcf0d221cc4001824d1e82093c7a88f49015202d400085c11e9e0e443da84031e9a13ac6914075800609347a082471e7a093c7a880051e9201d40f48f33001a3a5c0048f370256032c93082d51e6a17047a7839100ee481c15a40758006001405a80b3015a036479d824f047a078a004c0e30009000e1be807500062fcc79d4003800a07a4799800d1d2e000c09580e31e6d000e00181e91e660014065800d1d2e038c79b81590d1d000e0f48f33000a032c05a80b3015a003474b805b047a07bc7a78f3901c63d2479b812b02b20024392868700f6000c90b400983d23ccc00280e31e6e05640068e970256002203dc005019602d40068e972ae201cc7a1838f1e9638347a2407583d23ccc00280cb016a003474b805b1e8205940718f491e6e04ac06c8f3b26e607cc6e08f4f1e72002439286872ae23d0c6a68f44801300147a481e91e66032c0068e970112002479e811903b245747a1868d2ae100a61bf8848800b3d240148d491a8e0014129940504e500160a080751e9e17047a88f45000a21247a3800d1d2e3cf403d91db1e8501ee1f383850dc500161bf80d91e7601d47a780290b823d44127839b072e3d247a180050002019c1de8f3d1e961de47a4800100f613ac27b84c88053036479d80751e9e003474b80010b8209a41368f511e92093c7a2806700520dfc1cd83971e963d0c01c8005077a032479e80df012601ec19484f71e6d00161f883eb1e9a3d1c0458004805305040008afb0636003474b805b005221241f88f471e9a022c62c8f410cb605a408e86a526061e2c17c85ab12d20af42bb95391e79037e03a8f4f001a3a5c1bf839b1e923d2c0a083e303d6002c2974005872e3d0c1cd8f4b001a3a5c00280de8053019c064802922bd01d60d980751b4600042a78f511e8a09646944075801a3a5c03a80651e7607cc42840759b46003474b8161000235246a3807503e607d479d8f391e7e48cc0d4829f052632147a283eb07a901d603a81b39e76036612a8f4501b23d2204dc1b305e501d60da8f510002079c1de8f3d05ee48e433a86871e8a003474b809b001a3a5c03b8075007207a47a18e0d249d079e127800d1d2e0bdc7a283f107d63d247a68f4707222b140f3816302d2069c79a84cf1e81) (ReplayFast.packedGroup 6 0x7bc81840af80b250446e8806780ce01841d740638a1e0a4a02cc7d1017a02bc0318061003e005402c84210222065499c40598d0201940318061003e00543ee805902224ce40c088d7222e1eb438d8de3063d01660b080588fbb01643f288df02c3058424080c082c302f4057806300c206540b0405980b24ddc3ee40598fca234434081810fba018c03282ad05d60164a6f88c490571104a8847e580ca018c6a68863194a2ddc89b87e50fba0164415886f27060164415883d00ce0054010856d03b6232c0e490609057018c0328d4d10c632945bb91371056121c42147e5890e0302340c8b91212019c3f29061115e1a042b788b710751f9600a8021115e3ce4340c8bd0c3e540c484868100ce01943f2468180c624240328de30d0121b628794628d03167c45e860f1212019403182ad190621b4460904f0b62199c44788bb114a09dc28a88b301821a0445788bd0bfa39ac458840927511a0645e845508c2140c34048c1917a1e9c4604c83aa0222f645788bd121215cc31b8ff70c65242664189090d01320e27580c0963f4e142f9912692130aec45780610ae6121c72642d78bf20b5c4844aeb95d62c7c680856719052c7e2b0855b18fd2bae5758b1b0ab22c7a6b1cd631e393d261b58fbc9b8f371c14585d10bae51727a3c64f281d1e5613b91bf17321e540de850d0a8d2dc699291e911012aee5b88aba9e8b29cc7a1ca671e83132c5434bcb811e50725e0cbd317822f2a1f3c3e307d20f9c8824097812e100279fc08501163d6a79eca9b14f6132c5374f3b85ca0b6279cc56f03b5025e8ee80969e6b12042244919a226111a0f3c1e712313cce32385f91e5f107420d803086ef0ddc2854ecb887e4512613d4f50a15091e92595110a95081631d8641184d069e0d3824704093466291820d0b1d34160a682e099eb02449f349578896255a5ecc50f03923cba5e0cbd909962f023c0c78119e92dfe26184c118d92b062b99000955b4b8c15b498d931a278c2ab89de931b156c2b28a92919f2ab456081c503922ce23f2d0cf0fca424a414c66b1f2e19b23c3d03b18f6118c4c64785a56607ea33ec3d70cef037428c43598ade3b2caa883588bb3083c3c845318b36071421c452fa07626a46358479198d14661eb93a507a5145e5bf8b7b0b323412161c1c9205a156c467411995260b0c5468a6f023229842048a1505ca28ac13b86410c063ccc37142c3942a278ca608a51023229841728a2b14de3cec5428a930ac2145c30b86030c8209dc79a8a7b08b2102468c84bf0bb21e1c3c287071bf6167c54d8f390585145e2868a150232298453782e514563cec54285310206041ca6093ab14a2149c3208829105a088428a85170a322a5c33b867d0a5e515c54d4f3b942a0b9c51f8a6f02322984a608a5108b210241728a2b04ee180c5498617047608c411f83db06963cec28685150a8e2a5c2e087909e7719043aa8dd30e2612e453d831d05d60bb454d8f378c3a134c336411982323cdc5464f398bd219a279bc9e3142a0b94515902d0df61db40e4823f07b62a4c1a5850f1e5f156c29b41198caa194c1b581191e0335141ed411993c60dac08c82e7228e17cc97e8ceb12620aec11c919b14a11be67e485f3228d046637c94c10df22a4c54282e5145628545378a511e5e29ec20684c102311be678082e7147e28541728a2b04ee2a344f181c90df20bac1768a9b26a216c45498a971b9f156c6e742c3897e13142578a9b02760b0c17594129e6b117c20684c11a313cce37f902d13c53cbe1b5942c9e030b9c3a0ca3f150a0614498411984ee1904301845f1a3246e4286850f0e822a348df811917313bd62d886689de746fc2084e998c62115474c4b898c7e19045c4467f8bfe19fa759c17723e12af675987a295672acc5d4856915792f76307855f0c451b5e1768bdc88231d7438a8185082246b2341ca8708da298a2b1c5630d061b5a778ca750392276227dc4c31bf9104620884fa9567157c5594e9d825a3a725eec31f17ba3122777ca6308e2294a765cecb0a8923fe47f8a629dcb00940854ecb9cf6074c2a64e4d80ce0ebc4574261836609846a641a3834a068c841495b9c9a256a759c73525b13a6682b92d89d2f49bc49840cf819e025a733d11924ed398e7cc887f1fc139762fa88c29caf09dc728c1c91b9d30d61768ace946f28c425d8a368af315e41024c339866168461a4e219c42552a630cc611d11393650e8105123909261268249210138e615d88c29c6f34f45414e07945e0614524428da5860a326fec2ed2879113620684cb0899062e0ab818a97e7184c5f94dfb88b2528217cc28105f11b5e25d86d69bf31854a564de9878a4ee26f3c599272537862b29182860f030c1834d498bbe3522475c0cd11d5238e04288e29bbf399c32380790c8a45c2215c59708553776030956e9ba718049894dcf8b2e53426e3c60128a537160ac8ef29b7f166c9f04db78b364bea183c307261d04a6094952e933b25fc4ce4da985c6463a6cec5632909366e04e94329ad70ce41a184469acf16342c983f327c9357e2fe860317a1076625581d89ab7014c8d8418b819e062a6abc10b021e01548f7495782be255a1f2c3e509ea4d64a7787b685570a8c1558dcc9a9f12ac8a84d4d8bd24f2a0b4c1691a9a0e241c08f169a9b43741c78f0882d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9f40bd817706820ada5bbc27d061e186430486430906136489b8c81056e31641a04b5f84fa0b9479d935b1ef24a4c437d46b056d05fe2cd817e8bd7292c2f58a1b0342293450289d3149e156c72b48438b62223ca5245eb8bfe075450d8a4d140a291452389d304ee103443742fd8b6238f417e85eb0bce210c16d4b5385ce471a4cac2e90cad261e287860f0bfa30aa447c4d7111d14e629c89209233157c63e47ef83fe535229cc53914a22464525453983aa29445258a450c2211a429c85970fde293a48cca052742274a3b3c7670ee65352459c1ff1c39215e07f82b500611f7605a80c503291daea0b91d10b77136433643cb98fe261c2348c6485f31d8c20841d987960764180861d04fa488c99082f925262ab2214c27108510c46188861d102e4c8417c84d9029910a63f288c529d50a16254814d050a4fba188c4d30fb907660ec8a4285bf4bdc5ec41d98622265416f860507960c4430c8b5f0c86292c0ec9381085216ec42b4429915e075432886f313da10a41a583db29c2274a0ecc1d9116622bc0ea87930ed628144e981c9149a156c90c41d98c3216c40ec8e3d294a0c4c9f584e0802b005448c4ae9802a33d2572c0151795262e00a8f2e921300546ad4829802a20a21acc01506b1237e00a8d668667005419948d7802a48a23acc0150eb11cae00a872a8d1f005434742f7802a0bda468c0151cf5233600a9306919700546534309802a0c22462c0151cd9230600a8f96917b00547ee48bb802a4a0245cc015281122de00a911c877b00541de48b1802a49c2452c01524e9213e00a8d5c907700546c147e5802a46223aac0152291032600a80c88063005401846e3802a444a16fc3110796292c16f84bb114a31ea16fca450b92294430886e30b36165c52789ed03b316c4725820f0bea179c6d882df03b219a2371c1d527f22812188c311140a18141e58a45124204149c089ed0fca153c427883a862324841888a5127ea2812188c3111075153ea0693da8797290c5258a1b0dc60f2c5af854f0eaa22bc45888b38b2e293a458c9d303aa1e4c8c5902d14091d5600a861919e6134c970866d24ea141a2a7c1a10dc50f2e52186e303420c444578a1b16be07542e48a4b079631ac64384090b2e317474543cb915e075452785110b2e1e4c3d987a52936153c52241a1802a16c495383c9079609740d08d5c8a9f075420486110eaa09dc5d4425d8b620f242a793850436179c12e8e3c8797005406380b5018a0f2a214c59b03aa1e4c94e91af0ed6102421481cb174122be25d8a48914b2e949d08ae48dc7290c5af8a1b148e292c20581d5140a274c13b902d149a1bfc3718a44911f00546d184d91ab921be81686ff0dc5218e81692f727a50a3625c840b020a0a345f348618a06142c70580db2696146400e915090af166c2cb8b52907712e452347ef8b625152340c0152ac635722abc5650aae2ba2326d0f121ce126c80942cd8c0e19342f482cc8c9b00541e4851b0b260854418863922fa0b441b7835d21b118e600a88310292449c1e482d50eb216446c1809d813a0f5a0eac1d50c76294a2dec20f10c2036216bcc2d22f9075631e81d514260b5c31e81d518b619342e88c6928ee262a0eac1d50d02186430285bd0c7216ee2d885ba859b00546b8851b0cae0b348be46818c7a1a0452742cd80f60dbc10a82cd1e651a0634082d70b921a0416b848903aa16c468885bd0c721fbc2f385bb8b7638f23f7c5b1270a16f2340c5bd0d02134c2f985e7095a16143c746818b7a075426985b10cde1b3c3c782c90bb65592188c4d325150b5e2de84150d02111c1b682d706210cfe29e85f8862318f452742d78c7207542de8609082a4b04340844723024e04054833b067e39dc25984d30922186418882d71b611f9650281cb149502a600a8831029202a23c3c51b0d9d1a062de883b0fca186408087ef08aa11043c3804d263a1a023c3c5bd10761f943f7845503aa186408084150216052441886818f0e193431e85d1185e262c63c868114251fbe2de841503aa20ec3f287870fde0f2425981491aad1fbe0cc863d131631a463c87ef08c637ba3f2c4830fc920ee2de81d51076213e2699444907716f4248883b0a5e1e1c31e81991bde0f243f7483b8b7a10540ea8e770966134c0a484911aad1a8600a86a08fdf34f463c47e589a6140a3c7c4d30cd116ee1e485910592195a1e5c3cb0b7516f631f8a4686230c442de866a8f0f00543f2878709ae13643f747878c7e20ec31e8c710fca07543c385eb0bce198c3c7884383b216323c3c63f107618f46388e4103a914be3c3852e907b1554800483b802a1f9426e84db0fdf0754180951723111f96a2281d48fbb4e8c2ed82e32ac91f461e49127096210740a546819de60a2a0eac6411435030631f912c80cf005404694b70062444c1ad844280cb354c09140618812207a00ac7ef002a504202cc105251d008683d8f2b03de427a00fd01f20ce13d48314015818201641368059260a0194030801f002a00840ea810b0d02019c4a184810656215c977884f1afa195a340c015003e042c01081d500b24c142b7884f0d02215c6be8db91f351a0602c93050c12372cabf445d8c1255921d7c4872365058618282b6815f11744e3405980b202bc93f8fc30a160302057c0af018102f646690271dba) (ReplayFast.packedGroup 6 0xdc22f8cb45248631322a0d2ff1cd10ec69748b5b0b3232b20d6c1ad0be22bca1d4c36129d247cc1d4428582ee0a121afd5751e120e0c78b41b5aa3a42d20d6c4bb13b5058625d8a868093012441e86251b3a05841b38555292e15341af8bf72985058631280490c3a190c6ce86070c3e368c2aa83b1035a55440e9835f117600c437185f9277a15040b080ed088d06b61d88049062a38d40248d9d0c4a18742aa8e11035a24240da86211c9a0c3c68246219b3a012430e86251c2215540d68909062a190c0da8e4d238e048c17483050dd106d60248d9d036a18942aa835f0fce187430f84912076188415d81990d1e39ea310d4970b6e1874182932122ce18825dcc36b0a9924e63038541127124266ab854112110ec63128d9d06d60ec2590c7dd0a112bde308860f17892b8e5fb8d8d0cd12ace1ae8544955b027c1eb472b8c3a2ab499046259b3a1cac1b186248dd34a1c15b46258dd236740248ab315c61892395c5b90dd118966d180491b3a1cac0de861d0c86181c30f85550b72150402b91db06ba22ec2fc8af705d60c5c2e187e7118a199c0718507091219cc615862495ef20f430e93510cda304457b841f00564ef4a864af79b46137446280dd07ad2b8e30e83052642368c2aa85b900ae0d7413688bb1a1a384455646e99b3a15543578ab30092368c18a883d0c3a1ba472695630192038c06e955f26751ba630f84891b3a012437485550e562bdc2a38f2f15c603b40da82bb28852b8e30f80491b3a147c9de85f50be6181c0b046e98aaa368c2a3851f277a17d430e8c59060a4c8415b8aad02421f92345d4b9140d058630e864302c238e22dcc6f707b50c5618a85b926a1157e1b58544876315542a643a9a2e20ea2181c0c31c6901266ce855515c20122057c7dd0a0d01266ce8555015e170c965804904e62dbc131c51b15f501262aa8d9d009202be0578d9d0c3e15541d883030d16554413685c304de01f415d86e90b4a471c1318da30aaa213c11d855f0a8d1ba606283f517711a2e6ce868b076113566e5850686e31354283430380320dc448483028d1715541b5868b0dd21512484c55506be181c6d185450be617b42f389088e572bdc3958c7d08b6319a2afc07502f2157a570c6070b862b841f792e51c8e08ec8b04ae184da0f5ca8d8da08e5715a42ae846516091ba628f93bd0a36179c2fa8e7b056e0c949f592e4876302bc30f848f18d106a694981a8815f02bc6ce861f15f6179c2f685f30aaa0d8c6d1872b0c0e012471c868b091a1ba41d8468b8aaa1a2c7a4404995f6179c2f685f306c636cc357860704da170c972804907e650aa569cbf70b852626a15804f12831de41ea4939887617e2347c2950d1703b40858053060518969c78ad28c43368c2aa86210a8a015c45d8d0d056d18862fa8f3a8abf17d479c43039b4615542a6854706e22342150c5f51de502be81d8d5b0c3e02bc15d85551b3a3d2c79942959dfa3ed4098903684d31f9ca99854c836b06d42af8569131106d649c855d128102be59085551b3a356c7a5903b036a02bc19282692a661c9c3038db884d33d2c81d854d0a8a36cc3f385f30a3e352467e88af0d163a243d182a1053a0a5431d85fd0032074c5568e8b0ec618942cc8a4e815f15546ce8d5b1e9606d41368303164202bc2a0903b2a661c9c6d1835d06de22ec9098607021e34347088ffd024617a40bd90c7095e3ed445a855d127502be6d18d9d0aaa09b4181835d06de22eca9991db06963d2c81d85470d1e179c13482eb054a250c310867315c22b8c49c8735115e02ba134c2af04d20bca181c54d0a8a4a4403a83031c22048a7a5c36b23ee3f220dad03b1ab636743038555036a0c947a595330e4e36e2686cd0d0d153d2e2a685450bea179c79dd291056d06d61368555021e3cec8ed9533036a19cc4904f3b8a9a15140d68f398bce39ea799c199021e3ed481b893b0abe13f2797cda30aaa22de2a6835d116d3bce0d685469cf70acc73d82b09d5b4ffc2734e8b895a12bc0118df696b309545ac4b21964250d273dcd0d0e1939b68c380f09c9b18742ddc3170b753906ac087ac932f265c9058c909bdf0bb4a404de388da324a6e8cd5d0a3136766c189dd0abe2a226c1c61f13192b9e0d9809a8f031e0466d49198e4224522abcd9d0aae367448c8ae68437086c2c84115882a04526b3d1111571357605894729ab7187c2484d578c12191c20a85f8961f517c5874d5386c20ea26a6cda3109d34f602384469a030c540644cf586160c340644ca7847e4cea641c4e702ee12ca640cff302563bea63fc27d27ba05941a04c7d95c6116c5704c7b803a44ca63cc0a724290da61b48a1298db03747054c6b9d5a1112634cda30aaa319628188d70a15267e30684b7098645ea484c909088d258623e8c6c92bf25844af8469175d258622d847512c126064c0845b08d2267a62ec3b329d130b620a8c2c98b7132c9844c59a6420fd49ea499788d2116c4cb4c53897229d2617d213056d30b6304864718a530ae92d831c969718ec8eb4949a73a29fa312c60d165225245a58625169d22be4578a42979712fc2814b778302141a02cc47500b117ae9ea85c111cd14e61958d4283b314e430c81d90bd653b418794451c7a2ddc5d2827d061e1864304864329b21054652918702460adc5ac82b0974b)) (q (ReplayFast.packedGroup 6 0x2c7e25f8b1ea0273f7c50b4f358c3e15d2735c3611cd6120497e8f350a16304494283d497134e847a64aad87924e2c2f085df095a12cc9c28177155a0bda214ce71171106468098191065210a2809c5072ace135c3f24b898bfe1d8c94a8b890396404a873c2e7223e4bf286fc1c913c143661b08c268c4318846d182710a320f043f250d781420d9498e45bd967a242c98d40d9879203642de85f30c713ab61e4841506c239dc41881771d59433e8e289daa14f27cc25b89f49cff429c6718e7f0da1431e1e4867ca14f4e14893859f2a29428e2628a64984f12046134283805a05320ddc28303752af655e931e8d03187472692a70d01427ea498e42a0b30c3c82c509d83fa535a2a7c1050a9d0b366b882cc8377148c0dd412185020482786c60922c107962f981e486930fbc1a445218a423c3242bcd0d10ad372631f8dc8a13717fc9014067809a019a166c64505991cae18d88e0860b0c14395456388da158a5acc6a90b364cd223dcb59056d0b3e167846108f6269a84bcf9109cd309e8f78c26a10711c49d34c75a2d22ba2617c27d185e0b6a485c59f1215263e437903f18e925864b0846908ca263a4b0c96113554206204884aa0f710344255077a07e0ada82dc0c7239541662d893509cbb17cc2f68e5ca0af488c40b929328d60ab2827d50b25c60ab2199c3050c3a0cca5f9c3a10a151c46624871117e50bf6171830105f9025e0688096843b0b94107821c90df21bc9ad503fa526523a56ac40913ad227e44f8ad4a07b54dc962503188e241da6ecc56f0a99048630e81209a030d7c1d681d88da732f46ec46a7862e3402090c31702420ada0d3c6a70da6069a817c84926aa164280ec22929c60c723b3c767273d199633286809bb306bc6ec5015838a34ca765cecb08f611a45334f6fa2a63dba809c63f0c822cea64acc951945347e2ff8d1e9eff18fc3208bea9d6f3dfc75b4c238c8218f461148fd91fa47d4335411387b6013405183d3016a044a6b6ccbd1ad939fe2868e7e9ff3024c05685189fc73f8ca91475980620f343ac43cb8c3e3d441e543a5874a110a7fbc1df0cc1332e308860f19953fae287855282c305845314fe38be64eca3fec7fd07a512e64f784b913e53f861a586d09fbb28fc0c28a849f7717fc9574f0786c20f6a698c0c30432465a43fc8491a6216321c6c38d10fe3aba74dcf07207e04c47dd415982b23a6a7ebd2670b853f0e424821b1e1f00bc7874fbd9cee26ca7c2c4b914c91cce73387329f07143c2a892110a690cd69a98334842f148410b8f0c9e1f14847874f758c7651a27b8cf8314c112d625a94c907713c8e25d89229e27143c699c5ff1a65086e8af93551092031c10d4f0fa9ee16326bdc63f0c82304a673cd7b19cd3c361e385929cc70fb42c84cb3a90e12ba359cd310ce505667878f7482af055c0ac86b323d61b021c9c49b1e450e36731813102563e121c3cf1319660e4c1c3838d1e193c4e6598f1307120e047944f139e260e3c8764ebd805a0dca659ccb31d7a0e0c1c28f2c9d7b3c941c5910890ff21fc75e4f0f871e3dc24d4c84924ce44ea297c52f207626a26b1d08f025e3fb266ac7910ae9331e2c7859101261a82659d0ef21d20e447874c87a8e233546598459190d26ee117945a86bf0d7c6b141b5836a42ea4d4c9bb08f2117c4d449bb9376119c6634f979aee499ca524f83897229ea7bec70d05653dee36e81fa9dbb3b74a2c8ed89eef1c443114f6f9ede3eaa7b9c88f0a0d3dbeabe836b2a8e0f6c027801526f6028c05a926b22fd3d9e28183d306ee488247bc37711ed3d6e28a85a10aa1309e2248e6b184e0ddc8e74f5188fa11944d24f4f941612e45034f4d93b212e44ea478f8c3a1e3a440c7690efa4c94a57888098a7314c52d4de984fa37a445d4c3f8c1e184461f4f3fa30240bc8b64b518c222d4279dca5f09762a0a79cc5d3086d38767d5836b26f6074c00a4bb38b324ad2373d1771102387412586e697432e842388465175d2e865d0845b173d20f641e8baf08c22eca799c4b914691ff63bc83aa80130b94004420b8c7a17f4a0040098506082c8b587fd00113cbe63687549dfb12ac0bb92209b3b0d846ce4ef39246116c4924ecb925211844924e8b83a2152a73dc35d2a5139a6190813103f539568a880229c733eac3544973a8a21c944b94e3589221be2718c56f0d5d2c9e0538656953f2a7c0a781c5164d133e2cc84ce9037206c5024dad88121b626ced2fd07a630447354d5786f22e961a1844295d70c345d2484b8c06212a2abc55715d515e61258578889b185422641e587da07921a4c5f306911e062b787808b7b0b942de433d867a3b2a465c0b511952ace28e8ab29a47021c79f4d0d882e539a2eec6530bba090a3f1c6030fc5159631e8e548873166c21c43b78aca0eda267c4bb099d33f62a08e30880b0954691400582c600121a4c3490809226e900889a919b19048ab48cb81762332289d03d11950d3e1a785130a6531f651c892b030a29fa633d40b141930ae23e8465134d2f16424807896b7368c6324b4588aa142c0f34af38c7e18f453c490994ba12ec540483d88da52623c0c3670a990d5e085803106ae0052314c6290f0103fe2f985f50bce03fc0bcc17b02f219b2374c02309611a3e320863d159d18961b094e907b61de46d646218322) (q (ReplayFast.packedGroup 6 0x69448481ad038608b44a4850f0ab64f4c21c87710dfe4cfc147827b040108b648481ad038653044578561045a1b740fd806f221108b648481ad034a530445785610386193c37691bf045a4cfc147827b04021eb45ee87f52755080638d86e1063a0c840fd813102b61f5c25d86c8834b28dc17382e30d164efc0d682771ace242499f86fb0dfe1db43d693d317ba252469493aa828b206c52140af9c1602bc99d40ff9772043c2a385e70bea391c00886071b46170c6d088b707ae4d241f7884f25ca051407f416380224bba0abc45923d9050e9af898a80bf0f0c1eb40118bda0044559854506c654cc323864500be5324935405f80f2050c14b85a48023055c0088543046d0046324864502ae096c32385ed0442152c1ae8df311de1b54372805f04661af40a1803d0b020044385875702c60dd20abc5ed0ca608842dc82430a960f446f9955700f2050c37887090daa13340ab82eb054a17040d282011ce61b042bd824b00ba2a422dcc5430b71055e0ab86c69b8f0aec21e47598c02371a0a4c1490eb13ce639d8f3897bf19245ef490b898650bc4858f749f4f0bb480e4825a21a20942264f9d8c064aa27a3c1051e8e4792359c6b3070d1c3e86a870f1e053e4623391b89c3f13149078df89c2b3ffc3178ffa976b17fc5da486d8c1e21b4a3e4dbb803636ea5accb592091380e8228ed5071e411a5acd04507223b52387c38f21a50b6624a84de8007124c0014213902e488c109827d2a864cdc17f82e30c8a19d469a82d90b12475c38782710fca2b940a38e03238e141c61c93c1021e01240eb86451c3e38547ce88ff16b2318a70fce1f0cad380e8eb922305c60bfc16c858904fa1c3c99b8d3503ae52a43228b1b1c0638548e3810f1d2e3e9a701ce030cad385615e857707d23852387d54305c63e443f243e984a20fa4979865b0e1d38563228e150cad475e1e182d985c6488c10a827d05b20bfc8f585e723ae01d28f5c27d2a86205c2c685b323d6051c3f251eb85fe0b8c911881704fa085416c946b056e176c8b04d358c8a2f7e17192ee963734d458d8bdf258e2cda5bdc4911192123258dcb1b17be2dea8f0c651267a202a358c6b12531477e8a3855f037a1554a7f4dc9881a132c6e4421d8a3608742a44deb830a37aa208c4bb020a11bc2088be7a37e1cd45f351ddaa0a1d6a8ebc2e3207d15fe2cc857e97cf0a2c2eb8be6a07f09f481f8c2ea39f0bac721442f809210ba8e5c04918c51a7e0e18de70d3e54925d3c5ff0c062e9a8e2d07120de0e3c7714b91aab22e428ddc61b05753be62628c9688f7179c2fa847b2aa90b8645c82e091a70ba446982e0986f2b7c56882ed16452d0e2b787e71be6152a54fc56d186d053e54f814f172a070c5a14ec180ae0144aa74ce79df23bfc24d8ec08c53339c3148cd095a72b4c1d6509d809218344055041a6aa170a716d04107163b525c0c46117011bae0ff8de70dd653522e3c5d5213a171a3e5c457098a12ec2048df91c5a1f143e587350ec252d496b42df85be40b27edc23b12853ac642491db07a53aae30193ba9d3f12048fd422f845e075a2dec7a30f421d2c88c85bc99173bbc6454e9d87be1eda673c62919cd20060b78171280504a675588011d3a04a40998eb09d3b200474e8e9e95c737345714b219aee2c841bd4ebd80323af23e7c7cf00fd34c6698814d23453b5e7c98ed7024e3f6a8c6c61b0c693ff66b583789be335dc9338668900b09f49098804874f0a048c643a5874e0e9221ec5e91ff90cf621e833d07551b0e36184448f4f01243d34d3d80fa37c469e51b1a7d60dea386c48523650b66949870d05b146be8d790f6a147130c85151af9e360e148704e8b8a3e3a2a8d6c5f327221b8a130c64728f106ce13081b29bbb0f2496949898c364f62468c56f0c0e0d8c7188afb156638442f985ed0bce23446ee8988913716842cc8f74894f181c30e85b11c7a1e1c334913b062e0c3c44d83ed094e13828cdc3c911c9465628a8564998718443078cc2927322ec49c518f9a92476c2a243eb87d6237a0b2c27d02ca0b6a8c4c2f328f6026a8c1c35d06de22ea5dac6010c062ed2685c2f70b852596591855b1a151f363e68964a0af0bfc82b512d8c7619045a0511183925232199c2e70665388e26286150c761ec471186849acf44b44fa4945942607244a24ae79ace44440e28b2e928b284c0e58aa8926f186c3028ae7055924d649b8935039225126b5c23d1ad545ee0329187024545c611e8d0ca2cf31642709320a2a702d41e18518a297072c8a5514f934612dc4d04ffd8be617dc7fe514b8ab23e0a8a4c59b2291300e31d8c029c8709f47215149839634ca6e9c4090c2e374a235c46b0812451626291b8910b2f5c4428bbaa20b1874882513da6be110a89bc27d061e390a03dd127270a01ec4188d5d02ee2ba2897c415196524de0e58936a25b12ec4f7511f896e539263fc61d061e31fa24bc49726112a7e2938a9ea23b01141ed511b814250ca889c3b316e30d2c5b841b3863206ca884cf231251441618793dca1df038c57242d787920b5a2f2c5e5287d43b69e1858f042a00c2874c02f288d40562cd90149d5b47cc2408eaca13f072c85344038806427c05088b898ef11942264aad9b460f24556823f07ad18e623b8c7683434a9c2d881a1270a17cc2f386391c79) (ReplayFast.packedGroup 6 0x1406a838524f2002c99986870d1213ac293871d007e07649ac8b7f2121010e1fa8667031900fe38f85a326b20d5424a852703b2137a01dcc8309bd00a63bc9088801f133484680d1000e3ea401d80050086423c0149087070210b49da803f0d2e003c08440298086423c84680d1000e3ea401d9089067200a484583df01320f9434d837f0e620e542004029a11200a412584f1000e3ea401d80050775010e021908d01a2001c7d4803b012a42241ce884921160f7c04c869b0e62100403b878927c640a427a909080ef0e74023c84907a9010e0038fa90076001477683bb211a00147768da5210e0dfc019d1db2111002e93c92511d39001e00384f700163fb496e850a801742340cb8eed00164224019908707360f8c9e39094801700cc84384f7211e092c005837f07120d4a005c043200e01dc0058eed008e042a005d0290066421c27b908f000e13ac002800b0d1a1b340c583cf1ed501de019908709ee092c7128e2700ee42440b8908d05ea3bb403e839b1ed60f8c90290951a8a2ba4a5b913d00cd01de021900709ee423c00384eb000a092c22589570d6e45743a3868d08fe1084124800511d652dc7b54043806613dc02185ad23de043a021c04309ee14240034043806613dc2548443021d002e01c800a8067422402a824b006601dc7764033a11a010c7b5803300fb001427b908f071e23ac34887310d1a1b34066800709d60ff41f083df2122422c7f38093200e062c1529028808713dc8478005211a01f477680d5071e010c397926d1a3a1bdc82a407d80aa092c03bc39900f900ce19c84f7211e001c27580050496039407680ef1fda401c0af80331ed6423403b825b02361adc398804301023bb2021d08d09ee423c00384eb01aa0e3c0214077800a0dfc1cc83971dda0354021872f24da0dd403b4033867215141cc83971dda424c019908c8a8b03b47f680ef200e057c07284f7211e001c275800504b6046c916915d0d961a340c5902924ae3bb4475838f211913de0039089021e12042208cea8737001c2758005073513c65c28eec80870f440214033806600141c883ba87b320f444243bb91d603343de40438086422a1cdd2790d221cc43db43758dee250a003c007021d0d4eab48eec817f15b4a4f80bf26ca08ce1fa92e4800f00148468007211e0d4c1ba82331309096e225825a846742241198339211a001c8478353072b13c412dcd65212108ce1ca8eed211a001c84783532112421c8f7825b000a49e434887311d3a08ca1cac353049655a21bac24b07020e3c8438eed00aa01f21a9c007211e42341a98361210e47bc8448005073e3bb493c86910e62096c74e837486a7001c6a9877929d1096e27b84f12052450c8484007a11a10841258441210e001c124cc0b1dd9001e0038005007249e4344871f06a6422419b837484672124845400784960e1484480071dd9065e1258c0a82cf0e1401c9279066e2cc2002c00521190436087810b01e6110a002d089000a045c776839519d6001412d902907b23ea4942804d1dda0e54125816702da4f1408690e7032d059e002825b20520f647d492851dda0e548438039049638947138fed1ac60eec1cd90912126059c9cb816b02de401c84280870dee08cc4a182490d690f667768395210e0e1406a825b2052049c7f692df242600b48038d8d0ef22fdc848908b212a126c9ac94ef18350e56002825b2052092c7128e2707b23ea409a908f072a476a1ecd285272e05b44c18d62800b15140028fed07b2421c7768d63024e260c7d4454587b2421c125856a800b422412d902925ba3ea47b59213200e05b409180e507b2421c00283950732151484740059ad2212484880052115151609a8eec87ff03b441543e581a22bb404c43d984960f641bf838500fe3bb21eccf6b06960f6412d9029054a03441ff872d0d2a4ed2152c3e307c24254460909084b7092c12d8eed054a3fb40928c0b1f510a9612d8eed054a3ea4099908f07ca0e7484444cd822e3daa1f2c24b00fd0a9612d8eed04961e3212dc18100d204c444b8fa901da096c84890890246484c06290071a7e1de4843908b09360f94846424b81c2037415280b5016602b412588b12051092e7b58eed0066092c34b80cb0131096e814825b1dd910e6407908a86eb1de484542a5a12203741ba8f6a849701a40c082a50162092a1bac0e11dda038c81482a5211a02c43da872f049749b412542a5a11a02d41bf82a5211e0e048438d2d21110a9684480b5054a383484342a5a11a0e140708eec84b7225c09892e71f51092e475889702621efc7d442439b32365c32b4237a3b2384420f422d8e2e4f4a100cde725ea1bba0d6c0491fbd0676400819c834b05c4a9d40ff987206b44a4864701fe350c9d581a50d1506b661c864701fe4bba0d2d3a1035905860988dc081ff1a2c48480ff0aaa01249d5861b0c6206b4245855b2982252207fc1ad0402359c17293bf04ee0694484822d037a07244a48243253208dc38d831d13920bac0b093510b3e53042d880ff115e3cec9d58b510db2109c52a4237845a07244a481bd0402359c11b8908848708b40e48949037a08046b389090dfe08de3d68bdd275603fe2b680fe845b08046b382e5277e06944848c391732489437f91bf02c21eb438a861d17ba0c749d582eb299a19b426e8d4c8403)))) (q (q (ReplayFast.packedGroup 6 0x33e422a863f248e13041b8437399c612142408cf91af61ecc3b98a9306e619d454b437386e6167c9ea43738a2a31742be4371890a29ba1aac0b722cd0cbe242893106170124197830b12550cbe2b7878106ce0422185c30b0902121422a832f29d2246c8b8833706aa3cfc0808fef12390d561d986270f461d2c1b88924866f003472a432f865e0cdc3048f0712664164ab2823f05d10cde197830b08aa189c3d1874b090218ec32c94e91d5a0ecc4d987c105d60cdc721835506e344344934355a29e55b44a64337866e25ac4ba84fb13410cde3d091190f461d2c886896d0eb625da197c6751266084c32284550c4e1e8c8e382e7123624d43f087b9128d0c2e24089288607146c46442f78c7e4ad2086c443021a17cc9a142f5a94615cc8dd863685c30aec63f42cd87b6045c3fe42599daa093e0928eb4813b16648e5407984fa21ba03aca130b422fa202fc07500be141c28580791ee6557c04e856d0ade3fc4119c20922a1027603a80792abe559c2838da300be3cba03cc0750a0e017c03c856d0466527a03cc0750a0e017c3038079013a4e2c32b85ed0022152c12c867c813b01d403c82cd013a037471892051f56093a166c23f013b01e471883db06d601d4127407980ea141c6d1805f00f21bdc1eb8e0b07da0dc400682cd0fca0ba203cc0750a0e017c303938b0dee382a03ac60700ea01e42a183db1a4a195c008809c83ff07fc7d340bf8a2a15fa03cc0bf0b864b2c28080750c0e0b348c984d50dee01e41ed42cd8476058a05fc0750c0e140c46b80932aae372c32b823b017101e690e807907de3d5203ac0750ada475407185010c0e50ec2f684d52596527c02f80be8593184c9a042a99dee4dac00242a7801a0ba2103c6130c2e33620efc51d0a9501d69668074817f1f740ca8e4d0b7d01d605f80e300ea170c2b787dd0d260654a588ae502e2081c0ef86612792123a103c60700ea038c2e1856f00fe169432b41df80be329a03ac2070b82151c2e0840500e902fe05f80e30ad60cbc2d292ee817f0cbc2a585ed25dd017e30391610a36017ca2b82a680bf017c32286071b96146ca9b919280bf146c303916100be08fc37b80dd0a960dbc051405f8a3654dc3038d710c8a017c0ef80c92ace0a9c1398db9017d0a9e30391610a362b84118829b8b82163a05fc5070a360f6c1b58afb0a1602fc24741df87ae0f24283850b07b60dac28d8afb03be16c4a4f848e849f123c2854211a4c21e420dcc0c50162030c0b88ae50771032e309889a801b0bd400681d7059a032c011867c8197003497c80cb0c8e003417a81d725de181c99782cd23b2024c1e08d4f182206e429f827d0bf218746ae84e70606010a0dcd45b11a64da406f40cb85ea00340eb82cd23b219f40658d4f0045032e17a800d03ae0b3437484d309a24b9404ec54307b6013c8f1404399ea4822006c09d059a0bd433e809d04220dbc1b58e7b1b4606e413e86470c0e4cbc71882f50782008c4248d4f07a2304415392e5153e14f46f985f90592010c14d82a919ea00140658dc3001a3bdc1279003203e3d846e28fe4849f370412790bc85930b849f892152a690a9e13e830f0c3a19ac2c382e08423027473d8da307a6152c1ed83c10046353c2f38aeb01ba33d40648253241106e604e864705ea0cdc94986070412008c6a78c1124120c2c15341b7919e2c745be81c317c102760db809d066e008c1e28d4f0782482418792e504220b2417a81b7013a3fe419b8023078a353c904830b07b60f0467a830f03724cbc17b8f071b360dd427342f7836e027419b83c50046353c60881b90422482418782c907b615d413e86470ae6186c65285250036363c659872119090b2619b81b7013a008c1e28d4f07820bd47fc920901ba33d2108c1b7013a0cdc01183c51a9e06e499782f52429052658d8dfe806724d4019409d87923f8c3dd84c90b2205240a3809d05ed06e632a85e322d506de10882e30592195419b83c90372008c60881b705ea22741e080910c8e0d541b9825327e222c490a802b251a1654273850b090651021b9cf071b7a1b0a1aac21105c60bd490a82110caa0cdc1e481b9004630440db82f5078a0f0412980910c8e086400d928d019222c406e83db06e62fcc30e84e684230cdc1e481b924b2191c8e3833707920bd40dc86570bc6468c1088023078206dc1e283550c42178c8d1801b06ea478c1ed437586e6464c5f943558bc6425a0dcc4ab004506de17a833707924fc40dc81b7004630441aa86470b86199c33182db0caa17e21aac33707920f0497243538252248219bc3d705ea19da153c2a701350bd61728647164d0a960f38fb484b71854262840908ae18ec30087b100c2300c3ce8f750d0a056c06b874507c60944073844e84970e0c7524249881616f20f4ca13032f0124895418d8c2201245c083b322fd062e026947482bf121c634411b861e09f4682410991e24554a61834515a503469f59215077903363078f770aa5026615c807d8c364c5203bc2ed0f4d00fe1cb91da806b2adc0e28b2c806725444b181c3127d00a658b8cfb16ea306434f8bd6801f32444d2846f1981002e549893b03d23ed2003c95b051d0016002800f1dda002c1bf80071f5200d484680d500e61a4439880290871002e8468029211600cc8438337000e3ea40078eed006a) (q (ReplayFast.packedGroup 6 0x2be17386930fba43bc05792c111624f22057c2e7047e02bc0cc42cd80be075a0cbccb5072a512a084c1bd1c61019e0e18b64801300240cb806726ae40ec1b384550df215bc084406780120b341e54009801230ac03382cf059b36740cb400980123b2a086c61d05ca49641879245288a05dc63a866a8013165c31e8197021a002422a804918c619fc405834b0c16110c20b82cd184e2582166d56324d60f4a0cbc10d001201244c98c8d0c7e065c4cb859712be202c3918ef30c2211d457741978c3e017c0f3410d88aa043422a80490c3e0b348f9852f072a065a166c4550c3e079c4ce8395130210ac4cb8363059910ae31e80090b59065e22a841523de47cc7e4834b00ce258475c8f50821b323461591f300cf24842348a448013019c086800917123d3a004c10d0a4e019c0048455085611a43088465125e065c1a58d9d03b23d9a215c009085611f4492442b9b3a2912086c06708aa10ac22d810d14d1116e7c28a548857019c004845508ca10ac0868d9d149510ae02f8c5280cf002422a861f072a019c2158c8723de53f422d84d308ca0dac66644d386d6292a22dc4550c3e019c2158c8723de0d2c8c081010c9e0124306844b0f461da429985d5276e284a215c06708aa10ac22d860d032e0d2c8f7897e88b700241ca84550092187c645918123de04041a59425286e065a215c00900ce0f2e02f83ca80cf11548f9806708b600241ca864f0856017c6588afd1fb2285a215c0670856116c26980090d16017c655468b8012193c22a85a10a2a140c4cb84bf1a8e0ecc8fc44d38012017c656442b80ce116c215864f15f23f64509442b88961ea43bb87a30012184422d84550092065c269834b1b46140c006837727fe220425f8bfd0fca325c619406780120e543278455009247cc0338a6914e2183422587a30efa29b4215819706960f4c1d98f5d1925019e02f800988aa002423b8461223e1a2c522400981fe1154024869114ce18442328a0d149247241b091fb01e6040431193b70f4609dc8df8a23051e06f41ed86f900ce3914004909e8d23115430f852f0d1747cc07f4689a532288a314c0490d1203fc89890a7263e1e8c8df8bc1085e18a41b58f6f02020a3c0de81130a951a26024868921461a2c7c08599161d1a2e5b18b688d1339240248b67176632da343c4c114f919deabc88d081b7187406d44d781ba4cea06dd5631b46135c2dd839504ae1a1433b850701b64cea342d0010742489a33bc5bb1b46095c1ca8c6c89af142c281837709ae368c0718257918a032412b866a8ccb0d447a346638ca2347c37f93628c6f2e645114601942601249cf45ed956643a22efc50f2291171e2cd914a8b7f18c48dd9138821b0dac0868f6e89ab172c1dac0490c450c2e61489a4800f0ed42cb892b0b7e13ac003830b1239001e2df80490b8e46fc26a83b50b2e177c30f84eb04da0aec0cc8c490f4244640878007037a38c424985c9001640dc58484f52185001e48d94ff000d177e48d8951128e2e6435f81bd020238e22dfc00d076a165c2e384d50e6a187c27585770b7e254449385d312961f6c35492d88ba745c41b5833707a516fe1da85971256012462487a12232245ca41891b001a171c8df85bf037a0a3c49d85a1167a249a2dfc61f09d638c411c84930b9216fc13682ba8b7f187c087804909d6419400581e10e210ed602483b518921e842e387690a2214cc1a5863d0c1a13ac48d85d30b7d0ed62e384eb0c7a246c2df8f9d01fe24ac185c91b0092187c1da830a8b7f17f43b184b70b7e24722e9cf9d0fc603fa2e3c60d0092519226ac4eb0442112c3d0911909aa2c2449645bf801a249a26ac4c3124e183402494650efa24b426284bf009213542cc894c89ab183431e8f5d10160ecc73b80fe845b08b418e4437924210dc2df89350a4e075c30285c723624cc46bb86d509a9171e2e3862f20c1171e3e791c48b7f248421b89531fae156448b857b8a4e07240eb9074886f10dc2418da30a16140c136857a886f248448b85670c0a4e0448e892303922e6437e873b0df61db41a886db17b214dc32785d3127610da2dcc1c9051e0a4c79c86fc83ff16640ff45ad8b2e42722d1c3c90076449a2cac76903922f522c3c9d5020a27322c0d1cf063d0c2e1b58449061612422bfc56d0afb146c2af457b8d261f74458457187321fd2134c399091612142b6918f04d2274c2a2836b033213f42a9ce2d209115161cc85448a7f15b429f45458ada122c29fcbb91e9209b4292ce11182d14260c291dc89f7049c42944cd8bce133227bc3950ed50976006825c873315c41cc42078c1e081a278d57d1c390a161428eb289b319043ca44d38c263d6a268c4d90cc913362ef8e5c89570bb42e3447f8bfa4782227d1171489112e0248c4888734f3c0a642118422391a0f6c1ed14b10cce15c8332885b33d4721439987321aba200c5e715f50d661758c9a82430d64090884e87fb0c5c42743efa92638f21f2c80b001a39c21f0c4550c3e38c437c93ec87bf072c10042c18fde4c2c16043cf871a0a6474d43bd9fa60e147e043bb8f0a2e621dccfb30c5e3f3a1cec1c90fc23dea1cdca5901fe153a1ccc56d06c604221cad55f25c20e544528f36872f0aec7be43958b6e1e3a1bad40d08690dce4b98a0286e3121453d848509020cbc1b98fdd150a) (ReplayFast.packedGroup 6 0x167c0f080491042183c7f586cf0afd029612e91bf051604047d580d9088e0b1c92a80a481eb03d419940a58666021c04280a51eae03d61688f0c814b020c1998215006246fc1458101056a182432280f510ae348c2c580a481eb020c1998215006246fc15a82d105aa03d483b8261237e0a243a58703009218742bf8fdf10690b1e12e91bf051604042238361080602240428f6d058e0c6c952826088070ccc045808907a240bc85242b58bee09d414581011a1a0ad445c40d9858e09743d6871b237e0ccc041820f0a42100c19982e501060364162820f037a0a2413a913f232e10e2162c21d037a0a3c08084f084bb203412e874b010e022c70b88130666020c06c86b484bb1fdc376808501120974439952710810976162833304ba416434842c58e060b1444693e908510b160438703058e022416284298116021c3a58e170852003440944298d2e21aa199c33304c20124413842922ed0cce2a2808701120ccc48982c704c2112c3d18703058a229c3a5890f0116017c00689071d1a23d22a2c26100921514214c77f0f4a10a22a2c3330a8a20822bfc2c7010e022c044891129ae228400688f322e623a22a2c08b011250e44194333858e15fc3d6871b292620842bf87a30efa4d442cf8827011602242c142fd83220bf2163c54504c20ccc13085450896012416388030d622442163c68300be0b1c1308087108e213471588448d130c0c0044333a8fa2082163c5451006098404380890d7a012422586b711aa223442a9115121a017c34481c906660b1c489821311591af6a60800d0a8a0984043808908961a2435b8855111a22b40e482c68d6f0984024854510061ac633a8009265a2082344c2610a8a0124344861111d11a2631182608d0715141308bdd1041151640187a30a8a1a0c3be87030d1245dc35886b58d2e1fea358c213104d1a26006869a8d071e8c3be874b0e061ac4348869b22ee1a0c344469b91064fa445046918e961c0c043808b0d221ad49f4869a8d073c343be91770e061bb4042808905ce1a0c6df87fa8d6b1d2c381889327d21a42358c0870116192417186b122ee084c47a8e17238e2372358c2e30c92021c04588f31c2e471c46d454597be1512104c209066d1abe4dd92228a8b15143ff469d90b61d2c8df86ed010e022c0428089037a08ac144864f0b32175c45384a32a560f2444c45838a2a160a2a2c7a30e06151234dce1711311a46043808b0d211a5e38194888d2b13c4449469190e6385c43d468b8426284a344ca1327d2229a343c10f0c122452341c8690426216c9f488588aff098402484298012189a199d39f23d245da153c70113910986199808501121fdc130880d0ff61fc40e182270dde462c341828e84c31fec13083330fee20b404180850112017c214881d100e20842cd8dbf0396156428793d70ddd09862bf881304c20ccc1538f788aff206430183330fee20b4043808b010a022425b868710663a343a787510d3a33846df88270afe2072343c82d0116186471d8821100e2044260910d081a185c22f8d068a8b4fa43fd4333905a0ccc56b87fe86671fec1998545101a1a0e08287d28a8b1fec199810127d21c148c584f1103a40b43f844ef8c3640fa276c08301920374471449f8e0e1f32230c7791eb110a6243857318c90986130882d08c210a4a3c87f688c3228c4804429a366120c40687fb0fa6021404481051b6e041419987ff17be2072130c81904c220b44098429093e022c230910d102111863a9870727d2118224fd1b3010e246c439848510f221c420684c116c21d343a18f91104110a63fd808b010e385c3a6873728c21f4a199d14127d10986199882d295210a413083c90a3202c46e887d08853191c214947919fa1fea214c54523650cce41687fb066610a4230d4a90ffd10a69f482770e0a462c99f87f08667020c19987f687cb118498f82f78f421cfc22641ad80920bdc0d6901285ef0f9422587a30ed2012424f859b0852105473f844b0f461da421782210a4e0bda214c3e5085e112c3d18049093e166c1108ce308510f961f2860d0c76166c024842f0896202c3d091191406283450084ef09da4c221f2c60d0c76166c024842f07c9127e0d680ff0b361a1c341849f035a285c343c0ff0b36187c21783d927e50bde9e08600835b06b46c186870d12166c11082f70d164ad431e825d14251a2e11080ff0c120034174956485ef39c417b8a0a8d0f5054343468980923f7c9ea859f0cea284c34486270f461df4a6a87ef03fa488c50046898cea0022343c1ad1419005e00b8ee48cff246c94c891c8a271a2450642dd9d6e3b5a141c51305060b72211c42303b519ce83586539dc60e14837463798ce280a23dc8fb08f516b674b8f8e8a6718dc50644d38a1e156c80a447580664cd435481c50b0d11a66c28d870cad0e7e1cf933088cb3d14262868688b712a46359475088910ae30286430c322b8a20bd2f727350e1e48d86b11239019ea99932b089100d603380351785019e0e4806686cf19cc8ed838683df419c0f78efe86c70414a0640af85ce06643ee8363015e120c1bb83668797334460282ed18790d9e329860901c64e5a1b1cd6b22bd02be173819900be0b9c05786930aea4f7c15d8557036a292c4e98fdb03c24a1c17990691a3207242cf8bab10da2ea2167c8a51051))) (q (ReplayFast.packedGroup 6 0x8cc225864308c30dac8e383d304120ba2119c36b00be08cc8f794c108c215b424844618c0e08cc8b684150abe15342f3832380a6113a119c44b046616dca55917e8467190c119866f0646471a119c44b04660f4a227c643264d112e02f84a6827f03fc5228a53027e291a21cc7e72a66152a214c0850f4601242fe876318c618fc53e43b5942e3f7c5474085810a01244324085810a01242148626810b02141da860f0c2201243138c49001219d46694085876a183c30880490c4e02146f18cc2810b0124313843920760ed430580490c4e002471e82eb0c1e18441818b05199630fc57b81c9010a46f221cc0490c4e312471744298c3a558c22a8009254e38f4452850a88072b4456681ad153902168c587a50109100623f85c50ba24972000c0011b55039e00080e684b7000412d43e98002487a1e8c0012699004e0008012823b000408e43a980024b3a1cdc001247d0b5e00092a080d7281403581c913a501ae0248a051fbe01ac304839b0f46113a035c52703b201240358bad173e2e8430691211426051455e8ba3155a0f240068f0f05ad01ae024806b08961e8c0a2936e80d7149c0ec8c5f1dde0414035439ba37e2e6450d8371a70227b21adc25505590cce02f857485c30db437142c385ca536a114c11522d905f624f8d588237149c0be81d715ce0ccc585817d06662a942cd85eb0cb202e490a93eb017e0b84161837f0c32190c293860524321dc418a86f30dfe345c1148b9903fa2b2c7cb9059023619cc75e8419074d0cce32c85eb02fa02e490a93eb017e0b84161833320c218642bd862f04ae03848e243338cb202fc1bf8f96858705f432c80bf179e2cbc2ac859b24321dc43708ab903f601bc48d42a58c2e171a0bec619102a0a9416185b11c7a05f4a5242c38c86282c53b8a790b2e350c1728a2105862762188d0330c5e380a170c5670ab22c2a163c17502ee500a152c84f284e190c1eb86051b410a1e3178d4a84cb1864ab18f73111e210c0548da310020994064421f8f5e51ec10f42859e3218bc78e41e9890646ca07ac28f0c9e1bec3b680a4817f29f40f480f5017e07645608ce515822f4458681c90cea311430e905918262e648df871507dd03d653e81e9017e076407a85550ae62f446748ce515262c342cb80a50ee21bfc1438cf905090a1e5e88b0d03922e64609831105c10a168888bd081eb29f40f480bf03b203d46af8ce919ca165c142837107510a166748ca11ee22a4c65f859717a22c34052876f0e764f6c49840f5813203d2090c1c91b9d03d630c87f91c76048407a859718822f3466d89af0822327207ac6191c761fe407a8121850a284a07ac0ff0c7a04845c98c3b12ee30c496480f517d504865da80ff0242283466d8cb914b226b41cd82870396288c0868b6882431fac0c28926817f02fc52384012af204841cc8c451262017c66f8bd10ade10443128ca0850b33746218c9f082226c2090c56f2aa235d49de8120817f02fc1368676817f181c6398ba30c32527c63789d30b3e16c41368c71169e02fc5fa830105c636a414293a283d3291c0f494c1054a012453a867504da06b48538b2f154a44445b642a59b460642108c5b1042107a616a82c700920a9443e8b93179a2f3c30e860f28fa1e8c3d687690e360fbc50981e90c020d2c44083d30b3e4d443348ae702fa1344a6342a580920ccc6068c0f0c1e0a9415a433384ee29d44ec81c90d5629da16ac61f20b20b82163d4c1148d0ad631187a3237e2e6451042a583922b2a143c61908224b2465c42838df2017c2484261820a2f9a12ed331217508ae24682a4844f136c26e87e4837723942f9859281eb186c187944520b22baca6c40d9830a2962066d1f1029a006414140a9813e4cea052c55b2915022e57d805f0b91022615d810f03321d042d64087865e47ea041c4c70b4e50a2000c26100021e8c041408589aa0a22000c00104c2020e410860f076900063fd825d0e061bb4199808501124fa4000808310b636fc34d851b0d3a451a041c00104ba1c0c1998087037a020c34d836b0a91020e12e8001010e1c0c9f48082810f1c0c9f4826108421d2c8df87690666021c045828f051204042ea85d70b961a54024869b0a6e448c1a5864f0da2128c44c4083839220e2000c0d904ba0004041836b03ad020e12e91bf000206f414781010512175c06c86ed010a02248b68083044e2172041c74b0dda021c04580850112128c327822b0fed000612e833301b200041b685490dda0214044881d1b7e1fda000c25d066600041e3835b07a50006041825d04c2036438193e90e961da41998577010e022c04280a50baa175c06682150dc606ec7d580150696012405480f500020a1c29b8f651ea623cc2c482d5094a3da41f48f6281eb020c19980cd042a0054043808b01ea0f447c38287200906ee0668dbd01060ccc10a803101de021c04284611a4503362ea808303760b1c15a88e301de033401842c78666020c043808b011240242c980ef0d410ad619980830786033401880ef0146479c05984ec8377175404181bb056a0f440668014856b022c044905d050e3eb20ddc08501123d7c1438000819b09840248333010600ac0dd852321da0784410859f01990296130825d0f521ddc3a58703237e0ccc041828b02023eac05285f308321b8c87682150376) (q (ReplayFast.packedGroup 6 0x1e8c8df89d32a4a4cfc2eb821100be146c5288a531436003452385bd149104fe50289ed14a202143d191bf0a36000c2a381bd1732286c001851b14a202143d191bf0a8e06f414482750422017c16282e5001a04fa135c1c313a509a67cd862f1f49097604c848a84af095c0548a9684af17ac52f8a130c3a2a0c51e8411125d02a6054825d04ae03fc134863d0482437c5094269815209742938257010a1e8c8df80ff0bfa18743b185970a82284c4f081c9205a0a245148275061e0034172898e84bb095c12e825f804e000c0678da31aea0ff4a09425d84ae02143d087a3015203fc2fe8a5b15162a24507863d0a2a183c3b192ff04ba0034512815914d109765078a750816212c0868a2484af02143d6871b0422033412b861d07de28e212bc0850f4646fc05481ad04ae09744ef89f9205a44dc513425d84ae187430780850f5a1c6c0668e3d20b20bac18e89d1076e286212bc0cd0152187450685b11c7a170c33482eb0aaa12fc508860f0c461eb438d831d146218dc3af42418c9618f419f8a12832f11c449e40a9872a03342fe861d0152012404287a30f5a1c6c02f824114620fbc12383b1032e1d8a120c05f01520e5404287a3009217f430e82410a82091c5798762848f12e47a78fdf18a5090604287ad0e361e8c06685fd07de41647998f7f147233b44f5415793f227c40ab89ec843b16c42e185bb04ae0b3c28586850665086624790c88153368c18a861d2ac61a04726839501520322108c5b108961764225800304210646143835e82ef166499f8a128227451c7d5836b022503361a980cc81b719b41fa866a819b19d406d80cd043a19640c8837f017e18fc2fe808504da1e8c8df8177096e15043b14177957614ca06dc0db03210336136830105c6064410e82411b5205dc066814d0056086406d830682ef09b41208da902ee4c82120c3012a2e0bf20c8c26d1e6a187c02481911ab614bc0eb93c120f906d612e81b483233fe40c8421da6420d4c26d84dd043a3fe4113421d85ce4c042f2821d04d6231210ec66b04e20c220faca290b3227a20e7ca130b32279a0e3c277038e4cfc2cc89e0838f27ec4f889ef1b5a27e20dcc04901fe1aa45d992bc80230e64008419b8c763a52008c19b0a7e00420cdc01105f246ca010c917049e274a008c56d080a15b430d863108aa0044150921500be54ec0138607033623c470891d902460adc17592492a3e170c5b786490b3e146c6d981f5004217e41a5951101fe101c13481b9038e0b2451887330861071e43b88ff26f106e651d872b06a9066e00893eb004e066a0d1cfc51d4e0e447e5419b8ada474c972416388ca3d148518a70802300440b180030bce0e6402f878282c70e64001826d0b7e157c17c41598c2e4202010c6451ae224e2008c0030022350c1b580210a99033e0ac80cf00be181c9c584de82b3536c067c0030476151c2f3805f0be6033c6ba826f047e056426e933a82b335d48e08070819f232c972408b82ee1d5203cc5a100ed00f63ad8a08804309041ed40038022000c2a186071e01002e30e84a4800f46b4263400380160b0c02f826d001609bc001854b0bea008410e851d066e179c74593bd0ada00342b7855500f20bac8bf83d5008a001c15d80890926172412f8295293a4eb2003c0030a96002c10e851d066e45fc087400386d6001c0878002800f0b0c005400380160b94958836f06ba22e46f9836b0a7a15b4136826f043a15bc02f802105760224045849304be000c95e9037052a248c31b800728310086172913526a62b940cd830d05b5002e2b780210ada0a0c02f85c9092211fc26a826d0b82147c01582470576097c115800b21964af2010c16307b615b40b182830ade017c2e48491277a09b423f85550a4e08841a5853d06ba0dbc8ed84d52a9e2d0c1188da307ae00841e0898b109e06e422789d302b24714701803d0346073c06740218b9203fc935915107ba4d4c82d84a30042274c61b889f2106275a010c021116a2f040ac91c51c0643d40e384f5012d13562b7856d2a8a13462e0823119a90a0e2b7856d0505131e2488fc882c708fc0b144a3a1b61c3c45a447fa9b6128c23f44a789ba504a251c61d19e6368c2e0849f87fa4d4223fc61d0b8208c411f86690f0e382a227c2bb20c910065cc8a2c86ab24ec087937884cb0e54132435384da009a19fc04908010c8e31f8dae860b165c7ce42f980be122a0f2c7e720e1050630182f8817346842eb881e80e335d412b4027804e017c1198570809f03fc52c8a0d144604140a04027893e0c54027802700e211fc225861d094623f404080b5062a187432186070b821f94962866907ae0f6c0f2833e804f009c01282f30609013e30e847f0172150c30385f7089e013c1ed40b98bee17d4253805f011e024c25983550171020618a80c918b24faa038c47f0c3a19dc6f88233062a190c30380b701620c5ca0984dd02e205ec8c482b700e217d404084c70a860c8c0b48352898f17d4253d1830a95020647c80810a9511fe30e8405054211fc252c3170d5a504a23fc67708fe017c30e8df10466172415d90b688ff35d43f28405004a4ae423f85468947017c30e844b2a7e51141878aeb26a223140069168893f017c1198677091111fe2fa8305860a02e2134c05f04d1093e16e838d16b20e441278ea68467) (ReplayFast.packedGroup 6 0x13ac0718a7b019a29f40a4815316d62cec6f08aa482a7038c53d80cd14fa10bc53a4149965e06b45e640d38426038c53d80850f421cfc0668a7d0c1a012428d94c1135205244ec80d3056a070c5ab815302ad034e0718a7b019a02143d58a7d177e034c5d8414981c629ec02984eb019a137c1b5911d02922f4c8d7414986d6038c53d8477010a1e8439f87a3237e033453e91df14ee0efc8a28c00824f29d47ec90ce823709843ae40e38236038c12e91b28237282c07182b90e1a00442f584df00a6058c4ec892714ea01bc0e48eff0fce419a071c3af00a646cc24194a911ce0ae40718927021e01bc0f5811a823f041452b411b9d460e7c7d840e39e9a245c57f8ab915e24b2456540d384da37ec33b8052814f072433240a38236025e0088a7480e707140fd40698702014a01cc09700e600e430386050c12029c0eb80691a422c6ca7c848f1a75025e01c80971092034ca18409780e600e402986070c0a182473c8391071e3a0473e8489014e170427581d71d06382407183e3006e025a039c6070442075c1108073014600e430386050ae9038e01c80e328623582071c039023e038c73c411f8072014c3028609071e047c2478e7c823f00e4071c84901a725c41e940a38072014c0518e8f1ade01147408d4112e20762051c03900a6181c302804916363544707804529e501ce069822100e6028c12980390c0e181430480e32506142c07f85c91a22384c11292b51635038e0a4803900a618246ff8e5b08e22bd45d040d3807232ba051c0390c0e18142ab407380720254a188e09044638fa01ccda30bb6178c01c8073023e0cc419482af056209541a3812280e7038c63c81948073058401c80a30c12043c30385db0bc6181403982bb06360c9415b921301a601a46978d1b057e349c1178d21014e4f02069c6050c1234540709361168a364a051c609021e1814039829d014624c474b8d791a2a35cc0709361025a364a051c1e10c12043c2aa80850f521b7c0fc89170b0e01a468a40739a5601a607081170ad60f6a01cc609021e05842aa837f0c0e181401c81e100d2246c48b8073266a072414340738c0a078432a8d7908d22fe414e831b050e35cc01b818880d31824087865500d235e4234812b053a35ca034c127026207546ed40398c12043c0b0837f0caa181403489311236028c2758bf302e635e42348d8b01a600e403982bb0d1a0c6c19286cd031e056c6c441738c1202a4303933511fe10bc05386a88147182430289310152246c08786070bb6195424681e71cb6364c99a88ff0576245c1928de1185e2472034c0690c12043c3028173014612340f38ded0262364a0b9c5db0bc6181499c92bf0575028e0b0850717e618140bd92e302e6006415d80a704e2028c1ed41739bb61954695826902621efc23441618c0a058496682fd05b5058616d82fd02e60b6c302837f0bb6195415d8325009202146fa87a30f5246fc36f81611b6a0c04135903f0cfd058630282bb064a39bc3038655053a048c3df8e3300324f3c121824d22ea38646a080d302c105ce30482db01520dfc32a85e118f2047c17e8325009202146fa87a90dbe043c121830102e605ec2578e930a0e058a180c5db0bc636d415b826b09f607840fc891685fb0124730411f818a030c2ed85e306620ca408f82b085b718143038609014e075c58d810f1d2e35f2164c0c5016a342a134c2691b4d0a1e49889171a1e0212135c655025604946a0867104850526303860503ae0522134cd2b0256376a117c607045d07661c28e7483ab0a746cf40a585da344a029c053149901ae774902502563fa2029c2db04da0294309805305b60a1c035801114962e9c4e9850f0ab607641348a130b2e15940ea8b4b03fa0d62134c06b13a600445259111149d076605280530b42293a0eacb9116950296035826b03b22eb4301805319120a1c0ea8597014a1e62029c053059102963b680a513a505161758b4a80a70b6c136814500a628ba0a2c2db028a09b4517414593a605141348a0485f3140c506426980d60044525831b05b607640e4826905cf140c5568ff684d3291418d89210332381c81184631491051603580111496156c50281c900d6051418d89210332381c813862f203d05160358483021e0514134405393a601ac00893cf05ce01ac0088a4b05b60b9411a8a45140a286c0de850f0c2640b416f91a50dea0d2c2cf884b02b2331c2038053088e290a173c06b0c8a350a16bc67b05ad0b6e4e982db14960b9c594828703aa134a173c9d300d6004414381d51496156c2ef89ec85b7004403542c994a60766035801103b10a1e5028287143601ac0088a4b04ee274c150c64f014a072441b4287850e01ac3028370850f281403580111496274c9e987710dfe549450d806b0022292c9e987710dfe0714147855b295228bc1ce8c9902622482135c011149504fe317907880d7294409f806b149504fe02f828714960a8407f813f000f55f49bd8006827f04fc1438a4b054203fc52880850f4646fc50289ed1ede0404135828e8543294409f82a10bfa075404287a30ec6293c2cc89ec85430a1c525813f0bf6293c001826d05420b162488f4a854329440548a53143628bc03c8a4c852b21246a488de827f04fc525828780d62942141c3330b8501ae0358920827f04fc5028a51010a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cd45aa86a925b227ba14fc9ff00b218e422689f0853b01645b384c316c50a6e58f805884e34dd450a4233a8060a4414c8297062e51142f5862f20020dfc30c8df1002201443218dd7047234041a584410876093c119891b123a07c44da82df136d099622c80528497180c3d94237801a01620fcc2a72a9506c685890ad0936402a028c011036209c43178051090e120c1328d7703ae043c83084751f6106c600882710906043c028848700a609940eb83a303624f8c0d1933504aa11d42b390748363075c087824b266a095423a856720f23bac1c2906c80a35294138848700a6499c02882390321014630c827103f217d424394a5288a120c32180111d7a06c427b805106920f5a0fcc271090e186433694a5090609941ca8643053607e42e0936483f318bc148815303f208dc2a38ebc8537190c30c8271090e120ca52866d24ce014c1ca819105360a7414881532266006420f429d84e2121c02994a524ce06449c39364853709c42438053294a499c63d8190850f0184519427184e2467413283950b622182138c2651b86142a135d07120de0e0483542699d86126c78542558b0e245a0b4c1690756014a125c2552aee092c7544255877a3aba129c8f70a15087e1ca8058807300e410f42438072246211fc0391cd908ce01c86d2845f00e421e422580720e9a111c03922f5026e01c809a841300e48c441f9807235b20f5c0390b55079601c938a80cb00e403241e180720aaa0ecc039118506ce01c8698836300e46c741af80721b12078c03901e106b601c8db8835700e48b2418d807237320c5c039197905fe01c81ae82c700e432b4153807217e20a5c5ff02fd03ce5168b09144d021e50e81051401020601c9564809b02143d187a1237e4464289818d167a0a3c5e4401580720d84026955b1e0e45c40a981170ffa1204197848501420f4c04086e3002a0d5c0c580ed04da0aec0cc85a51186187404383c1001a44bc0a580c32aa5021e26f81631d7502060268f07022e0d843fe8481065e121405083d3005636eca11916d0bde2d4c6dd802b22e2045c15d81992672048c062926b047e01ae01c9160809b07641b08dd900d645b4783917d1cd6191c0c5804d23ce44ba026c039009a187448c406b80d645c478394e924d602d4902803900d63c1ca74917124d602d4062808d01020d840d581531a72111c2f485ef035a021c47d8edf0561021e15d81b280d70d8478383d3022e01ac3bc83ac80d70d8403581b1088e17cc14d406b80723c1c08b81b103c2021c322804d00d6331c2c780f301da11ea035c0391e0e045c1b0955b07a60f1c0268779075612042c281530c8a0cf42fc861d09be0cbc94291e7284606ac70883032782058c03541e186c20f4c1e394c503ca4ca2043c03903620d8478381170c8a07540f08e9f088e021c15d843d100a21420f0c1b103c107962f9833d17ee163a0f0cf07009a0d841e981e10b0a40f20f0ccc70b1e03b415d84cc83b319dc0eb41d58c8a00e44ca41b183aa06c401c8361088e5314322821310be3b7c21e41b186c2111ca62955b036200546cd80d0836300e432281b11b8d07566de8f0682a717dc45d804d088d052e20a91b702a64f24732814a835b0cdca7441ab8f7e048c20c8446831f5584721820f085a20ec73141758386281a0b9c51b0b824e120a9c0df02ea12ba093cd4b00a5047e0338f191e5a0de401f8ba481a718bc35140bf88f2014a053cc571165028e5e591a680b30164493409786a2014a02cc059014e028a02cca0b012e02fc32c80530146436401c80d3012e02fc21789f3053e295c9fa805927024e52069c09700a6028c53d80d305e9025e04b8a7b06fe028c0698a770aba047c7fe83332a91047e04b8a7b0aba028c14f847d1416047c52b93b70bae51241a880a780be29d204bc097014e299423380d301460dfc5908a77216e282c2ac89d900de07240f28284814f028c24184551416276452b80a7012d028e5058153024e034c0cc80a314e6249c4ec818502e603fc69c823909be058c029806f1db505ce093801114ea27640e48a7302a6249c0c280a314fa18ec0c794cf1d560a3c51085970b3646fc53c817313e5063e5398153124e061409389d9002229d40698199023e34e402984790ace01bc11c8edc82e71c542c040a38146049e093815381a628d2093ca7314f6054c09381731442034c16a8a7d010a1e8488c8a75035a27cc72191fd14c905ce093821114fa146c50581730606451c02981bd08ee1e2c3d187a1237e1cfc14485d714ee29940b191b882e7049c1088a7d0a362bec029878b0f56295c6fd8a64824f054c6af80850f46049c51085fb0412009c72481730ec629e42cc89f282e745fc07f412782a628840698a0b05aa05cc327812682e7392404287a31abe1d8c53a859714f1054e5058153037a05ca0c4c6ff0f5a02120a9c15302e72e6437f87ad010a29ea0a9c15314f50586119847f1771054e77880e3009202a44328e4114f9038e02486f91fea3eaa069c0d314e605840a980e314f602143d191bf019a29f40b9842f031254944ec418980be30320b9c26d13e5058601c932e82af06ac7088d3082a709b406980e314f602143d18769141a017c1be414980724e02069c26d09d6038c53d80850f4244640668a7d01a600243148a79161229da069c21301a6) (ReplayFast.packedGroup 6 0x10404287a1223201dc5118a2d145203cc2628a1e80ef0024035805d01c6010403c8003010a1e8c8df8b99037a151c28687a100ee2a54531815914e101de054806b0012038c02080850f4646fc5cc81bd1c62014c0cb805d00f2000c2a6834b0a8e14340df82210c9e1e84024860d109601dc51887e9146501de04287a3237e4a646308dfd1c4201dc6ea84990f2e0bec2bc4079810a1e8c8df81f52a4a27ec4f589ff00f227e2020c0e301520024035805d01d217ec32780850f5a1c6c3d091190f461cd48df804929820034029805908e240c496c8041069a073c08181090b3205dc51e882315322a0c13c8187063a0fe417782f107d104264fd89ff13ea333c4fc40e9801217ec07185d313de166452f40e380d602143d185fd01c610a43b1800d1849038e00480a9010a1e8c8df87a50bfa03fc7b785d30202144c19180a100b1035e00a82c48153017c00440a18012005420a8d5b1f910026035804900020284547800914d2035c00080a881af31243d0873f089a0162054c00d144a283c9e094fe814301ac025c001151e09b40a480010142012c51c40a180022892035c25f014201aa053c6a7094e0322050c0010152187c534801500a62a242ba8e9116a101ae0008a8a80bb0174053802713ca017403585fb0141029e05085fb00b901ae050823700d6029c06b847700a600544ea40d7814e01ac26184b700ba028415e8e89133e50f481587a30f560f8c128874b0ec2461406b815b01c60ecc24e84a1082604f433c87ed0239038e8bf89d4814f01ac261805d0c1a18ec2368e2920560ecc2cf913b0092278426789ca814300044ee89cd014202143d191bf139e2e640de80e2814302844e689cf014e183412a928e814f02a44f240a180d611dc029868900d611b44e68ac7009202a4035846d15fa11dc029810929fd01ae02e805f13b5017600089dc802745b402c4001814e0524050806b00a6000404287a10e7e1e8c3be91bf0ed201240538221031e0684327834f059607340d193250696004c074916d04520efc004810107660a2c2e5827b0dce0174228889481d3004c0d180850f461da40358053294e2872009c1a3010a1e8c0d0864f014e000402482cb0ed24c941a5806b00a6529c0e081cd069e063c32384950e0646fc94c810122da02a40d58a311012004c94c80e92a96298a009c0ff09d612f400941a18342068e0508001010a1e8c8df8a2921be2e620d0c08504161e8a0c7c0a100d6014c00080850f4646fc3d0805909c6063c5cc81a103460a9c29493888347068400080850f46063c050830514d9068600080850f4646fc0c78b990392016405087a10c9e06841538f4d0002261c53541a18a2227820c7c001031e07244e7418f809202143d180a10ed24e7c51440a185360284322806b00a60004053861f021e05240b182390342134475881a28143187c14d82bb00d60124053917106f2191402981b509a2471a040d561041e10b40c78521205e0f0c2d983f680d70054053808100d609b40548001014e02844b988ff0376085c17582ed1c86021a0ddd41914b10286087861f057608aa035c0810c8a005400080a9010a1e8c02480a70c3e01ac0d582bb05ce028431641a1815225cc47f804b010f021c48e40a1821e0d2c1d0859504aa3eda040c015000202143d187690092029c30f911b029209b415d8081264a0d2c8ba862d0b4a058a040d1bf257a4dbc94c81c9159d012e720808480030a6c1578a0d0102012405385270c3e368c00083c9001a08340d082b50032028486b919b03764c740298575080e4a4c02b804b0ac60db430f883d0912428455a42b58c8a37a44c58831224e01ec2d18df7236e179c063824781360ada000c29b01020abc05385270c3e00040aec0a90b620054a2a400180b2283404287ab0ec21e8439f91190092285c10b8b3d05d609447218059141a2cf45e98af7048e014c00a883d230a267c0ae80d7000201742298874855f029c04086810536052455682ae841b0834264429b84da029a040c0a704da0a6c053808103ca0524157429b809202143d1876914264c941a5862d014d091e02c829b048e31dc5c3429b98ee28ca123d3090dae12fc5bb8bc0842f02143d0911900921e9c8e1944f0b3e0a6a053c2b5014e02143d187690092033429382bf0b361f8434581d71426085c8a98247002a014c8af82392782194c29d4247a18e091a15fc2b513f6149c9e089e7014e084c04287a3237e2e644f442b5809202143d18769273e149c9e0422f8bde08ba158c4ad00b10aae9e48058854f184483d40a7854e0ba4053852700d61502053c2a705d202143d091190f460aac05381cb056207942fe912d0ec61c0c02c89e904ee27ac4ff84972a790ac615382e90101029e15382e9010a1e8c3b48049014e4c940358a12814f0a9c04287a30efa0d2c1588a131402029c4f342b185d202048be82af940602143d0911900b2285c5008c5b14110aae15382e9010a1e8488c87a30e0646fc3b48049273e14d42ea8289142602045008a030956285a153c2d5001a0aac1538059002a2d3404289f105ee27fa155c2a7002a014c02480850f461f8448d847d001a012404287a30fc21e8439f852700b20ed42268a08848f01241238428854f02143d18049001a016431f82a70b361f844af8f4f25690a9e02c80850f46)) (q (ReplayFast.packedGroup 6 0x89c33384bf059e03fc321848b0446086c15b8275005234041a5804f02a6050c0a781dd0065054e48d838d03ba2ac45cb855b1729050e106802705121bf439d814301fe296c4e388671349050e10682890df61db49298256809f2834511804f129e26e41ef89b4805334fc4a0401f819218746798da3059e04340138bb52002083407f831528260c5c68b801f052e0a440a9842b0285007e0eb86330052073c00f414381920c5430e8cf31b46504c18b8d17021a009c68081d705d64c841678bb5200223f42e1820d01fe190c04282910316054c318820b08aa050c25a813b042207c448b82010be20ec42088368842328345118abb0f35082e10680fd06ca122a100cbb501fe245c347910f04221c9455841538192009c0eb941305d6083499081bf009200a40f8820a810b075c3198943080601340e7807b04020212086cda304de187467986a7094e213a064c0c90452170c2db884f0626129c106810d019105361b3805281fb16dc07e40db8b5e0b3a064c14d2a7e0c5430e830f01b64004a228aeb01920374017833707ad053630e830f20020c5413e82f327e20adc909920881fb328c359805281f7053407e80fb02a508a616182e52601080e7668ecf1d7e080c769421d83ae2b146f99339006641820a9d18702a5086e56085730c320044321823f10562e345694219a78241820bfc17f0845085e0e58b990df61bd43bd926504ee0b02108c0ff050e28c2106cda3072a083430e83151c9a558c26b80c8841b4a9c028861d2ac60872040c26f0101082e8878078840b03fc066c7d9119a156c06641f780be07d2000c00104e107d60008a8c8113000404441df800224c203ac00100e900a6000802883a7000479e41d180022a4a0e7c001163507360008c36838f00045f241c1800225920dfc001184506ee0008f708373000428b41b5800208120d1c0011d2d04660008118834300046104197800246620c7c00119f106260008888830f00044764183800222fa0bbc001181105d60008bc682e700044f1416180022a120aec00113f9056e0008b9a82b300045c7415780022eea09ec001164504760008b46822700045c1410980023142083c00119b1040e0008cfe81e7000445540e980022fa2071c001147d035e0008a2a819b000456840a980022a6a050c001160d02760008b36810b000455540838002285203dc001157d01e60008ade80ef0004537406b8002298202ec55900a501360008a9680970584067800303a2074c2f68f6f0c3a504c45d916f072d012600080270a2d01061ae81de807b105402c40098c9209f40a94001801200f428d8afb007a0004001803d00be0004136805d00a615a4004803d0afa065c30f8218807b002430f815d00960006000803d141e0124004803d00ba146c108805f10ca1e8c39a80410a9216d48a383e10696014c07f806b00ee01340ba903108620164203807a80ef2ef48bc8bc880d7002402085b50a92146c43f805f228e187c244805308724712026c03d001201042da805f141a146c02991470092084443287a10e7e2cd4595846b1659010601e805f141a002428d8e110092084443287a1223235c4020800d00b2285c1f28249167a167c3c890ed175e4b54a034041809200f4004821100be21943d09119141a285c004952b0792016428d8b3d0b3e1e44a9b925e807b017401e8041009a070c000933503120a3a026c03d000227da020c03d000227dc01e81d7002a02143d191bf0c3e15d42ab800900ba070c834828f0082338c15d40418202343400a821b20e900f601e805d0386002410880850f4646fc14485d700be0104299851b080216f402c81731bb9010602f8009042200f402e81c3010a1e8c8df828f0202010428d861f001a530402c8053009a0dac5bd8448809b065c07f805d038602143d191bf051209e413d85cb0baa0a3c3d6871b0f561d843d487770dbe1cd4024804d14822a544178a63150e0c7419081072062061c0fb824d03060d341f484f90aa1013602e81c3032e02143d191bf0512175c00485bd05ee299a020cd35001100f601e80cd0012146c02f808504261e8c8df874b0082451c1b5952b22fa0efc14e83b300b2429c24e4041807a033404287ab2982014c02f89ff13ea27bc6fd89f0807b017c02480090a362bec029821110ca1e8439f803d06d645f414f403d81fe21943d6871b001215dc00089ff13f227ac3f989f518c6020c0c382170b3a0bbc17883a88013010400480a90141002601e806b00ee02143d191bf008200247b78113020206f41478a16807b00f4026826d00f1013601e826d00b202143d191bf008202a4004806b1ede044c08081bd051e0134a5d8a1280f3010401e800904fa488c171881705fe415ca48946b056e179c0ab914680ef09b401e4041807a002404287a3237e02a407f805d008201dc0e18241051e09b4a608053032e06e203bc041007a09b404287a3237e02a407f80490bfa27ec31e807900ee071c3b1407980d600f413680850f424464054800d0212016203bc5fd03ea1d8a020c03d001209b404287a30f5602a407f806b0bfa284c020809d16562834a6080531bf62cb2020ca1312ce32a459c403d80d6010403b8a17140202a40428077141a1e8488c803d1405001e00a800680ef01ac00480a901c6010402e861f00f2000c06b806b0152) (q (ReplayFast.packedGroup 6 0x87c074402381b6008a0c5cfbb03a1014e1fd805283130e14029406d80da014a0c3c39100a5060e1c4805280df01bc02941798ac2014a0b2c56700a5054e1c18052828f0e2c029414388e6014a0a0c38f00a504862338052822f117c0294115892a13a2086c49523e103f624a91d080b312bc02c40fb89620162079c4b300b103761e0805881b70f2402c40d5828e0162067c3cd00b103361e280588193136c02c40bd88360162055c41d00b1029e3238058813f18546e4408d81760b22042d561085901c681f8164809f180c26c40498976096a01bc00125c900a61d28d3c801b00dc106800d00920054029804f03a200dc327820700e207d404280290226041c141859f054a03a2014c01503a2027c25f808d002a014c2ac865d0f8a1da444080292735027e20a801500a615642838e772792449c1d98de5009a111c2d08b70810b00dc024801500a6074403881f5040e02a40e98085011b167c141408598aa1f2432e407180be00da006c03700be00dc10681f5009e0744054800d02ba01dc02c8049002a014c2ac850f0c9e132c20680830396077c29a883f1f21013e0a48049006e005408c80d708ba02a402f816304da515407191cd05da377a024c173006e07dc027804d009207140ae81bb02320792027c1bb07922ab433e4049809206ec01b81e5001a035c08c815d03fe18840714049806e06ec1ca80a8806f00dc0c780ff06d645f40268415229a0404013864f001a035c08a81d107663d743bf918b2532020a01bc18f001a07d407f818f0c9e035c0b98083002a014c2b381c91cae1b6c014cfe10099009e00080a88017075c10c40018002002c0138049005217ac2ba40298016190c0b180490002009c1748575288a09f4187800b009200a40008027062a18743218f97006e18bc88283410952026a024c001004e002c2b981d103ea01249a893d505d60574071822d02e501260058001004e15cc0e781f50052013430e85550c86167c0b1876703fa0124174830f288a4824575800d01f50126014800b0ae601342aa8001004e07d40e7859f0ece190c0b181d1009248643b886ff05c6071c025cb9901ad00de02981d7006e37cc9e0826a806f075c9e091c48053000482c867503a90006000864302c6187477a92a70b62127c11883ed1b61000630e804b006e0004679800b000607d46d1800b0aaa00a424f809f0b3e0f6c88983d68003083401b804b031e002c00181f50aaa000201bc149009608341368199001615cc02980030aaa37c4038891d1236245c13b8e57009e26d401b89a480e3002c2b98df1041a09b40cc8053000601c423c80850c6e0082042c00b0ae6014c106800304da37c40388085001615cc029820d04da066450c8239030a0c42042c4790332155413b804f004101c60cc8555141a288c13b804f00e233047288b00809f31f472884fc809709b4005820d009a15cc0298df1033238dc025804f198a01c62338020809f013423c8020809701344dc89a7006f117c010d0330c5e411a00fc55300a5002e800801f00b203240058011004e033c1368d7503a2013413794130a2a0bac353818301e606240c3831d081a185c42587128017400400f805901920c5430e820d0042002c01b88e70c6218cc0eb8455250609cc90a80e10096013c52d8071011a04140428e991445023648e89170d3e2542042d2db082209dc5f64071983e2704abd8cf0809f03fc31f804f128a01c45548917162a2b742cd814080e303fc31f808500e22cfc5f7814b12dd01c613b8b990df61db40388b5d25b62552038c59b27a601c44e24085944633dc4318b72809f03fc02781c9010a288c52c8277042e0a344a740858b2e18fc0389157123901c631f814114620d8ca30404f8b2e03fc31f8917009e09dc10b8aa125b62a9a027ca2302822b0a025c61d200208344738bb501fe007c02c863f062a190c5068369041245a4a6c81f105d6443c55840399462052c59540378016083401080ff2002007c02c863f0192074402681f50092073c066804b2919002e1069001003e013c6ba9001003e002c08b933a80170324137861d1aea368c353801f00420c543218209109e002c13f8275058e05e4318820d09160dfc800803904da067432c821b006e4004064823b03b643a47608ad2806f01c427e891704aa080c7c68f8b05ba3e2406a80371a6d01c605e86371c6e23840908c7c8043400400f8d750042023499d4021a0020084064861d041a35d413680db003e213c0bc804f0c6234e40298df1047206445ac844109fa18dc71b88e118fa093c2b08e571239013e0fa804d031e2634000c0012919008601081f5003e083402681cf031e52344c681f48097156c03d4021803e0c5430e820d0c86239c3188633200234e490a919327d6088c0298df10472138468082330882008200fc0c9062a1874106864319e6007c20a92c1200200a4058804b059e345c3f2826f01ba30b404d8085057618c469c822300a637c468084410042093c01980ab0ace15844df404ba5820044013826d009500a630e8cf3062a029a00fc61d20020c543218da3003e137403880dd0052026c60883d68053170c064810d20020834013859f005207440df804d009207d40e7820502b21bac04e4029841a032430e9001021a009c6d18cf3003e137418a8d170b8603f422a807101ba) (ReplayFast.packedGroup 6 0x46cc24291db0022002a054c003236602a49c380030156004c05491b30c5e12140f4800105b2049c424837b06f203140168903036102ae00191b3090a02a411e83790c5e049a054c8e7000502860a38f168127024c0c381531e11024e0498f1c812b025404e80a10152051c0df8ec68153439424d90108143061c0a98268813b02740c381531e210276793814721d502560ee864d031207c2049c18921c5023e0e4854e811314aca07408381e25442027c04f2a2626f2027c4cb009d01e6463812680ef01bc77b405f94620364491404f8986268a026c5730005009e0088002801b000c00880030bd218c4003800d0006006c01e85f30bde17a48d981990c6a1a1c094829916be11241a580268083130c5384027800646cc0cc800105b2009c53380bf110e0082013c121004e288c50689db14fe0b7c540402789823f5482881311e5500361708168800f000c2418007015e142a003c0030022000c24181e9238e17bc6428dbb04a638142ee4003809e017c006804f000e000a006c04f0082009c0ad8603023a28cc000805f00ee04240e8800d09960b640658079009901ee0478092804f009c03bc04f00060dac0fd80a700821182013c027009e01dc32c815d0b32013402f82d9020601e60278003008200544d482bb217101de03c800d009e000c1b5863f0002017c2e9810303a2152410381bd01063aac12581010e7e112422a80eb00ed01e6013804f001a01e40bb81590c2a103426586031eea03042cf83b32276068203cc0771bde180c041406b90920122027c04f00d501d65e28e5280d70004054863b02ba020c0fa81cb0b36003400180150aae1f62030cc9703f212fc265813b0555013e0018015000207d40208149009e05940e681f5000600540b28001027a1554001801503ea059405086150082170c2cf934100f1013e0a480d70232020c0fa804f0c8a013472b8172809f471c001404b807a036c01d80db0091010613680410a4a012a020c04100be000c3c08e348097000c0208fab0006010402f804b0a8615bc2488448809701047a48002809300f4158404184da075c0e78049042601042ba85571f8641d2024c26d037201340eb81cf03a2000410381f503be012400e80410aea155c8998eeb00de04f42d08f82809309b40eb81cf008215d42ab837920e9010600a80028063030c8da4003821e068c01880ff000612340f38d9500d6018403b403180be00c4136804103ae073c069810f1b0206b2020c04f009601240de94210002000c020803100921abc1098030809f0124018826d059a03fa025c00d006209b4025817505c6000407480492842000c0eb805f141a0f64711404b80925084018826d0002000c0e8804f00ea012a027c1d1009e0004074863b009206f400181f50aae3c4a03ac157006209b400080e92842000c02f952b0a3628340c880da809f00c41368049009e098c0eb404f83a200c413680012842000c025c04d038e01d48ca4049810605cc018826d0092070c0ae4049806209b40b98e01009203fca10800100061e4c3b1879923161f143bd804b02ba02a499f82e304ea084c0ff804c809703fc00188cd01ad01260b9805f033a00c4069810f1f3501060da86510dfe012a018c08900d600c40018041031e00340ba8409253a115402f81f518d2062a020c05f03ea5084000800300921bfc0208641001a1942024c049253204140ef404980be07d40008041815218ec0068031000606ec06b81cb008100c6071806b006205840418001000602a431d879f00ee01240544031806200341a594210006017c0fa804f013a01ec0c783db0ca202543799318809f017c0e781f5001a068c00080031d5618ec2e681c12252044a018c001029206d4041800d0006035c05482ed03e5000e00181f50b36057400181f50b2e0134322811902c5000e02f80ab017a00c402685990106057403b800300d60004204816101ae02a407186150eb6013c3e240bd806201342cc826d02b902ae018804d0b3201060a4815c8063017c13184890b92000405580bd00820de4102851b01b6164c10a8d710c8a058c16881fb06de00c2102c10305b243f205ec06b000202ac02f81d1040e098c2e48077010605840ae80a901ae05cc26295251a122412055c05f0006098c8c785c9091207440b9817921fd00c605e80f3015600c20d8c193036206246734203a172403424d90b2840342ac0c48ef683ff48ac0e841fb81b60f4a0e0c0010c7607020fbc16b120507c680d910b0936441a097cff3218604bc0968efb24ae40d20f2c1c903f506fe790849b1e4d06ae73386f48127024c0794041a3b20102067c117224902f605e80cf01e5064e0df90be8177031405a80bb07d5034e0c981e501a606ac0c9805f08ea075c0f8832b1d6241820f8c16301a7064c0f2805f014e190c0c980d327be01fc122850681a7068c12a9335236616940b280d283cb0ebc0d1419383d209b402f801503e2064c28c884903c907c60f481011a1a005402f85071aca07960f2801503d209b402f8239039e075c36a81ac83cb09b40e781d720c1077679883931d9107568228ed5030e41220e9c18704b104967f98125206906fe862849b201d06ee2ff8662833b07d40e48082832f045c70f4107807a1112081c1970206130408341918c761ecc3a4890b0c2607420c7c63b0c7e)))) (q (q (ReplayFast.packedGroup 6 0x4cac04580a125e24372069c00f040e034a050c0a121f1081e028810e81a70044007932b0e16034a041c6a50a7a020a102c0eb171a0de204cc09906e500e604c80388007224400141ff9dba000a0fcc285000507d604c905a83e7026431b41f1886e000a068c09901a107be04c91ba83db026447041e99c2a000a0f3c0992361078e4c4800283bf4e0c00141dd926e000a0e8d3150005073e04c8660839b026463e41c781321f720e0d4f1000506fe65d8002837b026434941bb813213f20a7c099029d06e67278002836b026443b41b18132221a0d7c099232506b604c93ea834b026490a41a3813254c20d0c09927ed0676a518002833338ec0014195a6fe000a0c9d1ab000506466528002831f0264743418b813246da0bbd191000505d6243800282e718c400141718c56000a0b7c61b0005058e242800282c30264626415f813228ea0aec09915b5056e04c8a3082b3026451c415781320c620a3c099188d04fe04c8194827b02644bd41398132247a098c09912f104be04c897c825b0264558412581322b7208cc099189502ae04c8ad8811718bc001405f8132313a028c4830005011604c8ac28023000c007861b1c76043a007c003008a15cc0018fd3008a057c000800f0132066443b8f92801f0264001800f0232011401b805f0812004402880ff2376464422a84330e7a1cd437f875d22b6144c04582e509de026400181190022014400780ff008a00dc8dd919108aa017c20484330e6a1d748ad808b04de1cf437f85131b4633d42e183f31f89022e0eb8abb1f4101460018099008a00dc8dd87f8801f000c04c8119008a0144055803723761fe407f805f0cb23f4c013800f1fa2368c6c880311aba09cc8c888cb0116115406f935d01723ee41e580898a5a0222028c0031fa60494013800f1fa204b40288a6b0ab63342096c099025e28cc0968f93030a0004664412f800226aa096c0990349049608c8045006e0004092400f8232011401b8001001e04964f280ab0132000c5198aef122e46eca78919101fe2c0422a811b1d09003e0018045002200047e981191b2204940078455090e03fc52c8cc9198202ac0e480890171003e0018fd3002212fc08c8fcf0a06003c2ad8a6a824b026427581990132221c7c9411980065314022404799a2130c66040459f8a476c00181191fa60ee47df81831d523f140228046823304647df814704723aa208cc5551f8a0ce4820405f80be0464001407d800615543fc816480bf000c52a805f14b202ac01b94f113aa07240b28923024201bc03e87e7027e1f3a08cc01114b5017e04c84eb0232017c04c84eb01fe28c420784fe8233000c30d84551246464405f40ab940e000c04c80ab006e246c23784eb01fe0464317812514663a4470f4125923611bc74287650e36467a08ec0990669046604c891b08de13ac08481850332412a089c0991465042e04c819881572834001861b2946281c055891b02862734037823900fb000c03e803682130264501407d9e5218bc7924037800601f401b410380b203cc1f680de81f3000c04c82810056186c17982b32a32543a076cab71606072c5514037a16a00dc9988efa806f00dc861818323b642ba01bc099006e1f741bd90b4806f00dc2838d77216900de24590b50006212424180371aee3e5c7de90c4806f000c08180f9006e078c0978969013203b40cc903481f3026400180ed206a05b401b8efb24264b740918fb301f204d4861810909060662084c0ed206a040c245850100b2064c42490b481db040c01b8efb026e04c464090c31f660ffc076812725c6212490987bf032603141558b8d22bd040e03e8002806f00dc81a8103218604b40998ff30f863eca081c003020600dc2428109024a043c7d94109800602640818485021200dc81a87c31f6607b40c28372820700dc0814109800600dc00f848702074cac899807f1f6600640588123024900de0018e5927be0084243801e804302640019135111623640b78936803f46340014013806e005404c803d0026110c03580e3000e066443b80e90205004e0018099090612140cc887701c60424009823d003e21246b28048803f000c22a8021003d04260018099090a038c241887703321154035810383aa03760108002806f000c008803680d735a403540378226041c080803d18d6110c053823d021603bc07980dd01b6034c01b833702060422089c0030132120c0cc8877090a27940db81d7203e18bc8138165151d042600185550696246c4ac93b10022270a081c1010206005400189e5150e03a4899806f030a004404c8003173a27945a481c303ae313c7738ee102ca18bc775410393ca0054074806f02721ae435d91bf0e32040c190809917e22e72081cb4125322ce2078c1431e0903ae8ed8d5681d303a44d58117137903a609080bf1991038ea99932b0025036619380d386ee06bc28540a981321f740b881148133000c15c8003015246cc04c80d304b9026600180a9021e239c04c80d91d46038c7d840998132000a071c03f1f5e06247d940d980fe44cc05a801d22be3ec206bd05f1dc2062483140cb812e16e2061c6130c2a29aa05ec0bd1e35030616c8917009e07ba05ecf1509363b12057c165262d02ae00189cd02ca004450740a9800646cc24280a923b602aca9983270a7102ae13680030152) (q (ReplayFast.packedGroup 6 0x180c150809f01b5001e00381fd1236009c089830b2a0d001e048891b04ee245c02680270442191402c86130c76084c003813d039201fc0f8815b0262045c8e3823520e1001e0fe82bd12360bb4a83838702fa30a44da8007266902660908f1881173a4402685a113c2009c04c85a101163a442aa809b00de075c509805916f202a40e18067199a0484773409b80de284c1ce89fa81331684497408b8b4224bc2d089e101363a4404c85a10115026e11c85a1014e01bc04d40a7824a052461a409b81323a4402c859f0136067c6bb8f188137168405f81210136001c662409b8286168452f408b80de016404d80a70116297a053c0592a664cc4103409b81d6019c78140999d2201642aa85a1008e01544f08099009a029c04d8149123a301c0378121023d026e74880590b420bac023805513c20264053804d00ce03ac0138a1303ae026c0378ee3128a070c5bc40a7809a017c02c8555014d02a60378059195a2de40a1810503863e8c9958ee6813704bc04d89c0814f009c50980a71382266c04b92bd00c5029e0138a13014e307c5ff850f012e041414940a780de192411c8a13021e4aec7538129031a071c8af409b845a255204cce91009a009c2d089e11426155404c812f02c201bc0e483ba8133284c013944d2449024e0c2846f02364d9a045c06f01e1020e3278427084a105c145407f812e017428782650812374c327909a80fb167c0c9405780ae4fea002c1f9000901e61e7800480ef07a40024075852e001202fc17100090166045800480ab0a6400240478522001201fc02f006f05bc0bb402f80aa51d4013800524ae05340b8843f00aa00bc05380f301b6090a017c001005500b60df80a101f900ae08580a9037d00a61d68008801f003c010cfcb030e3a9a00fc0bd21ed006e08890448017001400f801b001608840f78027033a00844ea814313ba27349e0809715aa0dd2010c0050442009c0eb81ef003e067400d800b021e01bc9e082391d41007e005810f01fe042c0138021044207cc9e0801e804308840eb93c11f11006e005810f122e246c0e1801b01fe009c00fc10b0442075c6bf8f89039a166c755401b8382001449189171236002c0f7802703860a3c37d876d125601f404b93168033009c0ac400b813224ec013800b04aa088499a84750ab64f4c3b8871b0dc239a2005c2550002009c47f93350c76156c1168c9909a6143c1788f230d9214c2004c00502d2022c0498082800b000400f800b02ea00640048127000a0024005801f02ea009c5628fb0800b002c0f1800504a90026005801f02ea00642d2837b06f2352400d81e100110016010800b003e05d400c802703c600140d281e701f6048a002c00b0042007c0ba80190b4a009c0f1816f04ce001415182f303d601e2002c00b006e007c0ba80190b4a0014100837b1a920022002c0050016007c0ba8019004e078c0ef803f1aaa4db2010c1010016007c0ba8019004e078c00d802104ce049c4638d5505e60aa2010c0211b860d6c0d7401b8016007c0ba80190b4a05bc1bd801b03d5008601381d70016007c0ba801903be4ce401980d7007e0872004c16f045e002406281f500ca0ab200ec1b114cd006e13e80c703ea0772005c16f03a2006400f848b02de00a4005801b005600bc13f837925d6049c21d809a8017008429380c706f6099c005401b803e122c014803700320084293816f05e600740ed802d0566077413e81f500360dec100402d85e60074117801f091600a400c80210a4e05bc9098047005a03dc11280f906f244fc0054047a426048c97180c505560dec09388bd0405007600f848b003200741bc836d024d006e00f80210a4e2b141178005003205bc108933903ba03040c581a100b100660b7807f226602cc058801b00320bcc09192eb02ae0ab2014c5ef0b4a038401481de8043009c0b781d10042007c2458421008e26944e189b5098a245c0bc805f00ea085c85c90cd109200fc86090b102ce00da03ac01f091605bc16c80311aee00f4071809b02fe0aa202fc6491cbe062c03a4047808e334402f8a87030a007c24589e500de01dc08c80a1002501de00f84bf023a0852023c01f0916011c0ae8113028e01bc262821705b235dc0718ef6808f007c245816f008e0b6401880a7007a026c827818b02060b4c90981d8808f007c245802108aa046403b8b031982011c0bc806f030a038c08581fe80ef0284262804901c62c4442480768233046481c8185162201bc10bceff266242e208cd16306f642e2010c01f14d62f6c67781191a0626fc6f58185098a14246558c1d02c6192458c806f042a008408e8efe842b40e47688d5d00fd03ee75e8126817b02f40c390f32202126c80c4095812a03ea109c37b016a031414a415784fa055a108c2b3055a09f43ef420b818a240a104d0d321aa05047814207a1aa434c03490d0840b009c0eb8001009e00cc83941119daa050406e40fda1ee034e78d814121f902862608f408107028486e40118022003c07e8083265608140b44083801e0d2c01b801103de034c07e81730aaa4cac385808301d6009c088850d238e0cb482281cd03760a4c0f94111802200dc0f7800f26561c2c02a868681fb034c01b800f0022022c1038d7706f22124995802d003a0d1419c834302220dec0c88049018a03f404a4207806e) (ReplayFast.packedGroup 6 0x344021402f80b2111420c81070002004c0038123027e04a428582d9004b052410240178026016401280ad016e048c00b813f02521f52016c01b005a0072011c20d00b202c405a8503022a00f4221802f0a15007e02c84450832041c22d81f70a09004e02c80668023001c0118048800f000400a801102de004c01e80e3003e001c5118a87006205cc0198009088200ec25f8045006a268c0208130808b484c0bd941f01e5010664b8a22807705bc0b980e3001211040038a0d0556484c01a89a300c204c2019c03d109200cc02440318022007c0038a871446004c071803d00b2110c0358021031608241768113026202ac0378098804300f402c8c6b0062041a00fc013003e01640068106803f05bc0dc810a802700ac00880071e86001c00f82d9209a0084009904300b201a40c480671db10086003801f05b24134a9980211db601640a09050804354cc0088007150e288c0b7817308820084050804f02262c04176807902ca009c6604021aa660b648ed910121ee061c78d401f85b200740dd80a1004254cc00f91db03da05e4880401f803a0b6402c801e8043004c02c8067003f3ff401640138026442c04e933121ed004e0098153013a4cc48704013a1e2062479893312201004627580450022016400982d9003e010401d81f30376008401381cd02ca0724878907f03121f9c798404189d60284020403ba09a414c0a99042804312dc275801d036a065c00281ec803f0044a998441008a004c01d805908aa3ff427582d9096e075400e81b50c2a130400f813b24260434a6e924d019e532c01a815504a20f9c02980e7004100ee275805908aa0ecc424803b2a66075400e8825036900ee4248059223a00a2009c01100b200ec02488490556484c07180450052110401a891d002607542758047003900ee01e801100b213ac01d84eb01c6004402c8045007a00cc0ea801d036a00a422083ed09ce05ec01a891d008f3be409c403b919600ea019c3f1109200ea018d47505550046033804509d6004405f811712ba03a448e81130062041c080801d299d00c627580e9017e247408b811305da05bc16c804f09e61ca407e804703ea06ca008c06702de05cc0228055008a00c4033816f02e600f40838443020201ac008811109ea03f41f6803301e500c6033872700ae019c0b7817309d600f403d8107088631ac080806b0022044427a80d301be00c401d92e7067622ec123405780ce05bc0b9805589d60b64075802d01fa044c027818501b90116275810a806b00d401082dc806b075475b81d3071900ce0778150801b03ac995802f0011001e028850a800b3a440458007000a01f4013806303ae003401a80331dc6075c0a0906e806b3a44045800700fa0014006802703ae01640908035008a04d409b81831f3e41ac810802f0d49011674880070116001403e8027024200d400681d700c63b8a01ac03501d90016748804d000e022c7488059000a009c01981d720e200367e1827d00a90016003808b1d220164013806303ae0114002806f1dce003459281c3038a2e2a006c063004e075c02c806f1dce09f402a809900690016748808b00c6001c2aa805704fa0154006800480ab191402f818d035a457a006c06d00ae001c0138e9100c601642aa85a70b52184c02d800d00ea01540eb9071213201dc0a78fcd025619ec18f83d1191d016e02d808b0b3e001c01381d71d2201642d385a90cb20bac32d907121fa053c178839b24e63f3484c92930b223bf49044057808a001c01381d701163a4402c8a9d1f862abc56681cb20e10116003802703ae3a4404580590cb20af47e1804505da053c83840459f86018c0d1800d80b20822003c08b1d22013403f859f0b52169c2d08e91011600340228063000e013402c861300ae01bc78c811305da044c05f80270122026ca9681810102142c506409b857a1c5438991bf2232028c28940918226009c099952d0e2644648d384bf05f2044c040d225039229a202bc59f1d22022c00685a90b4e16844eb804580c6001c0268d1900be0164090807f0132016c037806d2352426402b91590be617d4022405780c601341108059034e42a40488056808b0af432c80c7018a07d417982b721aa1efc1768fc7025a0414222815a801b167c748808b00c6001c0268d190442017c02c85a10b4e16a432c800d024201fc04c805b00de01b404085f50136031c06282f32132069c854820f031e011415b90d52426048c178901701ca48c41d4409b8b3e16a42d38e910116001c006804d00b2018c03f809900b601bc0368121044216848d4826f213202140d388a900ae42a2040c04d00fe04840318d1900b2548c2c781a92132456402bc0270012015c427907102aa0b5c7e6407f86f6352405d4063809a08e2006c00d004e0524602400d8b3e3a440458007009a01642aa80630b1a548c7258849170e020403f8bfb00ce003203fc09700fd018e2cf8e9100c6022a040c50f01022b245c3807f05262fec080844480c717cc003804d00b202040318149170d02061a58097088602045fd4063809a01642aa807f013611140a4810100c62b2204dc04d0aaa2bbc03785950dba079203fc10500c602045644007800e052448e4007809a246c48b802700b2001c2c785910be6143403f89a505be0d2c04b8443132101fe49583b304ee))) (q (ReplayFast.packedGroup 5 0x52451282ed03564a62004c007004e27dc001800a800f000c00389d50006001c0ad8009000a184c00a81c9234a0034001814914390036003800c8013001c0008012800f0054004800127fa000c0028613002a00240828007039204e400891a50292021a004c015000e005c000801f0ab607249b7850f00120a3c37e873b003626ac204843308aa00da00dc7750c26007200bc015000e007c0b780010036005a00fc1c901e9005e2ad81c926de143c00b8bd9273e0d2c991828f0dfa1cec9ed92d9003e07ec66b401f8eea00760028550802f1dbc3b8873b0dfe52ca003c003002a245c0b781050036001c32780ff0382017404b939b0ede1cec00b85d70869006e22a81770285001e00a8917020a05bc00089e5003605dc22a80070112245c0bb84550002279400286130a1e09843ba855080370014309850f00ba025c0a1886716661ce200bc097086a020ca5f4015939a00540138a0e802b005c001801502ca246c037801b003e2cac5db801d27a5007e00d8015123601bc04b89e702ca02bc00ed3d100e5006e50880050c26042400d82ed2681006e0a48a00802b000c00d863b002a04240e0891b01fe283401c814b166a2cb400287ca8037000c293801503ae013400081b716722f8c2cd81c10a1e156c07f8e1b1a650056026801502ea2d6a00ac91b0006283407f804d0bfe04240c2816f002e18ec061801b1426165c052801514d62e1c00282e5028a01c200dc0c3141a000c503804d011a04240c2819304de167c042865f0f962e1a00bc001142d00562ff819a8027000c53140118006002c354400d8006002c4f7400982ca032a003c0b90b9e17449684003800e00240014007802a08e400a8ffd002600240ea800700020b640138015001200740f681cd0142017488040078022004c004800707e203241fa800d03aa06d40f68005220643ec0c38f1e801b00240b18c94800f003400b80f30002001c02580cd066d005e00380d50002139a009c00d0026110c01f844480270144085400d801a00f400485e90372000416c817302c610640ca85f7000e192401488490366082c04a400d801217a40b981630471002602f819900b20004004800d0056041a004c0170012000400d80231aba008402c80130059006e02c8013002e002405a80b10002017c0038649020e111428581150be60194012401780b203aa004c00704fa017c00b8dbb0012305409f81bd02da1392004c0170202004c2aa8007003e002400d834b087e009c0f981bb039a06442868292803f01640e74017802601640038107005e005c0b5921308b6007c012c1290049005e003827d005e0c349ad8017018a) (q (ReplayFast.packedGroup 3 0x2c535800d000e009c677800d000600540478b12800f131400a8093000d002e004800514d600044db800b08ae003c01b4001800a000454a400f800a00240ba800b14d626dc03e8615098a37e43e387431209002601380088007000c07f400d80062972005c003133100260028a890006001452e80970012002c22a80590216000c07f800514ba005449d810f03da1d640448f98801705bc0b98555000603fc0028a5d012e005449d810f021607b42dc8f950286245a004c00900b2142c9ef8eb101b1002600180051fae08e449d810f001d001e0af8005800a001c00c40058006009c00080150012001c99a8a8f000a) (ReplayFast.packedGroup 0 0xa00240e080010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36576 : (runProg 6 (evenMask 217) (s36576,get4 s36576 0) p36576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h35 h64 h76 h78 h84 h88 h90 h91 h102 h104 h107 h110 h115 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u27 := (R u91 Z1341 91)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s36576 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4070 u14 14) u78 78),Z7287,(R u1 Z4 1)⟩,⟨Z1038,(R (R (R Z4938 u14 14) u78 78) u90 90),Z1038,Z1038⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5551 u107 107),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6363 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4290 u90 90),(R Z7568 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5037 u14 14) u78 78) u115 115),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2279,Z5697,Z2279,Z2279⟩,⟨Z3333,(R Z6646 u35 35),Z3333,Z3333⟩⟩,⟨⟨Z440,Z4651,(R Z7830 u35 35),Z440⟩,⟨Z1583,(R (R Z5158 u84 84) u107 107),Z1583,Z1583⟩,⟨Z2487,(R Z5855 u115 115),Z2487,Z2487⟩,⟨Z3589,(R Z6846 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z758,(R (R Z4840 u76 76) u107 107),Z758,Z758⟩,⟨Z1829,Z5309,Z1829,Z1829⟩,⟨Z2744,Z6116,Z2744,Z2744⟩,⟨Z3806,Z7049,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4103 u14 14) u78 78) u115 115),(R Z7404 u35 35),(R u65 Z26 65)⟩,⟨Z1076,(R (R Z4971 u14 14) u78 78),Z1076,Z1076⟩,⟨Z2136,(R Z5579 u115 115),Z2136,Z2136⟩,⟨(R Z3092 u64 64),Z6400,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u102 Z292 102),Z4399,Z7628,(R u102 Z292 102)⟩,⟨(R u91 Z1377 91),(R Z5063 u84 84),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2319,Z5766,Z2319,Z2319⟩,⟨Z3385,Z6734,Z3385,Z3385⟩⟩,⟨⟨(R u91 Z531 91),(R (R (R Z4739 u14 14) u76 76) u78 78),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5186 u84 84) u115 115),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z5974,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3635,(R Z6869 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z811,(R (R Z4868 u76 76) u107 107),Z811,Z811⟩,⟨Z1858,(R (R Z5354 u90 90) u107 107),Z1858,Z1858⟩,⟨Z2836,Z6176,Z2836,Z2836⟩,⟨Z3858,(R Z7090 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4151 u84 84),(R Z7461 u35 35),(R u1 Z44 1)⟩,⟨Z1119,(R (R Z4990 u14 14) u78 78),Z1119,Z1119⟩,⟨Z2177,Z5626,Z2177,Z2177⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6468 u35 35),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4466,(R Z7756 u28 28),(R u71 Z329 71)⟩,⟨(R Z1469 u30 30),(R (R Z5087 u84 84) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2402,(R Z5796 u107 107),Z2402,Z2402⟩,⟨Z3446,(R Z6769 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4763 u76 76) u84 84) u115 115),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u65 Z1698 65),Z5234,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,Z6022,Z2596,Z2596⟩,⟨Z3718,Z6892,Z3718,Z3718⟩⟩,⟨⟨Z873,(R Z4890 u76 76),Z873,Z873⟩,⟨(R u102 Z1899 102),(R (R Z5383 u90 90) u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u120 (R u88 Z2911 88) 120),(R Z6256 u28 28),(R u120 (R u88 Z2911 88) 120),(R u120 (R u88 Z2911 88) 120)⟩,⟨Z3880,Z7150,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4225,(R (R Z7524 u28 28) u35 35),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5019 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,(R Z5672 u107 107),Z2248,Z2248⟩,⟨(R Z3234 u64 64),(R Z6562 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4586,(R Z7800 u35 35),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1499,(R Z5128 u84 84),Z1499,Z1499⟩,⟨(R Z2449 u107 107),Z5822,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3515,(R Z6796 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 Z1749 102),(R Z5277 u107 107),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2676,(R Z6074 u35 35),Z2676,Z2676⟩,⟨Z3762,(R Z6949 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z917,(R (R (R Z4917 u14 14) u78 78) u84 84),Z917,Z917⟩,⟨(R u7 Z1986 7),(R Z5407 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),Z6318,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7200,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4081 u14 14) u78 78),Z7337,(R u1 Z12 1)⟩,⟨Z1051,(R (R (R (R Z4943 u14 14) u78 78) u90 90) u107 107),Z1051,Z1051⟩,⟨(R u57 Z2086 57),(R Z5557 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6374 u35 35),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4308 u90 90),(R (R Z7590 u28 28) u35 35),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5042 u14 14) u78 78) u115 115),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2289 u107 107),Z5704,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3352,Z6664,Z3352,Z3352⟩⟩,⟨⟨(R Z462 u14 14),Z4666,(R Z7844 u104 104),(R Z462 u14 14)⟩,⟨Z1589,(R Z5165 u84 84),Z1589,Z1589⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z5864 u115 115),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3609,(R Z6856 u35 35),Z3609,Z3609⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4844 u76 76) u115 115),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1833,(R Z5332 u90 90),Z1833,Z1833⟩,⟨Z2761,Z6134,Z2761,Z2761⟩,⟨Z3818,Z7068,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4113 u14 14) u78 78),(R Z7413 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z4975 u14 14) u78 78),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2145,Z5588,Z2145,Z2145⟩,⟨Z3105,Z6416,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z316 7),Z4408,(R Z7669 u35 35),(R u7 Z316 7)⟩,⟨(R u91 Z1386 91),(R Z5069 u84 84),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2334,Z5773,Z2334,Z2334⟩,⟨Z3412,(R Z6743 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z550,(R (R (R Z4744 u14 14) u76 76) u78 78),Z550,Z550⟩,⟨(R u88 Z1640 88),(R Z5196 u90 90),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2567,Z5984,Z2567,Z2567⟩,⟨Z3670,(R Z6876 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4874 u76 76) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1865 u104 104),(R (R Z5358 u90 90) u115 115),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2843,(R Z6196 u28 28),Z2843,Z2843⟩,⟨Z3862,(R Z7097 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4160 u84 84),(R Z7472 u35 35),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),(R (R Z4995 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2188 u110 110),Z5634,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6488,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4486,(R Z7764 u28 28),(R u71 Z333 71)⟩,⟨Z1475,(R (R Z5106 u84 84) u107 107),Z1475,Z1475⟩,⟨Z2411,(R Z5801 u107 107),Z2411,Z2411⟩,⟨Z3470,Z6777,Z3470,Z3470⟩⟩,⟨⟨Z644,(R Z4772 u76 76),Z644,Z644⟩,⟨(R u65 Z1704 65),Z5246,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2610,Z6032,Z2610,Z2610⟩,⟨Z3733,(R Z6896 u104 104),Z3733,Z3733⟩⟩,⟨⟨Z879,(R Z4900 u76 76),Z879,Z879⟩,⟨(R u102 Z1905 102),(R (R Z5389 u90 90) u107 107),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2940 57),(R Z6276 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3884,(R Z7155 u35 35),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z141,Z4239,(R Z7529 u28 28),Z141⟩,⟨(R u120 (R u88 Z1217 88) 120),(R (R (R Z5023 u14 14) u78 78) u107 107),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z2252,(R Z5676 u107 107),Z2252,Z2252⟩,⟨(R Z3258 u128 128),Z6580,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4599 u107 107),(R Z7808 u104 104),(R u1 Z392 1)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5133 u84 84) u115 115),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2453 u107 107),Z5833,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3522,Z6803,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z725 7),(R Z4814 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,Z5285,Z1754,Z1754⟩,⟨Z2686,(R Z6084 u104 104),Z2686,Z2686⟩,⟨Z3776,Z6958,Z3776,Z3776⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4923 u14 14) u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1997 7),(R Z5417 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z6330 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4042 u76 76),Z7212,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4087 u14 14) u78 78) u107 107),(R Z7372 u104 104),(R u1 Z17 1)⟩,⟨Z1060,(R (R (R (R Z4947 u14 14) u78 78) u90 90) u115 115),Z1060,Z1060⟩,⟨(R u57 Z2099 57),Z5562,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3021 57),(R Z6384 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4374,(R Z7594 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u91 Z1368 91),(R (R (R Z5047 u14 14) u78 78) u115 115),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5755 u107 107),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3359,(R Z6688 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4691,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1594,(R Z5172 u84 84),Z1594,Z1594⟩,⟨(R u57 Z2512 57),Z5939,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z6860,Z3613,Z3613⟩⟩,⟨⟨Z794,(R (R Z4859 u76 76) u107 107),Z794,Z794⟩,⟨Z1837,(R Z5340 u90 90),Z1837,Z1837⟩,⟨(R Z2769 u118 118),(R Z6151 u104 104),(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3830,(R Z7075 u35 35),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4118 u14 14) u78 78),Z7421,(R u65 Z34 65)⟩,⟨(R u88 Z1104 88),(R (R Z4981 u14 14) u78 78),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z2157,Z5609,Z2157,Z2157⟩,⟨(R Z3118 u128 128),Z6440,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4430,(R Z7745 u28 28),(R u71 Z320 71)⟩,⟨(R u91 Z1390 91),(R (R Z5075 u84 84) u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2345 u110 110),Z5778,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3425,Z6749,Z3425,Z3425⟩⟩,⟨⟨Z557,(R (R (R Z4749 u14 14) u76 76) u78 78),Z557,Z557⟩,⟨(R u88 Z1649 88),(R Z5201 u90 90),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2579,Z5996,Z2579,Z2579⟩,⟨Z3696,Z6881,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z849 65),(R Z4879 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1870 u104 104),(R Z5374 u90 90),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u120 Z2853 120),(R Z6216 u104 104),(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3868,(R (R Z7130 u28 28) u35 35),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4170 u84 84) u115 115),Z7483,(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R (R Z5000 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2213 u35 35),Z5652,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6542 u28 28) u35 35),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4506,(R Z7769 u35 35),(R u7 Z338 7)⟩,⟨Z1481,(R Z5113 u84 84),Z1481,Z1481⟩,⟨Z2429,(R Z5806 u107 107),Z2429,Z2429⟩,⟨Z3498,(R Z6783 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z650 u78 78),(R Z4778 u76 76),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1726,Z5251,Z1726,Z1726⟩,⟨(R Z2634 u35 35),Z6046,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3739,Z6900,Z3739,Z3739⟩⟩,⟨⟨Z897,(R (R (R Z4908 u14 14) u78 78) u84 84),Z897,Z897⟩,⟨(R u102 Z1957 102),(R Z5395 u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2944 57),Z6292,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R (R Z3974 u14 14) u76 76) u78 78),(R Z7164 u104 104),(R (R (R Z3974 u14 14) u76 76) u78 78),(R (R (R Z3974 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨Z162,(R Z4267 u90 90),(R Z7548 u35 35),Z162⟩,⟨(R u120 (R u88 Z1228 88) 120),(R (R (R Z5028 u14 14) u78 78) u107 107),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2256,Z5683,Z2256,Z2256⟩,⟨Z3318,Z6596,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),Z4624,Z7815,(R u65 Z421 65)⟩,⟨Z1563,(R Z5149 u84 84),Z1563,Z1563⟩,⟨Z2459,Z5839,Z2459,Z2459⟩,⟨Z3531,(R Z6813 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z740 71),(R Z4826 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,Z5292,Z1758,Z1758⟩,⟨Z2706,Z6100,Z2706,Z2706⟩,⟨Z3783,(R Z7018 u35 35),Z3783,Z3783⟩⟩,⟨⟨Z974,(R (R (R Z4928 u14 14) u78 78) u107 107),Z974,Z974⟩,⟨(R u71 Z2021 71),Z5520,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2960 121),Z6336,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R (R Z4051 u14 14) u78 78) u84 84),(R (R Z7250 u28 28) u35 35),(R (R (R Z4051 u14 14) u78 78) u84 84),(R (R (R Z4051 u14 14) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4095 u14 14) u78 78),(R Z7381 u35 35),(R u65 Z21 65)⟩,⟨Z1072,(R (R Z4966 u14 14) u78 78),Z1072,Z1072⟩,⟨(R u121 Z2119 121),Z5570,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3045 121),Z6394,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4391,(R Z7614 u35 35),(R (R Z269 u14 14) u38 38)⟩,⟨(R u91 Z1373 91),(R (R Z5053 u14 14) u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2308,(R Z5760 u107 107),Z2308,Z2308⟩,⟨Z3376,(R Z6724 u35 35),Z3376,Z3376⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4734 u14 14) u76 76) u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1603,(R (R Z5178 u84 84) u115 115),Z1603,Z1603⟩,⟨(R u57 Z2522 57),Z5964,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3618,(R Z6865 u35 35),Z3618,Z3618⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z4863 u76 76) u115 115),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1848,(R Z5348 u90 90),Z1848,Z1848⟩,⟨(R u62 Z2781 62),Z6164,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3839,Z7080,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4135 u84 84),(R Z7450 u28 28),(R u1 Z39 1)⟩,⟨Z1110,(R (R Z4985 u14 14) u78 78),Z1110,Z1110⟩,⟨Z2162,Z5616,Z2162,Z2162⟩,⟨Z3124,(R Z6454 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z325 71),(R Z4450 u115 115),(R (R Z7751 u28 28) u35 35),(R u71 Z325 71)⟩,⟨(R u91 Z1427 91),(R (R Z5080 u84 84) u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u62 Z2354 62),(R Z5789 u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3433,Z6760,Z3433,Z3433⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4756 u76 76) u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1689 65),(R Z5207 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,(R Z6012 u104 104),Z2585,Z2585⟩,⟨Z3712,Z6887,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z856 65),(R Z4885 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1894 u38 38),(R Z5378 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 Z2860 120),Z6236,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3876,(R Z7140 u104 104),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z88,(R Z4191 u90 90),Z7497,Z88⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R Z5014 u14 14) u78 78),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2244,(R Z5667 u115 115),Z2244,Z2244⟩,⟨Z3211,(R (R Z6552 u28 28) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z361 71),Z4562,(R Z7788 u104 104),(R u71 Z361 71)⟩,⟨Z1495,(R Z5120 u84 84),Z1495,Z1495⟩,⟨Z2437,(R Z5816 u107 107),Z2437,Z2437⟩,⟨Z3505,Z6789,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),(R Z4783 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1741,Z5270,Z1741,Z1741⟩,⟨Z2669,Z6056,Z2669,Z2669⟩,⟨Z3755,(R Z6925 u35 35),Z3755,Z3755⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4913 u14 14) u78 78) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5402 u90 90),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z2948 57),Z6304,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R Z3986 u76 76) u90 90),(R Z7195 u35 35),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4279 u90 90) u107 107),(R Z7559 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 Z1244 57),(R (R Z5032 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2260,Z5689,Z2260,Z2260⟩,⟨Z3322,(R (R Z6634 u35 35) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z428 65),Z4644,(R (R Z7825 u35 35) u104 104),(R u65 Z428 65)⟩,⟨Z1577,(R Z5153 u84 84),Z1577,Z1577⟩,⟨(R Z2475 u64 64),(R Z5845 u115 115),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3566,(R Z6842 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z748 71),(R Z4831 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1815 u107 107) u115 115),Z5299,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨Z2723,Z6110,Z2723,Z2723⟩,⟨Z3800,Z7040,Z3800,Z3800⟩⟩,⟨⟨(R (R Z995 u24 24) u28 28),(R (R (R Z4932 u14 14) u78 78) u115 115),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2035,Z5531,Z2035,Z2035⟩,⟨(R u121 Z2964 121),Z6348,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R (R Z4058 u14 14) u78 78) u90 90),(R (R Z7273 u35 35) u104 104),(R (R (R Z4058 u14 14) u78 78) u90 90),(R (R (R Z4058 u14 14) u78 78) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4071 u14 14) u78 78),(R Z7310 u28 28),(R u1 Z5 1)⟩,⟨Z1044,(R (R (R Z4939 u14 14) u78 78) u90 90),Z1044,Z1044⟩,⟨(R Z2055 u56 56),(R Z5552 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6366,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z194,(R Z4291 u90 90),Z7574,Z194⟩,⟨(R u121 Z1279 121),(R (R Z5038 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2280,(R Z5700 u115 115),Z2280,Z2280⟩,⟨Z3337,(R Z6650 u35 35),Z3337,Z3337⟩⟩,⟨⟨Z450,(R Z4654 u115 115),(R Z7832 u35 35),Z450⟩,⟨(R u91 Z1585 91),(R (R Z5159 u84 84) u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z5856 u115 115),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3591,(R Z6849 u35 35),Z3591,Z3591⟩⟩,⟨⟨Z768,(R Z4841 u76 76),Z768,Z768⟩,⟨Z1830,Z5312,Z1830,Z1830⟩,⟨Z2745,Z6124,Z2745,Z2745⟩,⟨Z3809,Z7050,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4105 u14 14) u78 78),Z7407,(R u65 Z27 65)⟩,⟨Z1082,(R (R Z4972 u14 14) u78 78),Z1082,Z1082⟩,⟨Z2140,Z5582,Z2140,Z2140⟩,⟨(R (R Z3093 u28 28) u64 64),Z6404,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z4405,Z7630,(R Z294 u78 78)⟩,⟨(R u91 Z1381 91),(R (R Z5064 u84 84) u107 107),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2320,Z5768,Z2320,Z2320⟩,⟨Z3386,(R Z6738 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4741 u14 14) u76 76) u78 78),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u88 Z1634 88),(R Z5192 u84 84),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u121 Z2551 121),Z5976,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3641,Z6872,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4869 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1859,(R Z5355 u90 90),Z1859,Z1859⟩,⟨Z2837,Z6184,Z2837,Z2837⟩,⟨Z3859,Z7091,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4154 u84 84) u107 107),Z7465,(R u1 Z45 1)⟩,⟨(R Z1127 u118 118),(R (R Z4992 u14 14) u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2183 u110 110),Z5628,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6472,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4474,(R (R Z7759 u28 28) u104 104),(R u71 Z330 71)⟩,⟨(R Z1470 u30 30),(R Z5102 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2404,(R (R Z5797 u107 107) u115 115),Z2404,Z2404⟩,⟨Z3447,Z6771,Z3447,Z3447⟩⟩,⟨⟨Z625,(R (R Z4767 u76 76) u84 84),Z625,Z625⟩,⟨(R u65 Z1700 65),Z5241,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z6024,Z2602,Z2602⟩,⟨Z3719,Z6893,Z3719,Z3719⟩⟩,⟨⟨Z875,(R Z4893 u76 76),Z875,Z875⟩,⟨(R u102 Z1900 102),(R (R Z5384 u90 90) u107 107),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6260,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨Z3881,(R Z7152 u35 35),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4226,(R (R Z7526 u28 28) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5020 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2249,(R Z5673 u107 107),Z2249,Z2249⟩,⟨Z3254,(R Z6566 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4590 u107 107),(R Z7801 u35 35),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u126 Z1530 126),(R (R Z5129 u84 84) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2450 u107 107),Z5824,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3517,(R Z6799 u35 35),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4793 u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1750 102),(R Z5278 u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2680,(R Z6076 u35 35),Z2680,Z2680⟩,⟨Z3763,Z6950,Z3763,Z3763⟩⟩,⟨⟨Z924,(R (R (R Z4919 u14 14) u78 78) u84 84),Z924,Z924⟩,⟨(R u7 Z1987 7),(R (R Z5411 u90 90) u115 115),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),(R Z6322 u35 35),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4022 u76 76),Z7202,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4082 u14 14) u78 78),(R Z7354 u28 28),(R u1 Z13 1)⟩,⟨Z1054,(R (R (R Z4944 u14 14) u78 78) u90 90),Z1054,Z1054⟩,⟨(R u57 Z2089 57),Z5559,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,(R Z6376 u35 35),Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4310 u90 90),(R Z7591 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5043 u14 14) u78 78),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5707,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3353,Z6672,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4670,(R Z7846 u104 104),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u91 Z1590 91),(R (R Z5167 u84 84) u115 115),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z5868 u115 115),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3610,Z6857,Z3610,Z3610⟩⟩,⟨⟨(R Z780 u14 14),(R Z4845 u76 76),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1834,(R Z5334 u90 90),Z1834,Z1834⟩,⟨Z2764,Z6138,Z2764,Z2764⟩,⟨Z3823,Z7069,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4114 u14 14) u78 78),(R Z7416 u35 35),(R u65 Z31 65)⟩,⟨(R Z1101 u30 30),(R (R Z4977 u14 14) u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2147,Z5590,Z2147,Z2147⟩,⟨Z3106,(R Z6424 u35 35),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z317 7),Z4416,(R (R Z7741 u28 28) u35 35),(R u7 Z317 7)⟩,⟨(R u91 Z1387 91),(R Z5071 u84 84),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2336,(R Z5774 u115 115),Z2336,Z2336⟩,⟨Z3415,Z6744,Z3415,Z3415⟩⟩,⟨⟨Z551,(R (R (R Z4745 u14 14) u76 76) u78 78),Z551,Z551⟩,⟨(R u88 Z1643 88),(R Z5198 u90 90),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2572,(R Z5990 u28 28),Z2572,Z2572⟩,⟨Z3689,Z6878,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4875 u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1866 u104 104),(R Z5361 u90 90),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2849 u56 56),Z6200,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3863,(R Z7100 u35 35),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4162 u84 84),(R Z7479 u104 104),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),(R (R Z4996 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,(R Z5638 u115 115),Z2196,Z2196⟩,⟨(R u62 Z3181 62),Z6492,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z334,Z4490,(R Z7765 u28 28),Z334⟩,⟨Z1476,(R Z5107 u84 84),Z1476,Z1476⟩,⟨Z2413,(R (R Z5802 u107 107) u115 115),Z2413,Z2413⟩,⟨Z3471,Z6779,Z3471,Z3471⟩⟩,⟨⟨(R Z646 u78 78),(R Z4774 u76 76),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1712,Z5248,Z1712,Z1712⟩,⟨(R Z2611 u118 118),Z6038,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3735,Z6897,Z3735,Z3735⟩⟩,⟨⟨Z882,(R (R (R Z4904 u14 14) u78 78) u84 84),Z882,Z882⟩,⟨Z1911,(R Z5390 u90 90),Z1911,Z1911⟩,⟨(R u57 Z2941 57),Z6280,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3885,(R Z7156 u35 35),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z158,(R Z4259 u90 90),(R Z7539 u35 35),Z158⟩,⟨(R u88 Z1222 88),(R (R (R (R Z5024 u14 14) u78 78) u107 107) u115 115),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2253,(R Z5678 u107 107),Z2253,Z2253⟩,⟨(R Z3259 u128 128),(R Z6584 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4614 u107 107),(R Z7809 u104 104),(R u1 Z398 1)⟩,⟨Z1553,(R Z5136 u84 84),Z1553,Z1553⟩,⟨Z2454,Z5834,Z2454,Z2454⟩,⟨Z3527,Z6804,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4817 u76 76) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1755 102),Z5286,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2689 u56 56),Z6090,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3778,(R Z6961 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z4924 u14 14) u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2016 71),Z5513,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),(R Z6332 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4046 u76 76),Z7213,(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4091 u14 14) u78 78),Z7375,(R u1 Z18 1)⟩,⟨Z1064,(R (R (R Z4948 u14 14) u78 78) u90 90),Z1064,Z1064⟩,⟨(R u57 Z2102 57),Z5564,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3029 57),Z6386,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4383,(R Z7595 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u91 Z1369 91),(R (R (R Z5049 u14 14) u78 78) u115 115),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2294 u76 76),(R (R Z5756 u107 107) u115 115),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3372,Z6702,Z3372,Z3372⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4719,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1595,(R (R Z5173 u84 84) u115 115),Z1595,Z1595⟩,⟨(R u57 Z2515 57),Z5956,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3614,Z6861,Z3614,Z3614⟩⟩,⟨⟨Z804,(R Z4860 u76 76),Z804,Z804⟩,⟨Z1838,(R Z5344 u90 90),Z1838,Z1838⟩,⟨(R Z2770 u118 118),Z6154,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3833,(R Z7077 u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4119 u14 14) u78 78),(R (R Z7446 u28 28) u35 35),(R u1 Z36 1)⟩,⟨(R u88 Z1105 88),(R (R (R Z4982 u14 14) u78 78) u107 107),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2159,(R Z5612 u115 115),Z2159,Z2159⟩,⟨(R Z3119 u128 128),Z6442,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4434 u107 107),(R (R Z7748 u28 28) u35 35),(R u71 Z321 71)⟩,⟨(R u91 Z1391 91),(R (R Z5076 u84 84) u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2346 u110 110),Z5784,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3427,(R Z6754 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z559,(R (R (R Z4750 u14 14) u76 76) u78 78),Z559,Z559⟩,⟨(R Z1655 u128 128),(R Z5202 u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2581,(R Z6002 u35 35),Z2581,Z2581⟩,⟨Z3707,Z6884,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z851 65),(R Z4882 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5375 u90 90),Z1871,Z1871⟩,⟨(R u120 Z2854 120),Z6224,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3873,(R (R Z7132 u28 28) u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4186 u84 84),Z7486,(R u65 Z69 65)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5001 u14 14) u78 78),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R Z2214 u35 35),(R Z5663 u107 107),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u126 Z3199 126),(R (R Z6544 u28 28) u35 35),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4510,(R (R Z7777 u35 35) u104 104),(R u7 Z339 7)⟩,⟨Z1485,(R Z5115 u84 84),Z1485,Z1485⟩,⟨Z2430,(R (R Z5810 u107 107) u115 115),Z2430,Z2430⟩,⟨Z3500,Z6784,Z3500,Z3500⟩⟩,⟨⟨Z651,(R (R Z4779 u76 76) u115 115),Z651,Z651⟩,⟨(R Z1734 u38 38),Z5254,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2635,Z6050,Z2635,Z2635⟩,⟨Z3741,Z6918,Z3741,Z3741⟩⟩,⟨⟨Z909,(R (R (R Z4909 u14 14) u78 78) u84 84),Z909,Z909⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z5396 u90 90),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2945 57),Z6294,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R (R Z3975 u14 14) u76 76) u78 78),(R Z7165 u104 104),(R (R (R Z3975 u14 14) u76 76) u78 78),(R (R (R Z3975 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨Z163,(R Z4275 u90 90),(R Z7549 u35 35),Z163⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5029 u14 14) u78 78),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2257,Z5685,Z2257,Z2257⟩,⟨Z3319,Z6600,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),Z4627,(R Z7821 u35 35),(R u65 Z422 65)⟩,⟨Z1568,(R Z5150 u84 84),Z1568,Z1568⟩,⟨Z2461,Z5841,Z2461,Z2461⟩,⟨Z3534,Z6814,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z742 71),(R Z4828 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,Z5294,Z1762,Z1762⟩,⟨(R u120 Z2709 120),Z6102,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3784,(R Z7020 u35 35),Z3784,Z3784⟩⟩,⟨⟨Z980,(R (R Z4929 u14 14) u78 78),Z980,Z980⟩,⟨(R u71 Z2022 71),Z5522,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),Z6340,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4053 u14 14) u78 78),(R (R Z7252 u28 28) u104 104),(R (R Z4053 u14 14) u78 78),(R (R Z4053 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4098 u14 14) u78 78),(R Z7390 u104 104),(R u65 Z22 65)⟩,⟨Z1073,(R (R Z4967 u14 14) u78 78),Z1073,Z1073⟩,⟨(R u121 Z2126 121),Z5571,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6395,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R Z270 u38 38),Z4392,(R Z7616 u35 35),(R Z270 u38 38)⟩,⟨(R u91 Z1374 91),(R (R Z5056 u14 14) u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2310,Z5761,Z2310,Z2310⟩,⟨Z3380,Z6727,Z3380,Z3380⟩⟩,⟨⟨Z515,(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90),Z515,Z515⟩,⟨Z1606,(R Z5181 u84 84),Z1606,Z1606⟩,⟨(R u121 Z2538 121),Z5966,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3619,(R Z6866 u35 35),Z3619,Z3619⟩⟩,⟨⟨(R Z808 u78 78),(R Z4864 u76 76),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1852,(R Z5350 u90 90),Z1852,Z1852⟩,⟨(R u62 Z2790 62),Z6168,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3840,(R Z7085 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4138 u84 84),(R Z7456 u104 104),(R u1 Z40 1)⟩,⟨(R u88 Z1113 88),(R (R (R Z4986 u14 14) u78 78) u115 115),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2164,(R Z5617 u107 107),Z2164,Z2164⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6456 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4454,(R (R Z7752 u28 28) u35 35),(R u71 Z326 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2360 62),(R Z5790 u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3437,Z6761,Z3437,Z3437⟩⟩,⟨⟨Z599,(R (R Z4758 u76 76) u84 84),Z599,Z599⟩,⟨(R u65 Z1692 65),Z5227,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2586,Z6014,Z2586,Z2586⟩,⟨Z3713,Z6888,Z3713,Z3713⟩⟩,⟨⟨Z859,(R Z4887 u76 76),Z859,Z859⟩,⟨(R Z1895 u38 38),(R Z5380 u90 90),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2865,Z6240,Z2865,Z2865⟩,⟨Z3877,Z7143,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4199,Z7498,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5015 u14 14) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2245,Z5668,Z2245,Z2245⟩,⟨Z3231,(R Z6554 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z362 71),Z4567,Z7791,(R u71 Z362 71)⟩,⟨Z1496,(R Z5121 u84 84),Z1496,Z1496⟩,⟨Z2441,Z5817,Z2441,Z2441⟩,⟨Z3506,Z6790,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4785 u76 76) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u102 Z1743 102),Z5271,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2670,(R Z6062 u28 28),Z2670,Z2670⟩,⟨Z3756,Z6926,Z3756,Z3756⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4914 u14 14) u78 78) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R Z5403 u90 90) u115 115),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2949 121),(R Z6310 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z3994 u76 76),(R Z7197 u104 104),(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4283 u90 90),Z7561,(R Z189 u76 76)⟩,⟨(R u57 Z1245 57),(R (R Z5034 u14 14) u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2261,Z5691,Z2261,Z2261⟩,⟨Z3326,(R (R Z6636 u35 35) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),Z4646,(R (R Z7826 u35 35) u104 104),(R u65 Z430 65)⟩,⟨(R Z1578 u27 27),(R Z5155 u84 84),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2477 u64 64),Z5848,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3568,(R (R Z6843 u28 28) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z749 71),(R Z4832 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1816 u107 107) u115 115),Z5301,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨Z2735,Z6112,Z2735,Z2735⟩,⟨Z3801,(R Z7043 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R (R Z996 u24 24) u28 28),(R (R Z4933 u14 14) u78 78),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2048,(R Z5542 u107 107),Z2048,Z2048⟩,⟨Z2965,Z6352,Z2965,Z2965⟩,⟨(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7274 u35 35),(R (R (R Z4059 u14 14) u78 78) u90 90),(R (R (R Z4059 u14 14) u78 78) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4074 u14 14) u78 78),Z7314,(R u1 Z6 1)⟩,⟨Z1046,(R (R (R Z4940 u14 14) u78 78) u90 90),Z1046,Z1046⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z5553 u107 107),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6368,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4298 u90 90),(R Z7588 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1280 121),(R (R Z5040 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2282,(R Z5701 u115 115),Z2282,Z2282⟩,⟨Z3341,(R Z6652 u35 35),Z3341,Z3341⟩⟩,⟨⟨Z456,Z4658,(R Z7834 u104 104),Z456⟩,⟨(R u91 Z1586 91),(R (R (R Z5160 u84 84) u107 107) u115 115),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5858,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3593,Z6852,Z3593,Z3593⟩⟩,⟨⟨Z777,(R Z4842 u76 76),Z777,Z777⟩,⟨Z1831,(R Z5328 u90 90),Z1831,Z1831⟩,⟨Z2757,(R Z6130 u28 28),Z2757,Z2757⟩,⟨Z3811,Z7051,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4106 u14 14) u78 78),Z7408,(R u65 Z28 65)⟩,⟨Z1095,(R (R Z4973 u14 14) u78 78),Z1095,Z1095⟩,⟨Z2141,Z5583,Z2141,Z2141⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6410 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4406,(R Z7667 u35 35),(R u7 Z309 7)⟩,⟨(R u91 Z1384 91),(R Z5065 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2321,(R Z5769 u115 115),Z2321,Z2321⟩,⟨Z3388,Z6740,Z3388,Z3388⟩⟩,⟨⟨Z547,(R (R (R (R Z4742 u14 14) u76 76) u78 78) u107 107),Z547,Z547⟩,⟨(R u88 Z1637 88),(R Z5194 u90 90),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R Z2556 u115 115),Z5980,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3661,(R Z6874 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4870 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1860,(R Z5356 u90 90),Z1860,Z1860⟩,⟨Z2839,Z6188,Z2839,Z2839⟩,⟨Z3860,Z7093,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4155 u84 84) u107 107),(R (R Z7469 u35 35) u104 104),(R u65 Z62 65)⟩,⟨Z1129,(R (R (R Z4993 u14 14) u78 78) u107 107),Z1129,Z1129⟩,⟨(R Z2185 u110 110),Z5630,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6476 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4478 u107 107),(R (R Z7760 u28 28) u104 104),(R u71 Z331 71)⟩,⟨(R Z1471 u30 30),(R Z5103 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2407,(R Z5798 u107 107),Z2407,Z2407⟩,⟨Z3449,(R Z6772 u35 35),Z3449,Z3449⟩⟩,⟨⟨Z638,(R (R Z4768 u76 76) u90 90),Z638,Z638⟩,⟨(R u65 Z1701 65),Z5243,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2607 u118 118),Z6028,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3722,(R Z6894 u35 35),Z3722,Z3722⟩⟩,⟨⟨Z877,(R (R Z4894 u76 76) u115 115),Z877,Z877⟩,⟨(R u102 Z1902 102),(R (R (R Z5385 u90 90) u107 107) u115 115),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2938 57),(R Z6268 u35 35),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3882,(R (R Z7153 u35 35) u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4227,(R Z7527 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5021 u14 14) u78 78) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2250,(R Z5674 u107 107),Z2250,Z2250⟩,⟨Z3256,(R Z6568 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z387,(R Z4594 u107 107),(R Z7803 u104 104),Z387⟩,⟨(R u126 Z1535 126),(R Z5131 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2451,Z5826,Z2451,Z2451⟩,⟨Z3519,(R Z6801 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4795 u76 76) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1751 102),(R Z5279 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2681,Z6080,Z2681,Z2681⟩,⟨Z3764,Z6953,Z3764,Z3764⟩⟩,⟨⟨(R Z938 u27 27),(R (R (R Z4920 u14 14) u78 78) u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1992 7),(R Z5413 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),(R Z6324 u35 35),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4026 u76 76),(R Z7205 u28 28),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4083 u14 14) u78 78),(R (R Z7355 u28 28) u35 35),(R u1 Z15 1)⟩,⟨Z1056,(R (R (R Z4945 u14 14) u78 78) u90 90),Z1056,Z1056⟩,⟨(R u57 Z2095 57),Z5560,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),Z6380,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4311 u90 90),(R (R Z7592 u28 28) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1312 u28 28),(R (R Z5045 u14 14) u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5753 u107 107),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3355,(R Z6680 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4671,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u91 Z1591 91),(R Z5170 u84 84),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2507,Z5871,Z2507,Z2507⟩,⟨Z3611,(R Z6858 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R Z782 u14 14),(R Z4847 u76 76),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1835,(R Z5336 u90 90),Z1835,Z1835⟩,⟨(R Z2766 u118 118),(R Z6144 u35 35),(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3824,Z7070,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4115 u14 14) u78 78),(R Z7418 u104 104),(R u65 Z32 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z4978 u14 14) u78 78),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2151,(R Z5593 u115 115),Z2151,Z2151⟩,⟨Z3107,Z6428,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z318 71),Z4419,(R Z7742 u28 28),(R u71 Z318 71)⟩,⟨(R u91 Z1388 91),(R Z5072 u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2342 u110 110),Z5775,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3422,Z6745,Z3422,Z3422⟩⟩,⟨⟨Z553,(R (R (R (R Z4746 u14 14) u76 76) u78 78) u115 115),Z553,Z553⟩,⟨Z1644,(R (R Z5199 u90 90) u107 107),Z1644,Z1644⟩,⟨Z2573,(R Z5992 u28 28),Z2573,Z2573⟩,⟨Z3690,Z6879,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z845 65),(R Z4876 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1867 u104 104),(R Z5362 u90 90),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2850 u56 56),(R Z6208 u35 35),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3864,Z7112,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4163 u84 84),(R Z7480 u104 104),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z4997 u14 14) u78 78) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2210 u35 35),Z5639,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u62 Z3182 62),(R Z6534 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4494 u115 115),(R Z7766 u28 28),(R u7 Z335 7)⟩,⟨Z1478,(R Z5109 u84 84),Z1478,Z1478⟩,⟨Z2425,(R Z5803 u107 107),Z2425,Z2425⟩,⟨Z3472,Z6780,Z3472,Z3472⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4775 u76 76) u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1714,(R Z5249 u107 107),Z1714,Z1714⟩,⟨(R Z2612 u118 118),Z6040,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3737,Z6898,Z3737,Z3737⟩⟩,⟨⟨Z884,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),Z884,Z884⟩,⟨Z1914,(R Z5391 u90 90),Z1914,Z1914⟩,⟨(R u57 Z2942 57),Z6284,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3886,(R Z7157 u35 35),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z159,(R Z4262 u90 90),Z7544,Z159⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R (R Z5025 u14 14) u78 78) u107 107),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2254,(R Z5679 u107 107),Z2254,Z2254⟩,⟨(R Z3260 u128 128),Z6592,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4616 u107 107),(R Z7810 u104 104),(R u65 Z415 65)⟩,⟨Z1557,(R Z5137 u84 84),Z1557,Z1557⟩,⟨Z2455,Z5837,Z2455,Z2455⟩,⟨Z3528,(R Z6808 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z736 71),(R Z4818 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1756 102),Z5288,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u120 Z2703 120),Z6092,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3780,(R Z6972 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R (R Z4925 u14 14) u78 78),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u71 Z2018 71),Z5515,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),Z6334,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R (R Z4049 u14 14) u78 78) u84 84),(R Z7217 u28 28),(R (R (R Z4049 u14 14) u78 78) u84 84),(R (R (R Z4049 u14 14) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4092 u14 14) u78 78),(R (R Z7378 u35 35) u104 104),(R u65 Z19 65)⟩,⟨Z1067,(R (R (R Z4950 u14 14) u78 78) u90 90),Z1067,Z1067⟩,⟨(R u121 Z2115 121),Z5565,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3030 57),Z6390,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z247,(R Z4385 u107 107),(R Z7596 u28 28),Z247⟩,⟨(R u91 Z1370 91),(R (R (R Z5050 u14 14) u78 78) u115 115),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2295,(R Z5757 u107 107),Z2295,Z2295⟩,⟨Z3373,Z6708,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4730,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u91 Z1597 91),(R Z5174 u84 84),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2518 57),Z5958,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,(R Z6863 u35 35),Z3615,Z3615⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4861 u76 76),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1846,(R Z5346 u90 90),Z1846,Z1846⟩,⟨Z2771,Z6155,Z2771,Z2771⟩,⟨Z3835,Z7078,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4123 u84 84),(R (R Z7448 u28 28) u104 104),(R u1 Z37 1)⟩,⟨Z1107,(R (R Z4983 u14 14) u78 78),Z1107,Z1107⟩,⟨Z2160,Z5613,Z2160,Z2160⟩,⟨(R Z3120 u128 128),Z6444,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4442,(R (R (R Z7749 u28 28) u35 35) u104 104),(R u71 Z322 71)⟩,⟨(R u91 Z1392 91),(R (R Z5078 u84 84) u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2347,Z5785,Z2347,Z2347⟩,⟨Z3428,(R Z6757 u35 35),Z3428,Z3428⟩⟩,⟨⟨Z561,(R (R Z4751 u76 76) u84 84),Z561,Z561⟩,⟨Z1659,(R (R Z5203 u90 90) u115 115),Z1659,Z1659⟩,⟨Z2582,(R Z6004 u35 35),Z2582,Z2582⟩,⟨Z3708,Z6885,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z853 65),(R Z4883 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,(R Z5376 u90 90),Z1888,Z1888⟩,⟨(R u120 Z2855 120),Z6226,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3874,(R Z7133 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4187 u84 84),(R Z7491 u28 28),(R u65 Z70 65)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R (R Z5012 u14 14) u78 78) u107 107),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2242,Z5665,Z2242,Z2242⟩,⟨(R u126 Z3206 126),(R Z6548 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4511,(R Z7778 u35 35),(R u7 Z341 7)⟩,⟨Z1487,(R Z5117 u84 84),Z1487,Z1487⟩,⟨Z2431,(R Z5812 u107 107),Z2431,Z2431⟩,⟨Z3501,(R Z6786 u35 35),Z3501,Z3501⟩⟩,⟨⟨Z705,(R Z4780 u76 76),Z705,Z705⟩,⟨(R Z1735 u38 38),(R Z5268 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2666,Z6052,Z2666,Z2666⟩,⟨Z3749,Z6920,Z3749,Z3749⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4911 u14 14) u78 78) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5397 u90 90),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u57 Z2946 57),Z6296,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R (R Z3976 u14 14) u76 76) u78 78),Z7167,(R (R (R Z3976 u14 14) u76 76) u78 78),(R (R (R Z3976 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4277 u90 90) u107 107),(R Z7550 u35 35),Z164⟩,⟨Z1235,(R (R Z5030 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2258,Z5686,Z2258,Z2258⟩,⟨Z3320,Z6622,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z424 65),Z4635,(R (R Z7823 u35 35) u104 104),(R u65 Z424 65)⟩,⟨Z1569,(R Z5151 u84 84),Z1569,Z1569⟩,⟨Z2463,Z5842,Z2463,Z2463⟩,⟨Z3563,Z6815,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4829 u76 76) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1813 u107 107),Z5296,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2716 u84 84) u115 115),Z6104,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,⟨Z3786,(R Z7027 u104 104),Z3786,Z3786⟩⟩,⟨⟨Z986,(R (R Z4930 u14 14) u78 78),Z986,Z986⟩,⟨(R u71 Z2023 71),Z5524,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z6342,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4054 u14 14) u78 78),(R Z7253 u28 28),(R (R Z4054 u14 14) u78 78),(R (R Z4054 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4099 u14 14) u78 78),Z7398,(R u65 Z23 65)⟩,⟨Z1074,(R (R Z4969 u14 14) u78 78),Z1074,Z1074⟩,⟨(R u121 Z2128 121),(R Z5572 u115 115),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6396,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u102 Z286 102),Z4393,(R Z7625 u104 104),(R u102 Z286 102)⟩,⟨(R u91 Z1375 91),(R Z5059 u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2316,Z5762,Z2316,Z2316⟩,⟨Z3382,Z6731,Z3382,Z3382⟩⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4737 u14 14) u76 76) u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5182 u84 84),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z5968,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z6867 u35 35),Z3620,Z3620⟩⟩,⟨⟨(R Z809 u76 76),(R Z4866 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1853,(R Z5351 u90 90),Z1853,Z1853⟩,⟨(R (R Z2795 u38 38) u56 56),Z6172,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3841,Z7086,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4142 u84 84),Z7458,(R u1 Z41 1)⟩,⟨(R u88 Z1114 88),(R (R Z4987 u14 14) u78 78),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2166,(R Z5619 u107 107),Z2166,Z2166⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6460,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4462,(R (R Z7753 u28 28) u35 35),(R u71 Z327 71)⟩,⟨Z1447,(R (R (R Z5083 u84 84) u90 90) u115 115),Z1447,Z1447⟩,⟨(R (R Z2370 u14 14) u38 38),(R Z5792 u107 107),(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,⟨Z3441,Z6762,Z3441,Z3441⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1694 65),Z5229,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2589,Z6016,Z2589,Z2589⟩,⟨Z3715,Z6889,Z3715,Z3715⟩⟩,⟨⟨Z864,(R Z4888 u76 76),Z864,Z864⟩,⟨Z1897,(R Z5381 u90 90),Z1897,Z1897⟩,⟨Z2866,Z6244,Z2866,Z2866⟩,⟨Z3878,(R Z7145 u35 35),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4223,Z7506,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5016 u14 14) u78 78) u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2246,Z5670,Z2246,Z2246⟩,⟨(R Z3232 u64 64),(R Z6558 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4575,(R (R Z7798 u35 35) u104 104),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1497,(R Z5123 u84 84),Z1497,Z1497⟩,⟨Z2443,Z5819,Z2443,Z2443⟩,⟨Z3509,Z6791,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4787 u76 76) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u102 Z1744 102),Z5273,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2674,Z6068,Z2674,Z2674⟩,⟨Z3759,(R Z6939 u35 35),Z3759,Z3759⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4915 u14 14) u78 78) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1977,(R Z5404 u90 90),Z1977,Z1977⟩,⟨(R u121 Z2950 121),(R Z6312 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4002 u76 76),Z7198,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4284 u90 90),Z7562,(R Z190 u84 84)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5035 u14 14) u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2262,(R Z5693 u115 115),Z2262,Z2262⟩,⟨Z3327,(R Z6638 u35 35),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z431 65),Z4648,(R Z7827 u35 35),(R u65 Z431 65)⟩,⟨(R Z1579 u27 27),(R Z5156 u84 84),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2479 u64 64),Z5849,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3569,(R Z6844 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z751 71),(R Z4834 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1817 u107 107) u115 115),Z5302,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2740,Z6114,Z2740,Z2740⟩,⟨Z3803,(R Z7046 u35 35),Z3803,Z3803⟩⟩,⟨⟨Z1023,(R (R Z4935 u14 14) u78 78),Z1023,Z1023⟩,⟨(R Z2052 u38 38),(R Z5546 u115 115),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6356,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4066 u14 14) u78 78),(R Z7275 u35 35),(R (R Z4066 u14 14) u78 78),(R (R Z4066 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4075 u14 14) u78 78),(R Z7322 u28 28),(R u1 Z7 1)⟩,⟨Z1049,(R (R (R Z4942 u14 14) u78 78) u90 90),Z1049,Z1049⟩,⟨Z2083,(R Z5555 u107 107),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6370,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4306 u90 90),(R Z7589 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1296,(R (R Z5041 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2285,Z5703,Z2285,Z2285⟩,⟨Z3351,(R Z6656 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z460,Z4659,(R Z7835 u104 104),Z460⟩,⟨Z1588,(R (R Z5163 u84 84) u107 107),Z1588,Z1588⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z5859,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3596,Z6854,Z3596,Z3596⟩⟩,⟨⟨Z778,(R Z4843 u76 76),Z778,Z778⟩,⟨Z1832,(R (R Z5331 u90 90) u107 107),Z1832,Z1832⟩,⟨Z2758,(R Z6132 u28 28),Z2758,Z2758⟩,⟨Z3813,Z7062,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4107 u14 14) u78 78),Z7409,(R u65 Z29 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R (R Z4974 u14 14) u78 78) u115 115),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2143,Z5586,Z2143,Z2143⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6412 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4407,(R (R Z7668 u35 35) u104 104),(R u7 Z315 7)⟩,⟨(R u91 Z1385 91),(R Z5066 u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2332,Z5772,Z2332,Z2332⟩,⟨Z3390,(R Z6741 u35 35),Z3390,Z3390⟩⟩,⟨⟨Z548,(R (R (R Z4743 u14 14) u76 76) u78 78),Z548,Z548⟩,⟨Z1638,(R Z5195 u90 90),Z1638,Z1638⟩,⟨Z2560,Z5982,Z2560,Z2560⟩,⟨Z3663,(R Z6875 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4872 u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1864,(R Z5357 u90 90),Z1864,Z1864⟩,⟨Z2842,(R Z6194 u28 28),Z2842,Z2842⟩,⟨Z3861,Z7094,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4159 u84 84),(R Z7470 u35 35),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),(R (R Z4994 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2187 u110 110),Z5632,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6484,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4482,(R Z7763 u28 28),(R u71 Z332 71)⟩,⟨(R Z1472 u30 30),(R Z5105 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2409,(R Z5800 u107 107),Z2409,Z2409⟩,⟨Z3469,(R Z6774 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z641,(R Z4770 u76 76),Z641,Z641⟩,⟨(R u65 Z1703 65),Z5245,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u118 118),Z6030,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3732,Z6895,Z3732,Z3732⟩⟩,⟨⟨Z878,(R Z4899 u76 76),Z878,Z878⟩,⟨(R u102 Z1903 102),(R (R Z5388 u90 90) u107 107),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2939 57),Z6272,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3883,(R Z7154 u35 35),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4230,(R Z7528 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R (R (R Z5022 u14 14) u78 78) u107 107),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z2251,(R (R Z5675 u107 107) u115 115),Z2251,Z2251⟩,⟨Z3257,(R Z6576 u35 35),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z389 1),(R Z4598 u107 107),Z7806,(R u1 Z389 1)⟩,⟨(R u126 Z1541 126),(R Z5132 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2452 u107 107),Z5827,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3521,Z6802,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4797 u76 76) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,(R Z5284 u107 107),Z1752,Z1752⟩,⟨Z2682,(R Z6082 u104 104),Z2682,Z2682⟩,⟨Z3775,Z6957,Z3775,Z3775⟩⟩,⟨⟨Z940,(R (R (R Z4921 u14 14) u78 78) u90 90),Z940,Z940⟩,⟨(R u7 Z1993 7),(R Z5414 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6328,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4035 u76 76),Z7211,(R Z4035 u76 76),(R Z4035 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4086 u14 14) u78 78) u107 107),(R (R Z7357 u28 28) u104 104),(R u1 Z16 1)⟩,⟨Z1058,(R (R (R Z4946 u14 14) u78 78) u90 90),Z1058,Z1058⟩,⟨(R u57 Z2097 57),(R Z5561 u115 115),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3020 57),(R Z6382 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4370,(R Z7593 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5046 u14 14) u78 78),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5754 u107 107),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3357,(R Z6682 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4679,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u91 Z1592 91),(R Z5171 u84 84),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2509 57),Z5890,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3612,Z6859,Z3612,Z3612⟩⟩,⟨⟨Z783,(R Z4848 u76 76),Z783,Z783⟩,⟨Z1836,(R Z5338 u90 90),Z1836,Z1836⟩,⟨(R Z2767 u118 118),Z6148,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3825,(R Z7072 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4117 u14 14) u78 78),Z7419,(R u65 Z33 65)⟩,⟨(R u88 Z1103 88),(R (R Z4979 u14 14) u78 78),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2154,Z5594,Z2154,Z2154⟩,⟨Z3117,(R Z6432 u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z319 71),Z4422,(R (R Z7743 u28 28) u104 104),(R u71 Z319 71)⟩,⟨(R u91 Z1389 91),(R (R Z5074 u84 84) u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2344 u110 110),Z5777,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3424,Z6746,Z3424,Z3424⟩⟩,⟨⟨Z555,(R (R (R Z4747 u14 14) u76 76) u78 78),Z555,Z555⟩,⟨(R u88 Z1646 88),(R Z5200 u90 90),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2576,Z5994,Z2576,Z2576⟩,⟨Z3691,Z6880,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z847 65),(R Z4877 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1869 u104 104),(R (R Z5373 u90 90) u107 107),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2851,Z6212,Z2851,Z2851⟩,⟨Z3866,(R Z7129 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4166 u84 84),(R Z7481 u104 104),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),(R (R Z4998 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z5642,Z2212,Z2212⟩,⟨(R u62 Z3191 62),(R Z6536 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4498,(R Z7768 u28 28),(R u7 Z336 7)⟩,⟨Z1479,(R Z5111 u84 84),Z1479,Z1479⟩,⟨Z2426,(R Z5805 u107 107),Z2426,Z2426⟩,⟨Z3491,Z6781,Z3491,Z3491⟩⟩,⟨⟨(R Z649 u78 78),(R Z4777 u76 76),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1715,Z5250,Z1715,Z1715⟩,⟨Z2620,Z6042,Z2620,Z2620⟩,⟨Z3738,Z6899,Z3738,Z3738⟩⟩,⟨⟨Z887,(R (R (R Z4907 u14 14) u78 78) u84 84),Z887,Z887⟩,⟨Z1923,(R (R Z5392 u90 90) u115 115),Z1923,Z1923⟩,⟨(R u57 Z2943 57),Z6288,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z3895 u76 76),(R Z7163 u104 104),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨Z161,(R Z4266 u90 90),(R (R Z7547 u35 35) u104 104),Z161⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R (R Z5027 u14 14) u78 78) u107 107),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2255,(R Z5682 u115 115),Z2255,Z2255⟩,⟨(R Z3261 u128 128),Z6594,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4618 u107 107),Z7813,(R u65 Z418 65)⟩,⟨Z1562,(R (R Z5148 u84 84) u107 107),Z1562,Z1562⟩,⟨Z2458,(R Z5838 u115 115),Z2458,Z2458⟩,⟨Z3530,(R Z6811 u35 35),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z739 71),(R Z4822 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1757 102),Z5291,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u120 Z2704 120),Z6094,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3782,(R (R Z7017 u35 35) u104 104),Z3782,Z3782⟩⟩,⟨⟨Z973,(R (R Z4927 u14 14) u78 78),Z973,Z973⟩,⟨(R u71 Z2019 71),Z5517,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),Z6335,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4050 u14 14) u78 78) u84 84),Z7223,(R (R (R Z4050 u14 14) u78 78) u84 84),(R (R (R Z4050 u14 14) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4094 u14 14) u78 78),(R Z7379 u35 35),(R u65 Z20 65)⟩,⟨Z1070,(R (R (R Z4951 u14 14) u78 78) u90 90),Z1070,Z1070⟩,⟨(R u121 Z2117 121),Z5568,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),Z6392,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4386 u107 107),(R (R Z7613 u35 35) u104 104),(R Z268 u14 14)⟩,⟨(R u91 Z1372 91),(R (R Z5052 u14 14) u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2299,(R Z5759 u107 107),Z2299,Z2299⟩,⟨Z3375,Z6713,Z3375,Z3375⟩⟩,⟨⟨Z493,(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84),Z493,Z493⟩,⟨(R u91 Z1598 91),(R Z5176 u84 84),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2521 57),Z5960,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3616,(R (R Z6864 u35 35) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4862 u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1847,(R (R Z5347 u90 90) u115 115),Z1847,Z1847⟩,⟨(R u62 Z2777 62),Z6162,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3837,Z7079,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4126 u84 84) u90 90),(R Z7449 u28 28),(R u1 Z38 1)⟩,⟨Z1108,(R (R Z4984 u14 14) u78 78),Z1108,Z1108⟩,⟨Z2161,Z5615,Z2161,Z2161⟩,⟨(R Z3123 u128 128),Z6448,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4446,(R (R Z7750 u28 28) u35 35),(R u71 Z324 71)⟩,⟨(R u91 Z1393 91),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u62 Z2351 62),Z5788,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3430,(R Z6759 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z564,(R (R (R Z4752 u76 76) u84 84) u90 90),Z564,Z564⟩,⟨(R u1 Z1666 1),(R Z5206 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2584,Z6008,Z2584,Z2584⟩,⟨Z3710,Z6886,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4884 u76 76) u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1893 u38 38),(R (R Z5377 u90 90) u115 115),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 Z2859 120),Z6232,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3875,(R Z7135 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4190 u90 90),(R Z7496 u104 104),(R u65 Z71 65)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R Z5013 u14 14) u78 78),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2243,Z5666,Z2243,Z2243⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R Z6550 u28 28) u104 104),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4554 u107 107),(R Z7780 u35 35),(R u7 Z343 7)⟩,⟨Z1490,(R Z5119 u84 84),Z1490,Z1490⟩,⟨Z2435,(R Z5813 u107 107),Z2435,Z2435⟩,⟨Z3503,(R Z6788 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z707 7),(R Z4782 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1740,Z5269,Z1740,Z1740⟩,⟨Z2668,Z6054,Z2668,Z2668⟩,⟨Z3754,(R Z6922 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z4912 u14 14) u78 78) u84 84) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z5401 u90 90),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2947 57),Z6300,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7192 u28 28),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4278 u90 90) u107 107),(R Z7557 u104 104),Z166⟩,⟨(R u57 Z1242 57),(R (R (R Z5031 u14 14) u78 78) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,(R Z5688 u115 115),Z2259,Z2259⟩,⟨Z3321,(R Z6632 u35 35),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z427 65),Z4636,(R (R Z7824 u35 35) u104 104),(R u65 Z427 65)⟩,⟨(R Z1574 u27 27),(R (R Z5152 u84 84) u115 115),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2472,(R Z5843 u115 115),Z2472,Z2472⟩,⟨Z3564,(R (R Z6841 u28 28) u35 35),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z746 71),(R Z4830 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1814 u115 115),Z5297,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2719,Z6108,Z2719,Z2719⟩,⟨Z3789,Z7038,Z3789,Z3789⟩⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R (R Z4931 u14 14) u78 78),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R Z2024 u104 104),(R Z5527 u115 115),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2963 121),Z6344,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4055 u14 14) u78 78),(R Z7254 u28 28),(R (R Z4055 u14 14) u78 78),(R (R Z4055 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4102 u14 14) u78 78) u115 115),(R Z7401 u28 28),(R u65 Z25 65)⟩,⟨Z1075,(R (R (R Z4970 u14 14) u78 78) u107 107),Z1075,Z1075⟩,⟨(R Z2131 u107 107),Z5573,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3071,Z6398,Z3071,Z3071⟩⟩,⟨⟨(R u102 Z289 102),Z4394,Z7627,(R u102 Z289 102)⟩,⟨(R u91 Z1376 91),(R Z5060 u84 84),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2318,Z5764,Z2318,Z2318⟩,⟨Z3384,Z6733,Z3384,Z3384⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R Z4738 u14 14) u76 76) u78 78),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5185 u84 84) u115 115),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z5972,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R Z6868 u35 35),Z3633,Z3633⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4867 u76 76),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1854,(R Z5353 u90 90),Z1854,Z1854⟩,⟨Z2825,Z6174,Z2825,Z2825⟩,⟨Z3854,(R Z7088 u35 35),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4150 u84 84),Z7459,(R u1 Z42 1)⟩,⟨(R u88 Z1116 88),(R (R Z4989 u14 14) u78 78),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z2171,(R (R Z5620 u107 107) u115 115),Z2171,Z2171⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6466 u35 35),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4464,(R (R Z7754 u28 28) u104 104),(R u71 Z328 71)⟩,⟨Z1461,(R (R Z5086 u84 84) u90 90),Z1461,Z1461⟩,⟨Z2401,(R Z5794 u107 107),Z2401,Z2401⟩,⟨Z3443,Z6764,Z3443,Z3443⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4762 u76 76) u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1695 65),Z5231,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2590,Z6020,Z2590,Z2590⟩,⟨Z3716,(R Z6891 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z866,(R (R Z4889 u76 76) u115 115),Z866,Z866⟩,⟨(R u102 Z1898 102),(R (R Z5382 u90 90) u107 107),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2877 u115 115),Z6248,(R Z2877 u115 115),(R Z2877 u115 115)⟩,⟨Z3879,(R Z7147 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4224,(R Z7523 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5017 u14 14) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2247,Z5671,Z2247,Z2247⟩,⟨(R Z3233 u64 64),(R Z6560 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4582,(R Z7799 u35 35),(R u71 Z365 71)⟩,⟨Z1498,(R Z5125 u84 84),Z1498,Z1498⟩,⟨(R Z2448 u107 107),Z5821,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3512,Z6793,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4789 u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,Z5275,Z1746,Z1746⟩,⟨Z2675,Z6070,Z2675,Z2675⟩,⟨Z3760,Z6947,Z3760,Z3760⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z4916 u14 14) u78 78) u84 84) u115 115),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z5406 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),Z6316,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4010 u76 76),Z7199,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4286 u90 90),Z7564,(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5036 u14 14) u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2264,Z5696,Z2264,Z2264⟩,⟨Z3331,(R Z6644 u35 35),Z3331,Z3331⟩⟩,⟨⟨Z436,Z4650,(R Z7828 u35 35),Z436⟩,⟨(R u91 Z1580 91),(R (R Z5157 u84 84) u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2480 u64 64),Z5852,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3570,(R Z6845 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z754,(R Z4839 u76 76),Z754,Z754⟩,⟨Z1818,Z5308,Z1818,Z1818⟩,⟨Z2741,Z6115,Z2741,Z2741⟩,⟨Z3805,(R Z7048 u104 104),Z3805,Z3805⟩⟩,⟨⟨Z1032,(R (R Z4936 u14 14) u78 78),Z1032,Z1032⟩,⟨(R (R Z2053 u38 38) u56 56),Z5547,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6362 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4067 u14 14) u78 78),(R Z7276 u35 35),(R (R Z4067 u14 14) u78 78),(R (R Z4067 u14 14) u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36576 ok36576)
