import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s31821 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391845) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 14630469672) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 1103509461987557396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498697) (lf 108863999754272) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13490004101) (lf 10469212167) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131661) (lf 1116992771199516724) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314768067) (lf 1103512761998884906) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 7305793463174249873470) (lf 811059) (lf 811059))) (node (node (lf 96766755176584) (lf 14630469643) (lf 96766755176584) (lf 96766755176584)) (node (lf 3691405347) (lf 125356540198966) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 828753600028393480) (lf 47834326425623) (lf 47834326425623)) (lf 3416479)) (node (node (lf 87421711769747) (lf 8633977032190565351452) (lf 87421711769747) (lf 87421711769747)) (node (lf 1432179870104141854) (lf 8634103167064992415834) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 6913024035) (lf 6125012668180596998164) (lf 6913024035) (lf 6913024035)) (lf 3178801))) (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 1026915279751774252) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177416278150) (lf 1103478676064174106) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16712016101) (lf 855785095276511268) (lf 16712016101) (lf 16712016101))) (node (node (lf 95118293082253) (lf 954857688062918700) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 116554004594740) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 1103500669115629636) (lf 6375989319) (lf 6375989319)) (lf 958565)) (node (node (lf 1220629) (lf 954848888546983964) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 9150566950839874437184) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901705) (lf 7969849198544423469064) (lf 8120901705) (lf 8120901705)) (lf 3211535)) (node (node (lf 10478164982626875818004) (lf 119857237147676) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 175926222913568) (lf 666607519896076296) (lf 175926222913568) (lf 175926222913568)) (node (lf 59930430971941) (lf 7969786154746709934100) (lf 59930430971941) (lf 59930430971941)) (lf 3309887))) (node (node (node (lf 2483134469) (lf 3506553) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 8412580083304722071596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 134706147213344) (lf 57729259970569) (lf 57729259970569)) (node (lf 129207784521898) (lf 855785095410728998) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 647199) (lf 128651921014836) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 14630469684) (lf 4228243495) (lf 4228243495)) (node (lf 5704933443) (lf 5682227753418909384712) (lf 5704933443) (lf 5704933443)) (lf 136356019617974)) (node (node (lf 47830836371475) (lf 94568469331996) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 9150611991234194735176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489244826) (lf 6272559594774731063308) (lf 122060489244826) (lf 122060489244826)) (lf 3244315)) (node (node (lf 2080595991) (lf 105557411659816) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 1103509461182251016) (lf 13624713411) (lf 13624713411)) (node (lf 57731273482311) (lf 828753600967917590) (lf 57731273482311) (lf 57731273482311)) (lf 3260743))) (node (node (node (lf 73735) (lf 128651921014795) (lf 73735) (lf 73735)) (node (lf 10920940888539839889416) (lf 1116987273641639980) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1044953874296258756) (lf 1103478676869480486) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1076488969238724782) (lf 7969876242132420296752) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695919) (lf 1053952273028038728) (lf 1695919) (lf 1695919)) (node (lf 35737416572945) (lf 8486403093894271664182) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632900) (lf 738665108095631368) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1007709)) (node (node (lf 14564139159) (lf 8412535038512355262492) (lf 14564139159) (lf 14564139159)) (node (lf 12013887643) (lf 9150621005030519259220) (lf 12013887643) (lf 12013887643)) (node (lf 122610177917086) (lf 7969687071156861091852) (lf 122610177917086) (lf 122610177917086)) (lf 3260711)) (node (node (lf 4362346513) (lf 1116998268757737512) (lf 4362346513) (lf 4362346513)) (node (lf 13490495683) (lf 1103512759985618956) (lf 13490495683) (lf 13490495683)) (node (lf 128108608413863) (lf 8191246166121964421146) (lf 128108608413863) (lf 128108608413863)) (lf 3473749)))) (node (node (node (node (lf 155659) (lf 3539301) (lf 155659) (lf 155659)) (node (lf 55528894275619) (lf 15301640232) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687948871) (lf 1103473178237517846) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273269289) (lf 972885277557686304) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 221195) (lf 9060122664) (lf 221195) (lf 221195)) (node (lf 59926672416781) (lf 105558888153140) (lf 59926672416781) (lf 59926672416781)) (node (lf 13557596300) (lf 1103500667773452336) (lf 13557596300) (lf 13557596300)) (node (lf 2007267) (lf 8191246189211708604484) (lf 2007267) (lf 2007267))) (node (node (lf 5570207763) (lf 15301640203) (lf 5570207763) (lf 5570207763)) (node (lf 12282388627) (lf 136351656640566) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 8781415865796572561416) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211529)) (node (node (lf 14698127515) (lf 8043735265026314502172) (lf 14698127515) (lf 14698127515)) (node (lf 12953575599) (lf 128657491050586) (lf 12953575599) (lf 12953575599)) (node (lf 15772459235) (lf 738671705165398036) (lf 15772459235) (lf 15772459235)) (lf 3326257))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 11543150636) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1103500666297057306) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 1071957877390688292) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11610988677) (lf 1053936877918584843) (lf 11610988677) (lf 11610988677)) (node (lf 792728653582860428) (lf 1053958868151468084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 972886379418288198) (lf 14966972619) (lf 14966972619)) (lf 2007269)) (node (node (lf 29139004465157) (lf 1053928081825529884) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015777091735) (lf 126456722931776) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885001) (lf 8560172030501967134728) (lf 16711885001) (lf 16711885001)) (lf 3326223)) (node (node (lf 86322065875085) (lf 8634112140179386712092) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624304824) (lf 1103472077786349576) (lf 106115624304824) (lf 106115624304824)) (node (lf 107598678076773038304280612) (lf 7305793440084505690132) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440961))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 105564659515436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 134702523777060) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 972878685722574886) (lf 1957999) (lf 1957999))) (node (node (lf 1187975) (lf 1105972) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 15301640244) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 828739306377019400) (lf 5839151123) (lf 5839151123)) (lf 1693419988264583256)) (node (node (lf 10256777044239291965446) (lf 954848888547082268) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 128656283091016) (lf 12953526455) (lf 12953526455)) (node (lf 6241869909) (lf 7231790286609372577804) (lf 6241869909) (lf 6241869909)) (lf 3391773)) (node (node (lf 6375596055) (lf 119852807651368) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 1103466580496564236) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 8191246163922941165590) (lf 61029808136231) (lf 61029808136231)) (lf 3162443))) (node (node (node (lf 1122439) (lf 774704900767711243) (lf 1122439) (lf 1122439)) (node (lf 10994466657705893576714) (lf 8634103141776224976940) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1044953874296242312) (lf 1103490771497566246) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1949872) (lf 972885284000301124) (lf 1949872) (lf 1949872))) (node (node (lf 2214731789) (lf 13422911560) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681310224) (lf 954863182332723254) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307530437) (lf 101164196823048) (lf 119311307530437) (lf 119311307530437)) (lf 1999036)) (node (node (lf 14564139145) (lf 100066027552796) (lf 14564139145) (lf 14564139145)) (node (lf 103366039781530) (lf 136353669906516) (lf 103366039781530) (lf 103366039781530)) (node (lf 6376071201) (lf 891789696731185164) (lf 6376071201) (lf 6376071201)) (lf 3457321)) (node (node (lf 2885984291) (lf 1117002666804314152) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 738671711003901972) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941383) (lf 792724797103849504) (lf 135805726941383) (lf 135805726941383)) (lf 3408215)))) (node (node (node (node (lf 548883) (lf 3228009) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 15704342568) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 1103489670912180246) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500509225) (lf 1044943972181000224) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1269899) (lf 9060401192) (lf 1269899) (lf 1269899)) (node (lf 11068532857727317475340) (lf 1116998268757737524) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 134703463465030) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 8560262136579375169606) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 15704580202) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703188) (lf 109964048269376) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48934106603593) (lf 882806691161735176) (lf 48934106603593) (lf 48934106603593)) (lf 3326217)) (node (node (lf 8043492070650799079562) (lf 9150539909450900865052) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292335) (lf 9150639028225121796196) (lf 12819292335) (lf 12819292335)) (node (lf 15504007363) (lf 972858889278324756) (lf 15504007363) (lf 15504007363)) (lf 3424565))) (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 819749695953223724) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745223) (lf 134701583253536) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288176133265261609002) (lf 8781541981979301953572) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 253969) (lf 100059182432263) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 125351037157428) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1103500669518282826) (lf 16040845519) (lf 16040845519)) (lf 8121147479)) (node (node (lf 14295408787) (lf 6715389547731715719196) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669463) (lf 954873077937373256) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 8191327221019652587528) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 103364630364300) (lf 819749693805658152) (lf 103364630364300) (lf 103364630364300)) (node (lf 1597507) (lf 1103478674856214536) (lf 1597507) (lf 1597507)) (node (lf 128108474425541) (lf 8191246162823429537812) (lf 128108474425541) (lf 128108474425541)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 109962706092076) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 1103490771363348516) (lf 110514274869385) (lf 110514274869385)) (node (lf 1648378493358686254) (lf 7305793449980110340134) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1302667) (lf 954868679756480523) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 16643981364) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 828743704423596040) (lf 14295916691) (lf 14295916691)) (lf 1121531563521933528)) (node (node (lf 12282224791) (lf 1035913683047710748) (lf 12282224791) (lf 12282224791)) (node (lf 136352328261814) (lf 1117009263874195540) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241820701) (lf 8191020978444014092300) (lf 6241820701) (lf 6241820701)) (lf 3244321)) (node (node (lf 14966579355) (lf 954863182198259752) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 1103475376589717516) (lf 1613893) (lf 1613893)) (node (lf 131407277777123) (lf 101165404782618) (lf 131407277777123) (lf 131407277777123)) (lf 3178833))) (node (node (node (lf 1122313) (lf 954848891969896476) (lf 1122313) (lf 1122313)) (node (lf 11611234467) (lf 9150638997438796218412) (lf 11611234467) (lf 11611234467)) (node (lf 12175328519692063694858) (lf 1103478677137915946) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1007735) (lf 999907981276201030) (lf 1007735) (lf 1007735))) (node (node (lf 3288473609) (lf 1117009264881107028) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 9150539923744552026166) (lf 12953460909) (lf 12953460909)) (node (lf 1098997070630109380) (lf 909801896485847048) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3227907)) (node (node (lf 972878684649324680) (lf 8043645193033766928412) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1548445) (lf 1117018059967332438) (lf 1548445) (lf 1548445)) (node (lf 761889) (lf 7969741114352389636108) (lf 761889) (lf 761889)) (lf 3244331)) (node (node (lf 87650737709102135901454371) (lf 1035944469373550632) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13490495621) (lf 134702523645972) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266394310) (lf 1044926379994693664) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 900814488306352172) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486173379) (lf 1103512760656707606) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108608659657) (lf 828755800930730020) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 80999653353768227677749252) (lf 94567060111404) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 981894675969933364) (lf 97318390292621) (lf 97318390292621)) (node (lf 909391) (lf 134705745166440) (lf 909391) (lf 909391)) (lf 1728691)) (node (node (lf 14161207443) (lf 774704900767809564) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680279) (lf 8634031095177303195712) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426882121) (lf 999900281473581064) (lf 66526426882121) (lf 66526426882121)) (lf 3260685)) (node (node (lf 15944730714125) (lf 1116978477548617756) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 136354877866086) (lf 35738356162593) (lf 35738356162593)) (node (lf 8634112179769926238370) (lf 828753600833699860) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359031))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 9150404810258172526636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047028805) (lf 134703462531104) (lf 7047028805) (lf 7047028805)) (node (lf 131407411765419) (lf 828755801064947750) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385035) (lf 116557292929076) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 704564) (lf 7449485359) (lf 7449485359)) (node (lf 184723188547600) (lf 1103512765085892696) (lf 184723188547600) (lf 184723188547600)) (lf 7986667575)) (node (node (lf 14295408773) (lf 8043555121041219354652) (lf 14295408773) (lf 14295408773)) (node (lf 135802505322647) (lf 1117002666804428872) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 5682263784414951669772) (lf 122610245066955) (lf 122610245066955)) (lf 3293463)) (node (node (lf 2214846491) (lf 1053936877918584872) (lf 2214846491) (lf 2214846491)) (node (lf 6644342851) (lf 1103490769484300296) (lf 6644342851) (lf 6644342851)) (node (lf 9003056068993060733092) (lf 101165136347158) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342661))) (node (node (node (lf 11074183301) (lf 85770966892555) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 9150539918246993887276) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906181) (lf 1103503965503078436) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943791) (lf 8191327237512327004198) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433735) (lf 12886007872) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 8412580088802280210486) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 828744803935240200) (lf 1744981) (lf 1744981)) (lf 1121530463204868280)) (node (node (lf 12416376981) (lf 7379517370382741323804) (lf 12416376981) (lf 12416376981)) (node (lf 12685041819) (lf 8486529211176512684116) (lf 12685041819) (lf 12685041819)) (node (lf 6376054815) (lf 6051225687487578062860) (lf 6376054815) (lf 6376054815)) (lf 3195173)) (node (node (lf 999903581552459926) (lf 1116992771199516712) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042054213) (lf 1103490769752735756) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 828753601236353050) (lf 131407277777095) (lf 131407277777095)) (lf 3277139))) (node (node (node (lf 9740205138888510980100) (lf 1053928083772227612) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15771984035) (lf 954863182198259764) (lf 15771984035) (lf 15771984035)) (node (lf 15772278987) (lf 1103492970789290026) (lf 15772278987) (lf 15772278987)) (node (lf 1007715) (lf 1044953873154637912) (lf 1007715) (lf 1007715))) (node (node (lf 401425) (lf 704523) (lf 401425) (lf 401425)) (node (lf 1466419) (lf 12214517814) (lf 1466419) (lf 1466419)) (node (lf 1098997070629994644) (lf 828752500516749320) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3293443)) (node (node (lf 50029725442067) (lf 105563585773596) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 15435874390) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 6051207677487115059220) (lf 6913040483) (lf 6913040483)) (lf 3375405)) (node (node (lf 15235063971) (lf 125351037157416) (lf 15235063971) (lf 15235063971)) (node (lf 15369674949) (lf 1103492969312894996) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 891809487940616224) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440993))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 1035953265466703912) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 1103512760522489876) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 118759604551712) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13490069641) (lf 10470088732) (lf 13490069641) (lf 13490069641)) (node (lf 24741897609229) (lf 12214255668) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 1103489672657010736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 679987) (lf 7969876249829001691198) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 14630871130) (lf 1204243) (lf 1204243)) (node (lf 11289650596080848748562) (lf 126456051843126) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 52232641372183) (lf 7305658325498614562824) (lf 52232641372183) (lf 52232641372183)) (lf 3449251)) (node (node (lf 10671595675) (lf 9150485866255372320796) (lf 10671595675) (lf 10671595675)) (node (lf 11732417495893667069982) (lf 9150612001129799385178) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181459523) (lf 828747003763834900) (lf 7181459523) (lf 7181459523)) (lf 3211569))) (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 1035922479140732972) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035941177349128326) (lf 134702523695130) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638241481) (lf 891813892295540772) (lf 15638241481) (lf 15638241481))) (node (node (lf 10537279629) (lf 954857684640038923) (lf 10537279629) (lf 10537279629)) (node (lf 103915728511117) (lf 981901273039798324) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731143) (lf 1103509465208782916) (lf 7449731143) (lf 7449731143)) (lf 958549)) (node (node (lf 29139004465171) (lf 85767678656540) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957927) (lf 119859653066816) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762026697) (lf 7305793433487435923464) (lf 136903762026697) (lf 136903762026697)) (lf 3244303)) (node (node (lf 10478164982626875817996) (lf 8634103132980131954716) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691421881) (lf 1103464381204840456) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731139018789) (lf 891813891221798932) (lf 57731139018789) (lf 57731139018789)) (lf 3326271))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 8486367059599694495788) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047159881) (lf 1103473179177041956) (lf 7047159881) (lf 7047159881)) (node (lf 7315742821) (lf 882806693175001126) (lf 7315742821) (lf 7315742821))) (node (node (lf 647215) (lf 136348502523956) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1035953265466703924) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 630578716770140168) (lf 5704933395) (lf 5704933395)) (lf 2039929)) (node (node (lf 10256632915856606773254) (lf 819740897712701468) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 125357748158536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489179290) (lf 6493920523659648335884) (lf 122060489179290) (lf 122060489179290)) (lf 3277083)) (node (node (lf 4228112411) (lf 109955995041832) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 1103512759717183496) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 7969741119849947774998) (lf 61029942616135) (lf 61029942616135)) (lf 3293511))) (node (node (node (lf 188423) (lf 85770966990876) (lf 188423) (lf 188423)) (node (lf 10920940892388331913224) (lf 11543429164) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 972888033719779464) (lf 101166210785318) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040927409) (lf 8191246178216592326704) (lf 16040927409) (lf 16040927409))) (node (node (lf 7600842271574581133446) (lf 1117002667811340360) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 8633977046484216512566) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726248130400632852) (lf 747672307484590088) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 893021)) (node (node (lf 12416360585) (lf 8486322014807327686684) (lf 12416360585) (lf 12416360585)) (node (lf 104466222563498) (lf 126458065109076) (lf 104466222563498) (lf 104466222563498)) (node (lf 14966964382) (lf 738667307118886924) (lf 14966964382) (lf 14966964382)) (lf 3309863)) (node (node (lf 10625612834976808796176) (lf 12885426216) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111478853827) (lf 134700106776596) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526599) (lf 101166075904032) (lf 131407143526599) (lf 131407143526599)) (lf 3490133)))) (node (node (node (node (lf 286731) (lf 3359079) (lf 286731) (lf 286731)) (node (lf 29140078370853) (lf 1117019159478976552) (lf 29140078370853) (lf 29140078370853)) (node (lf 98530627489893313900199942) (lf 1103475377260806166) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 999906875724562464) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 352267) (lf 100059182333963) (lf 352267) (lf 352267)) (node (lf 59926403915789) (lf 981890277923356724) (lf 59926403915789) (lf 59926403915789)) (node (lf 1654924) (lf 1103503966308384816) (lf 1654924) (lf 1654924)) (node (lf 2007251) (lf 8191327254005001420868) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (node (lf 1466531) (lf 7822320312737077985344) (lf 1466531) (lf 1466531)) (node (lf 103367511405016791359471638) (lf 828759097586614280) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3227913)) (node (node (lf 10671579283) (lf 8412670146501176623132) (lf 10671579283) (lf 10671579283)) (node (lf 12953575583) (lf 136354072559706) (lf 12953575583) (lf 12953575583)) (node (lf 15369789635) (lf 747678904554356756) (lf 15369789635) (lf 15369789635)) (lf 3277107))) (node (node (node (lf 1597579) (lf 3359091) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 7084369473998944649260) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286983) (lf 1103509462390210586) (lf 5973286983) (lf 5973286983)) (node (lf 1925227) (lf 7969885242734605287460) (lf 1925227) (lf 1925227))) (node (node (lf 11611119757) (lf 1116987274648551468) (lf 11611119757) (lf 11611119757)) (node (lf 846773498580123788) (lf 1117009263874179124) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714443) (lf 1103503967784779846) (lf 16040714443) (lf 16040714443)) (lf 2007253)) (node (node (lf 46732801187861) (lf 1116978477548240924) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505339063) (lf 9150639008433912496192) (lf 135802505339063) (lf 135802505339063)) (node (lf 136354006204616) (lf 7969885227341442498568) (lf 136354006204616) (lf 136354006204616)) (lf 3195157)) (node (node (lf 103914386137229) (lf 126454307012636) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115624304816) (lf 738665113934135304) (lf 106115624304816) (lf 106115624304816)) (node (lf 107598678058756990325784612) (lf 7969876226739257507860) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3473729))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 7822320301741961707564) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527523827993837576) (lf 101166076616740) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 61030076833871) (lf 999900283486847014) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302673) (lf 900819990092513334) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 15435874356) (lf 12819243183) (lf 12819243183)) (node (lf 102157552558725185994768402) (lf 7010393326728413020168) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1693419988130267224)) (node (node (lf 84023517546408279781031942) (lf 85767678754844) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184567) (lf 136352864600136) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869853) (lf 7305577262904345001996) (lf 6241869853) (lf 6241869853)) (lf 3440925)) (node (node (lf 6375858207) (lf 126450682724392) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 134699569905676) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 8560262110191096102934) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195211))) (node (node (node (lf 1237127) (lf 85770967089180) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 9150611975841031946284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 1103500667102363686) (lf 1663051) (lf 1663051)) (node (lf 15973810352) (lf 999906881764573252) (lf 15973810352) (lf 15973810352))) (node (node (lf 3288473613) (lf 116557292945492) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 8412670160794827784246) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530389) (lf 855758700152094728) (lf 119311307530389) (lf 119311307530389)) (lf 3162371)) (node (node (lf 101165137297544) (lf 7379562406379015110684) (lf 101165137297544) (lf 101165137297544)) (node (lf 104465551409306) (lf 14630469718) (lf 104465551409306) (lf 104465551409306)) (node (lf 778273) (lf 972854491231813644) (lf 778273) (lf 778273)) (lf 3522857)) (node (node (lf 2886000675) (lf 13422362664) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 1103473178103300116) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 101166210138144) (lf 135805726941351) (lf 135805726941351)) (lf 3490135)))) (node (node (node (node (lf 548899) (lf 3309929) (lf 548899) (lf 548899)) (node (lf 55528357404677) (lf 16643981352) (lf 55528357404677) (lf 55528357404677)) (node (lf 98531217821735768159698950) (lf 1103490770423824406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282128667113555558440) (lf 828753601907441700) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1400971) (lf 126452897726504) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786243596) (lf 12885426228) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 647243) (lf 134703731900490) (lf 647243) (lf 647243)) (node (lf 2023603) (lf 8560289158177139441734) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 15704342539) (lf 14161191059) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 954868679890862144) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426882133) (lf 891813890416492552) (lf 66526426882133) (lf 66526426882133)) (lf 3178765)) (node (node (lf 1286173) (lf 116558702215196) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 128658162139236) (lf 12819292319) (lf 12819292319)) (node (lf 15504007331) (lf 999880487445200916) (lf 15504007331) (lf 15504007331)) (lf 3473717))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 8412535047308448284716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 16443179040) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288167125515646877738) (lf 8191327236412815376420) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 385041) (lf 100059182432267) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 126450683002932) (lf 3288719403) (lf 3288719403)) (node (lf 1071978770998051014) (lf 1103503968992739416) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8121147447)) (node (node (lf 117108525670547) (lf 7084324429206577840156) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 8486457146985404858440) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 8560262102494514708488) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211543)) (node (node (lf 846763051944411276) (lf 864785690750451752) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4765294659) (lf 134702523547656) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 8560181044298291658772) (lf 128108474179749) (lf 128108474179749)) (lf 3457347))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128487) (lf 8043735273822407524396) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906183) (lf 891802894427799588) (lf 128107668906183) (lf 128107668906183)) (node (lf 13503516619794991923246) (lf 7969885243834116915238) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433739) (lf 105562176667712) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 7379562420672666271798) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 7231790284410349322248) (lf 14698569923) (lf 14698569923)) (lf 1121531563521933496)) (node (node (lf 100615985488019) (lf 1116978477548339228) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819341483) (lf 14227783764) (lf 12819341483) (lf 12819341483)) (node (lf 1826911) (lf 8559955859918876213260) (lf 1826911) (lf 1826911)) (lf 3277089)) (node (node (lf 12819095703) (lf 1026920777309929512) (lf 12819095703) (lf 12819095703)) (node (lf 46734143692867) (lf 134702523580428) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108608643271) (lf 891797393312579610) (lf 128108608643271) (lf 128108608643271)) (lf 3211601))) (node (node (node (lf 40134925950981) (lf 85770967367708) (lf 40134925950981) (lf 40134925950981)) (node (lf 129204227498147) (lf 128654404042796) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385788735498) (lf 134702523826218) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 1044943977549987910) (lf 974947) (lf 974947))) (node (node (lf 139273) (lf 1117009265149542484) (lf 139273) (lf 139273)) (node (lf 11879686289) (lf 116560447045686) (lf 11879686289) (lf 11879686289)) (node (lf 1098997070630109332) (lf 972852292208558088) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3252619)) (node (node (lf 118759605059720) (lf 8412580074508629049372) (lf 118759605059720) (lf 118759605059720)) (node (lf 12953559213) (lf 15301640278) (lf 12953559213) (lf 12953559213)) (node (lf 729121) (lf 7969876222341210996748) (lf 729121) (lf 729121)) (lf 3260715)) (node (node (lf 11208532131) (lf 1053958868151468072) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 1103486372243030036) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266394278) (lf 101166478606368) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 954857684640104492) (lf 125905692565637) (lf 125905692565637)) (node (lf 927851487757353094) (lf 134700509429786) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16712016103) (lf 828759099465662500) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887580933094851559428) (lf 94561490010123) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 95119232770189) (lf 1026930672914726964) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 134706147819630) (lf 5302214727) (lf 5302214727)) (lf 1108019663920054450)) (node (node (lf 12013756563) (lf 85765396955164) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 9150539929242110165056) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385289) (lf 1044936277747367944) (lf 5973385289) (lf 5973385289)) (lf 3293453)) (node (node (lf 18143888187405) (lf 10469687324) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028272) (lf 136355146301546) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 7305658332095684329492) (lf 1876069) (lf 1876069)) (lf 3408183))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 100067101294636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899512329) (lf 134704670638112) (lf 4899512329) (lf 4899512329)) (node (lf 130857656139978) (lf 828759099599880230) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 647179) (lf 9060401204) (lf 647179) (lf 647179)) (node (lf 3154468903) (lf 1026940568519524404) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1103509466953613406) (lf 1728595) (lf 1728595)) (lf 16712130791)) (node (node (lf 117108525670533) (lf 8412490002516081475612) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 13422477384) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 666609712812425228) (lf 122610245066907) (lf 122610245066907)) (lf 3326231)) (node (node (lf 2214846487) (lf 1116987273641295912) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 1103492968507588616) (lf 5033746499) (lf 5033746499)) (node (lf 1099004218327990436) (lf 891795194289324054) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 9060024331) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 116559775957036) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502109321) (lf 1103509463061299236) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911055) (lf 7969885246033140170794) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695879) (lf 12885426187) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 9150449851752004452406) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 7305586267904576503816) (lf 51132995625029) (lf 51132995625029)) (lf 1007723)) (node (node (lf 14563860629) (lf 7822239228152575868956) (lf 14563860629) (lf 14563860629)) (node (lf 12684976283) (lf 8634103163766457532500) (lf 12684976283) (lf 12684976283)) (node (lf 14967062734) (lf 6125012663782550487052) (lf 14967062734) (lf 14967062734)) (lf 3162407)) (node (node (lf 35736342749213) (lf 12214255656) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042021381) (lf 1103500665357533196) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777063) (lf 8191102050933888303130) (lf 131407277777063) (lf 131407277777063)) (lf 3375445))) (node (node (node (lf 79791760605864921497911300) (lf 1053928081825431563) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 100061329932340) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698504387) (lf 1103500667370799146) (lf 14698504387) (lf 14698504387)) (node (lf 1007699) (lf 1071975470918910040) (lf 1007699) (lf 1007699))) (node (node (lf 9731940489) (lf 1138774) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 119858981978166) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 7305649318299359805448) (lf 52232775721031) (lf 52232775721031)) (lf 3318163)) (node (node (lf 10404098780955983101962) (lf 7822320292945868685340) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738356211759) (lf 1117021358502264918) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181475939) (lf 7305586274501646270484) (lf 7181475939) (lf 7181475939)) (lf 3440941)) (node (node (lf 11476983971) (lf 126450683002920) (lf 11476983971) (lf 11476983971)) (node (lf 14295801989) (lf 1103500665894404116) (lf 14295801989) (lf 14295801989)) (node (lf 9076870067985174806694) (lf 972874282441244704) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490145))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 1053967664244621352) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47833655337027) (lf 134700240994326) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500755017) (lf 891817184522125344) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 900799099506311300) (lf 10469212171) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 900825483422728244) (lf 26941055082509) (lf 26941055082509)) (node (lf 13624713357) (lf 1103490772168654896) (lf 13624713357) (lf 13624713357)) (node (lf 111830139851395718072385586) (lf 7969885257028256448574) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675923) (lf 1117018060974129252) (lf 1543675923) (lf 1543675923)) (node (lf 1499315) (lf 9150639002936354357302) (lf 1499315) (lf 1499315)) (node (lf 65426780905495) (lf 7969741112153366380552) (lf 65426780905495) (lf 65426780905495)) (lf 3514795)) (node (node (lf 120407194837147) (lf 109961632350236) (lf 120407194837147) (lf 120407194837147)) (node (lf 1432179319744348190) (lf 125358956118106) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 7181459491) (lf 7305604288900155785236) (lf 7181459491) (lf 7181459491)) (lf 3244337))) (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 1053936877918650412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 1103489671180615706) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 972878685588357156) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11611021453) (lf 94563771711499) (lf 11611021453) (lf 11611021453)) (node (lf 103915460010125) (lf 1026937269984591924) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 972886379015635014) (lf 7449862223) (lf 7449862223)) (lf 958517)) (node (node (lf 46731190509587) (lf 1026906483658653724) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107957911) (lf 8634103152771341254720) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368585) (lf 7969876220142187741192) (lf 14564368585) (lf 14564368585)) (lf 3260687)) (node (node (lf 10478164980977407000588) (lf 9150611967044938924060) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691389105) (lf 1103466580228128776) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930162274341) (lf 999900282278887444) (lf 59930162274341) (lf 59930162274341)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 8633941012189639344172) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973286921) (lf 1103475378200330276) (lf 5973286921) (lf 5973286921)) (node (lf 7315742765) (lf 891813892429758502) (lf 7315742765) (lf 7315742765))) (node (node (lf 81605370723245044590002182) (lf 136348770959412) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 1053967664244621364) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 6124949611188743929864) (lf 6107619411) (lf 6107619411)) (lf 13872496543863466164312)) (node (node (lf 10256777031044682629126) (lf 864776894657495068) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651826838) (lf 9150620998433449492552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410617757850) (lf 828743704692031500) (lf 120410617757850) (lf 120410617757850)) (lf 3293467)) (node (node (lf 6375596059) (lf 116553870114856) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 1103463281961631756) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 7969786155846221561878) (lf 61029942616103) (lf 61029942616103)) (lf 3342663))) (node (node (node (lf 319495) (lf 774704900767711239) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 8412697176895033917484) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 134702523793446) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1949928) (lf 972881985465417790) (lf 1949928) (lf 1949928))) (node (node (lf 1187857) (lf 13422362631) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 9150485880549023481910) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726246480931749908) (lf 765686706262507528) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1711434936395595868)) (node (node (lf 14563844233) (lf 8633895967397272535068) (lf 14563844233) (lf 14563844233)) (node (lf 104466222563482) (lf 9150639019429028773972) (lf 104466222563482) (lf 104466222563482)) (node (lf 122610177917086) (lf 747674506507845644) (lf 122610177917086) (lf 122610177917086)) (lf 3326247)) (node (node (lf 1335331) (lf 1026930672914726952) (lf 1335331) (lf 1335331)) (node (lf 125907571876035) (lf 81372115107860) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 891802890870751264) (lf 131407143526567) (lf 131407143526567)) (lf 3539285)))) (node (node (node (node (lf 548875) (lf 3408231) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 15435874344) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 134702523662358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 972886377069330464) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 614411) (lf 109960223064104) (lf 614411) (lf 614411)) (node (lf 11068532859376786292772) (lf 1026926274868150324) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13557596300) (lf 134702926594110) (lf 13557596300) (lf 13557596300)) (node (lf 2007219) (lf 8560262135479863541828) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 15435874315) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 900825484362317888) (lf 1466515) (lf 1466515)) (node (lf 1777753) (lf 7305703361494888349704) (lf 1777753) (lf 1777753)) (lf 3260681)) (node (node (lf 14698143899) (lf 8486457122796149047324) (lf 14698143899) (lf 14698143899)) (node (lf 106115691372719) (lf 9150621013826612281444) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789603) (lf 101165002129428) (lf 15369789603) (lf 15369789603)) (lf 3375413))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 7379517379178834346028) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047028807) (lf 134701180551200) (lf 7047028807) (lf 7047028807)) (node (lf 61030076604459) (lf 8191246171619522560036) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6346382602072256233604) (lf 11543085063) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846771849111306380) (lf 14227767348) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972615) (lf 1103509465343000646) (lf 14966972615) (lf 14966972615)) (lf 2023543)) (node (node (lf 46732801122309) (lf 10469310492) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107859607) (lf 128655746220096) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 8191246156226359771144) (lf 1794139) (lf 1794139)) (lf 3227925)) (node (node (lf 86321998758028) (lf 128653330300956) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115624272048) (lf 1103473177297993736) (lf 106115624272048) (lf 106115624272048)) (node (lf 107598678076771388835266596) (lf 7453376399873705295892) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506497))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 8633977040986658373676) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125765) (lf 1103486373316771876) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503516619794991923246) (lf 1044936279760633894) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433745) (lf 12214919222) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 1117021358502264884) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 5682263782215928414216) (lf 14698586323) (lf 14698586323)) (lf 136905775456441)) (node (node (lf 10671546515) (lf 981870486713958428) (lf 10671546515) (lf 10671546515)) (node (lf 16711622839) (lf 1026937269984608340) (lf 16711622839) (lf 16711622839)) (node (lf 761941) (lf 7453151215494289850380) (lf 761941) (lf 761941)) (lf 3490077)) (node (node (lf 10671579287) (lf 136347495333928) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 1103472078054785036) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 738675003700281370) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244363))) (node (node (node (lf 1368199) (lf 819740903148535836) (lf 1368199) (lf 1368199)) (node (lf 10994736874783047434250) (lf 125355869110316) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12175256455500754599946) (lf 1103503965637296166) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1900720) (lf 909835988728627270) (lf 1900720) (lf 1900720))) (node (node (lf 139277) (lf 1026937272333533268) (lf 139277) (lf 139277)) (node (lf 12953460911) (lf 8486457137089800208438) (lf 12953460911) (lf 12953460911)) (node (lf 117112149942421) (lf 882780298318970888) (lf 117112149942421) (lf 117112149942421)) (lf 3187075)) (node (node (lf 118757323341960) (lf 7822284264148849655836) (lf 118757323341960) (lf 118757323341960)) (node (lf 1581245) (lf 1035953265466703958) (lf 1581245) (lf 1581245)) (node (lf 761945) (lf 828752500785184780) (lf 761945) (lf 761945)) (lf 3162411)) (node (node (lf 3422871587) (lf 116554004594728) (lf 3422871587) (lf 3422871587)) (node (lf 14295834821) (lf 1103475377126588436) (lf 14295834821) (lf 14295834821)) (node (lf 131407143297191) (lf 891803990382395424) (lf 131407143297191) (lf 131407143297191)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 819749693805723692) (lf 55528894275589) (lf 55528894275589)) (node (lf 127007083520195) (lf 1103500666028621846) (lf 127007083520195) (lf 127007083520195)) (node (lf 15638257893) (lf 7305658340891777351716) (lf 15638257893) (lf 15638257893))) (node (node (lf 1663115) (lf 1105960) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 954873077803057204) (lf 97318390292645) (lf 97318390292645)) (node (lf 647239) (lf 134704671424600) (lf 647239) (lf 647239)) (node (lf 1859795) (lf 8560289168072744091736) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 16644104312) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461588500) (lf 8412670166292385923136) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 5973401673) (lf 909828288926007304) (lf 5973401673) (lf 5973401673)) (lf 3195149)) (node (node (lf 18143888236565) (lf 1026906483659030556) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 136354743648356) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15772442819) (lf 7305649324896429572116) (lf 15772442819) (lf 15772442819)) (lf 3506485))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 8486322023603420708908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 134702925594656) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411962059) (lf 8560262117887677497380) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647185) (lf 105562176487476) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 128649974693940) (lf 3288719399) (lf 3288719399)) (node (lf 647241) (lf 1103509466550960216) (lf 647241) (lf 647241)) (lf 7986798679)) (node (node (lf 10537312389) (lf 7379472334386467536924) (lf 10537312389) (lf 10537312389)) (node (lf 105015642742935) (lf 9150539933640156676168) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961242) (lf 8560289124092278980616) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227927)) (node (node (lf 103364630315148) (lf 900814488306286632) (lf 103364630315148) (lf 103364630315148)) (node (lf 5033730115) (lf 1103486371437723656) (lf 5033730115) (lf 5033730115)) (node (lf 1099005867797004484) (lf 8781541973183208931348) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3178821))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241161) (lf 8412670155297269645356) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125705) (lf 1103492970386636836) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943847) (lf 8191246172719034187814) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695883) (lf 1026926277217255488) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 7822284278442500816950) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 7305577260705321746440) (lf 14698569875) (lf 14698569875)) (lf 1121531563521802424)) (node (node (lf 819742003734659206) (lf 10469408796) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819341467) (lf 8412697198885266473044) (lf 12819341467) (lf 12819341467)) (node (lf 6376087639) (lf 8781316788803793485836) (lf 6376087639) (lf 6376087639)) (lf 3359011)) (node (node (lf 14966579351) (lf 1035927976698888232) (lf 14966579351) (lf 14966579351)) (node (lf 55530236715075) (lf 1103486371706159116) (lf 55530236715075) (lf 55530236715075)) (node (lf 128108608643239) (lf 972862187813208090) (lf 128108608643239) (lf 128108608643239)) (lf 3244369))) (node (node (node (lf 40134926016521) (lf 1026906486007955484) (lf 40134926016521) (lf 40134926016521)) (node (lf 15772000427) (lf 136350985551916) (lf 15772000427) (lf 15772000427)) (node (lf 13893198019) (lf 1103489672254357546) (lf 13893198019) (lf 13893198019)) (node (lf 974931) (lf 1071965575314260038) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 14228185172) (lf 3288604689) (lf 3288604689)) (node (lf 12953460881) (lf 1026920777310191670) (lf 12953460881) (lf 12953460881)) (node (lf 9002984002601856041108) (lf 999873890375434248) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260675)) (node (node (lf 118759605043336) (lf 8486367050803601473564) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953559197) (lf 1053968763756265558) (lf 12953559197) (lf 12953559197)) (node (lf 1585318752055656480) (lf 7969885229540465754124) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3309867)) (node (node (lf 11476967587) (lf 1117009263874179112) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853765) (lf 1103489670777962516) (lf 117111478853765) (lf 117111478853765)) (node (lf 8781695141208057757862) (lf 891806189405683744) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3539307) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 94563771777068) (lf 94569074278532) (lf 94569074278532)) (node (lf 8486430125394151096454) (lf 1103472078994309146) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 7305703376888051138596) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887652990688889487364) (lf 819749693805658123) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460059277) (lf 1035937872303685684) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989323) (lf 1103500668712976446) (lf 6375989323) (lf 6375989323)) (lf 2007157)) (node (node (lf 14161240211) (lf 819740897712603164) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 116561118134336) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901717) (lf 1071957875511640072) (lf 8120901717) (lf 8120901717)) (lf 3326221)) (node (node (lf 51129505521685) (lf 8412697168098940895260) (lf 51129505521685) (lf 51129505521685)) (node (lf 175926223028256) (lf 1103458883646619656) (lf 175926223028256) (lf 175926223028256)) (node (lf 59930162520101) (lf 7969741118750436147220) (lf 59930162520101) (lf 59930162520101)) (lf 3244351))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 7379562415175108132908) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745221) (lf 134705073340448) (lf 57730333745221) (lf 57730333745221)) (node (lf 130857656139946) (lf 7305703377987562766374) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 385031) (lf 125353386082356) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 1053962166686400564) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 5460866824533992112136) (lf 5839167571) (lf 5839167571)) (lf 16712130743)) (node (node (lf 954848892909928580) (lf 8633850931400998748188) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 119860189937736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 6051198665889813790732) (lf 122610245001371) (lf 122610245001371)) (lf 3162395)) (node (node (lf 4228128799) (lf 11543085096) (lf 4228128799) (lf 4228128799)) (node (lf 97322144410151951708749891) (lf 1103500665089097736) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1099005867796758692) (lf 972859988789952534) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3211591))) (node (node (node (lf 13221798021) (lf 9060401163) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128457) (lf 1026915279752052780) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 1103512761596231716) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911023) (lf 972878686393663536) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433759) (lf 109960223178824) (lf 1433759) (lf 1433759)) (node (lf 35737416622121) (lf 7822320307239519846454) (lf 35737416622121) (lf 35737416622121)) (node (lf 46734814781461) (lf 693629111553441800) (lf 46734814781461) (lf 46734814781461)) (lf 1007707)) (node (node (lf 12416376969) (lf 819740899860201500) (lf 12416376969) (lf 12416376969)) (node (lf 12819259563) (lf 9150611997831264501844) (lf 12819259563) (lf 12819259563)) (node (lf 122610177917086) (lf 828747003226963980) (lf 122610177917086) (lf 122610177917086)) (lf 3211559)) (node (node (lf 4362346527) (lf 1026926274868150312) (lf 4362346527) (lf 4362346527)) (node (lf 11953868501719538221060) (lf 1103503963892465676) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805324288199) (lf 891813891624452122) (lf 135805324288199) (lf 135805324288199)) (lf 3391829))) (node (node (node (lf 9740205152082650513412) (lf 1116978478555529244) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1417261) (lf 1026920777309929524) (lf 1417261) (lf 1417261)) (node (lf 15772246211) (lf 1103503965905731626) (lf 15772246211) (lf 15772246211)) (node (lf 1007667) (lf 1044957171689521246) (lf 1007667) (lf 1007667))) (node (node (lf 11879456909) (lf 14630469639) (lf 11879456909) (lf 11879456909)) (node (lf 3557187619) (lf 8486529194683838267446) (lf 3557187619) (lf 3557187619)) (node (lf 52232775720983) (lf 7969732104954111623176) (lf 52232775720983) (lf 52232775720983)) (lf 3326211)) (node (node (lf 85232590831888008332066826) (lf 8043681221830785957916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211743) (lf 15704342614) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778806339) (lf 7969669061156398088212) (lf 6778806339) (lf 6778806339)) (lf 3457325)) (node (node (lf 12013854883) (lf 136347495612456) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 1103503964429336596) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 1044931877552914464) (lf 1908841) (lf 1908841)) (lf 3514795))))) (node (node (node (node (node (lf 548869) (lf 3506533) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 1117018059967332392) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1103472078725873686) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500754985) (lf 891820483057057824) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 106507) (lf 94560953106443) (lf 106507) (lf 106507)) (node (lf 59926672416805) (lf 954868679756480564) (lf 59926672416805) (lf 59926672416805)) (node (lf 1654980) (lf 1103492971191943216) (lf 1654980) (lf 1654980)) (node (lf 2023669) (lf 7969885260326791331908) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 15301927012) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 128655075131446) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 8191102041038283653128) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178761)) (node (node (lf 10537361555) (lf 954848888681562140) (lf 10537361555) (lf 10537361555)) (node (lf 12953575607) (lf 126458467762266) (lf 12953575607) (lf 12953575607)) (node (lf 15504023779) (lf 7969687075554907602964) (lf 15504023779) (lf 15504023779)) (lf 3309873))) (node (node (node (lf 1204363) (lf 3342703) (lf 1204363) (lf 1204363)) (node (lf 125355869642884) (lf 1116987273641361452) (lf 125355869642884) (lf 125355869642884)) (node (lf 4899528773) (lf 1103490770692259866) (lf 4899528773) (lf 4899528773)) (node (lf 16712016073) (lf 1044936279626416164) (lf 16712016073) (lf 16712016073))) (node (node (lf 10537246853) (lf 1026915279751708683) (lf 10537246853) (lf 10537246853)) (node (lf 846773498580123812) (lf 1035944469373550644) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893198023) (lf 1103500669249847366) (lf 13893198023) (lf 13893198023)) (lf 2040053)) (node (node (lf 46732801122323) (lf 1035913683047612444) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091751) (lf 125357211287616) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885013) (lf 8191237149027105013768) (lf 16711885013) (lf 16711885013)) (lf 3293455)) (node (node (lf 10478164982626875768844) (lf 125354795368476) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115557171377) (lf 134699301470216) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076773038304280644) (lf 7305766418486741418004) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 9150449846254446313516) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7047028745) (lf 1103478676735262756) (lf 7047028745) (lf 7047028745)) (node (lf 7315693613) (lf 909828290939273254) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187979) (lf 425991) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 1117018059967332404) (lf 11879702699) (lf 11879702699)) (node (lf 5839151171) (lf 6272523563778688778248) (lf 5839151171) (lf 5839151171)) (lf 1693419988264583272)) (node (node (lf 10256777044238822162438) (lf 900805692213329948) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653868811560468630) (lf 126457259802696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761947) (lf 7010429357724455305228) (lf 761947) (lf 761947)) (lf 3326235)) (node (node (lf 4228112407) (lf 5771788328) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 1103464381473275916) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 7969885235038023893014) (lf 57731273252903) (lf 57731273252903)) (lf 3457353))) (node (node (node (lf 581639) (lf 774704906874748956) (lf 581639) (lf 581639)) (node (lf 58826892337187) (lf 119858310889516) (lf 58826892337187) (lf 58826892337187)) (node (lf 1044953874296258696) (lf 101166210834470) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15973810352) (lf 891820490707484740) (lf 15973810352) (lf 15973810352))) (node (node (lf 1140957193) (lf 13422878792) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 109963377180726) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400518164) (lf 792708304429383688) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2007229)) (node (node (lf 14564139157) (lf 9150404801462079504412) (lf 14564139157) (lf 14564139157)) (node (lf 104466222497946) (lf 128657088397396) (lf 104466222497946) (lf 104466222497946)) (node (lf 778329) (lf 101164465258508) (lf 778329) (lf 778329)) (lf 3408169)) (node (node (lf 2617548835) (lf 1035937872303685672) (lf 2617548835) (lf 2617548835)) (node (lf 14295802051) (lf 1103472078591655956) (lf 14295802051) (lf 14295802051)) (node (lf 127008828350631) (lf 1044925280483049504) (lf 127008828350631) (lf 127008828350631)) (lf 3359063)))) (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 1117021358502264872) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821732469624815622) (lf 1103486372377247766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139051561) (lf 999907975236206624) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1155211) (lf 116557292929064) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786292748) (lf 1035933474257109044) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1605772) (lf 134703329247300) (lf 1605772) (lf 1605772)) (node (lf 2023651) (lf 8191327255104513048646) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 15704342535) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703204) (lf 8043681241621995257920) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5973401685) (lf 7969786148149640167432) (lf 5973401685) (lf 5973401685)) (lf 3293449)) (node (node (lf 14698111123) (lf 8634031075386093895708) (lf 14698111123) (lf 14698111123)) (node (lf 106115691372703) (lf 126459138850916) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772475619) (lf 891794094777696276) (lf 15772475619) (lf 15772475619)) (lf 3391797))) (node (node (node (lf 1597587) (lf 3473779) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 7822239236948668891180) (lf 56628540153895) (lf 56628540153895)) (node (lf 4899528713) (lf 134701314785312) (lf 4899528713) (lf 4899528713)) (node (lf 109412288176133265261609034) (lf 8560181053094384680996) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 139275) (lf 11543085067) (lf 139275) (lf 139275)) (node (lf 846773498580074636) (lf 119852807929908) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714439) (lf 1103512763877933126) (lf 16040714439) (lf 16040714439)) (lf 8121147495)) (node (node (lf 10182981046450943836164) (lf 774704901304713244) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 136352327729216) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 8560181037701221892104) (lf 51133398278219) (lf 51133398278219)) (lf 3277077)) (node (node (lf 103364630364308) (lf 136349911810076) (lf 103364630364308) (lf 103364630364308)) (node (lf 106115490054320) (lf 1103475376321282056) (lf 106115490054320) (lf 106115490054320)) (node (lf 107598678076773038304034852) (lf 7969885233938512265236) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 9150485875051465343020) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 1103489671851704356) (lf 128106595147973) (lf 128106595147973)) (node (lf 1648378493627121710) (lf 1071957877524906022) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1695889) (lf 954868683179196480) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 15704342580) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 666607513789169672) (lf 14295916739) (lf 14295916739)) (lf 136904835801273)) (node (node (lf 12282159251) (lf 1026906483658752028) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 1053958868151484500) (lf 16711688377) (lf 16711688377)) (node (lf 761885) (lf 7969660049559096819724) (lf 761885) (lf 761885)) (lf 3522845)) (node (node (lf 12819095707) (lf 426024) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 1103473177566429196) (lf 15235375299) (lf 15235375299)) (node (lf 108203214755541699262988326) (lf 747682203089240090) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342667))) (node (node (node (lf 1630343) (lf 819740903416971292) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 126455380754476) (lf 11745468587) (lf 11745468587)) (node (lf 12175328513094792527882) (lf 1103512761730449446) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 958563) (lf 972886383511928902) (lf 958563) (lf 958563))) (node (node (lf 2214731785) (lf 1026937269984591883) (lf 2214731785) (lf 2214731785)) (node (lf 106114751766673) (lf 8634031089679745056822) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 891787497707929608) (lf 119311307415701) (lf 119311307415701)) (lf 3195139)) (node (node (lf 118759605059732) (lf 864776896133988380) (lf 118759605059732) (lf 118759605059732)) (node (lf 1548461) (lf 1053967664244621398) (lf 1548461) (lf 1548461)) (node (lf 6241853473) (lf 828753600296828940) (lf 6241853473) (lf 6241853473)) (lf 3195179)) (node (node (lf 6644097059) (lf 1026937269984591912) (lf 6644097059) (lf 6644097059)) (node (lf 15369576645) (lf 1103478675661520916) (lf 15369576645) (lf 15369576645)) (node (lf 135805189808295) (lf 972868784883023904) (lf 135805189808295) (lf 135805189808295)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 864785690750517292) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486189767) (lf 1103509462121775126) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835916005) (lf 7969741127546529169444) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155085) (lf 327691) (lf 1155085) (lf 1155085)) (node (lf 103915728511147) (lf 109956934729780) (lf 103915728511147) (lf 103915728511147)) (node (lf 778319) (lf 134705074077790) (lf 778319) (lf 778319)) (lf 1859763)) (node (node (lf 12013723795) (lf 16643981323) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 8486457142587358347328) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 972878683709308936) (lf 8120901719) (lf 8120901719)) (lf 3244301)) (node (node (lf 18143888236557) (lf 1053928081825906716) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 128658296356966) (lf 1581121) (lf 1581121)) (node (lf 15772442787) (lf 7969732111551181389844) (lf 15772442787) (lf 15772442787)) (lf 3522869))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 8633895976193365557292) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286981) (lf 134703328296992) (lf 5973286981) (lf 5973286981)) (node (lf 131407411962027) (lf 8560289139485441769508) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 253963) (lf 109960223064116) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 136347495612468) (lf 4228259887) (lf 4228259887)) (node (lf 598033) (lf 1044953869060997208) (lf 598033) (lf 598033)) (lf 7986798647)) (node (node (lf 14295474325) (lf 7822194192156302082076) (lf 14295474325) (lf 14295474325)) (node (lf 135802505322663) (lf 116561655005256) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584816600607743361050) (lf 5534689831825006821388) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3277079)) (node (node (lf 1302559) (lf 1026915279751708712) (lf 1302559) (lf 1302559)) (node (lf 5570601027) (lf 1103489669972656136) (lf 5570601027) (lf 5570601027)) (node (lf 1099005867797004452) (lf 747680004065984534) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3195205))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 8634031084182186917932) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147913) (lf 1103500666968145956) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943823) (lf 8560181054193896308774) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302663) (lf 1116998269764829248) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 864791189785149494) (lf 16040452263) (lf 16040452263)) (node (lf 981901281160872082) (lf 675614713043927048) (lf 981901281160872082) (lf 981901281160872082)) (lf 9187586568371679461560)) (node (node (lf 10134659209) (lf 7084369465202851627036) (lf 10134659209) (lf 10134659209)) (node (lf 12685041835) (lf 119860995244116) (lf 12685041835) (lf 12685041835)) (node (lf 6376054863) (lf 7969669056758351577100) (lf 6376054863) (lf 6376054863)) (lf 3178789)) (node (node (lf 14966841503) (lf 1053942375476805672) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021443) (lf 1103489670241091596) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726957799) (lf 828752501724708890) (lf 135805726957799) (lf 135805726957799)) (lf 3342673))) (node (node (node (lf 9740061023700435124228) (lf 1026906483658555403) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745452195) (lf 864791188308672564) (lf 11745452195) (lf 11745452195)) (node (lf 14698537163) (lf 1103490771766001706) (lf 14698537163) (lf 14698537163)) (node (lf 974899) (lf 999917876880851032) (lf 974899) (lf 974899))) (node (node (lf 270353) (lf 1106006) (lf 270353) (lf 270353)) (node (lf 864788446912544912) (lf 1116992771199778870) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098995421161226388) (lf 1044909887320227848) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3285391)) (node (node (lf 1269787) (lf 9150449837458353291292) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 1117019159478976598) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 8191246158425383026700) (lf 1859683) (lf 1859683)) (lf 3326251)) (node (node (lf 12013838499) (lf 14227767336) (lf 12013838499) (lf 12013838499)) (node (lf 125907571875973) (lf 1103490770289606676) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076843046387410583718) (lf 101166881308704) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 981879282806980652) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035937878814244998) (lf 1103473178505953306) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835915977) (lf 7969786163542802956324) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731940485) (lf 864785695515344940) (lf 9731940485) (lf 9731940485)) (node (lf 103915728511141) (lf 13422362676) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731147) (lf 1103490773510832196) (lf 7449731147) (lf 7449731147)) (lf 991349)) (node (node (lf 7748434236364146507923) (lf 900805692213231644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 12885606464) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 7305766411889671651336) (lf 66526426865737) (lf 66526426865737)) (lf 3162383)) (node (node (lf 51129505521677) (lf 9150566931048665137180) (lf 51129505521677) (lf 51129505521677)) (node (lf 1441187619047604256) (lf 1103463281693196296) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 59930430971973) (lf 7305703368091958116372) (lf 59930430971973) (lf 59930430971973)) (lf 3277119))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 7822284272944942678060) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 134705744511008) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857655943338) (lf 7969786164642314584102) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 385055) (lf 125351036878859) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 1117012562409111604) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 5534653800828964536328) (lf 6107603027) (lf 6107603027)) (lf 16577781943)) (node (node (lf 1237015) (lf 9150359765465805717532) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 8486529204579442917448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489244874) (lf 6124985642184786214924) (lf 122060489244874) (lf 122060489244874)) (lf 3195163)) (node (node (lf 6375612447) (lf 100059182432296) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 1103503963624030216) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 828752501456273430) (lf 1892455) (lf 1892455)) (lf 3227975))) (node (node (node (lf 1105927) (lf 125353386082315) (lf 1105927) (lf 1105927)) (node (lf 10920940892388331929636) (lf 1053936877918928940) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 128107668906121) (lf 1103475378334548006) (lf 128107668906121) (lf 128107668906121)) (node (lf 131407411994831) (lf 1044936280431722544) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695903) (lf 1035937874518523976) (lf 1695903) (lf 1695903)) (node (lf 35737416605737) (lf 900819986804178998) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972254741) (lf 828747002958528520) (lf 48933972254741) (lf 48933972254741)) (lf 1007725)) (node (node (lf 14563860617) (lf 8043600157037493141532) (lf 14563860617) (lf 14563860617)) (node (lf 12819194011) (lf 125358553464916) (lf 12819194011) (lf 12819194011)) (node (lf 14967062686) (lf 7305604284502109274124) (lf 14967062686) (lf 14967062686)) (lf 3227943)) (node (node (lf 4362346525) (lf 1035933474257109032) (lf 4362346525) (lf 4362346525)) (node (lf 11953940559313576148996) (lf 1103509461450686476) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805324288167) (lf 7969885237237047148570) (lf 135805324288167) (lf 135805324288167)) (lf 3424597))) (node (node (node (lf 9740205152083120300038) (lf 1116978478823964700) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26941055131685) (lf 1035927976698888244) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772377291) (lf 1103509463463952426) (lf 15772377291) (lf 15772377291)) (node (lf 811091) (lf 1071984267011932264) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 14630838362) (lf 11879456905) (lf 11879456905)) (node (lf 3557187603) (lf 8634103147273783115830) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 8560027915313891016712) (lf 48934106488855) (lf 48934106488855)) (lf 3350935)) (node (node (lf 10404368998033136959498) (lf 8486403079600620503068) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11732417495893667069982) (lf 16643981398) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181492323) (lf 6051225691885624573972) (lf 7181492323) (lf 7181492323)) (lf 3522861)) (node (node (lf 15235080355) (lf 704552) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 999880489391865876) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 104465953177632) (lf 66527500755045) (lf 66527500755045)) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p31821 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x83c757500f83e6088a806c14f023d402e0f982208edf1dbc136500985a61982803c04b0e4b187404240c58e4a0312802c15d068d3f3607f8023003a1d6e22b80848e6b1d6c04e472f90461cba391c061018a018439188350e6a3f340a1500384fa0b92800c39903c51bee24d86fa9fff022c7bb4ffd8bc219927fdc31d0ded3fe607180fd03693fde7a687068df7018404686fb1fb13fd639f87bc9fe7023c04a848a9f9f0eec7e74f3d85763cf23e5c8470f953fc604982c701c51c7e03080c50e3e2114383807b000a3f1a7f7c2f301c53fb67b8848a9fd701847f54f5d818a3d740a24feb80f2001c2054483812a120a7f4c09709153f9e03682c901c53f560308fd49fcb0c747a24fe3806e0272393c0c50e4e3f863fa88250ca13f7e16486689fbb0b1c3344fd9892601841dd8fd89fb701847ecc42f08193c6e0628f1b0e3d3f5e06287231ef201ea7eac00700f11ca639480c49fa701840a24fd18c2a088a7e7c62d08e53f3618b82408f773c6c3dd4fcb9ef21f52379c0610de53f2638f80c49f8f089c11a482d909a20b43424fc580c2093401d80769f870bc41d54fc19ef21e1279ccf3900fd3efe0778251056a3d127dec061007a110403c4fbb87320ba27a2c0611eca1fd43b18233001e00147a24f6580c21c3c39c8f648f3f208c3cf4fb984fa0bda7a5c015018a3d2c37747758fea1dd27dbc2cd0cc13ed610f82231f6707d415547c58f4a1f127d8c7f50e891d6e3ad80c49f5f015414d8fad83ea0872390c72101893eae16686649f533e3c1d04fa781fa0bda7d2cf7b03c53e8e17882aa8e8707cc3a14fa180c2039c04c80791f3f3de438b4f9d8216050a29ac547098a155429a4f3380da3cca7cdc0ab055909a604582689f330b7c1d04f978cb619927cac7d70f4a1c727c9c7750fea1c6a7c8c0fd05420bda7b8c08f01fa0a847b84f8f90761ea27c6c2c904813e2e3638f898dca20e4426884a9f0f1e4c3b4c8290ed11c1638287e29e670b247994f859dc615d23f7c84d0fdd3e0e16d85fd0c92199a41dc83d10753e0639380c48fbb21343ee47018e021b927bfc2db0cd11bfe07d86fe9e6f032c0688f368edf03147a5876e8edb21143b64f7d83d6172411d475f906a1d7a7bdc7511ef320d43854f7380ca09447b94f7780c603147ae814a9eeb0f042474f638ede3d8c1724f73807201da38ac8470e293cee79d82e49d631a143728eb110553dc602a80ac9ed7211c3b74f5b80ca3daa3adc71f108a1c4a37fc08f009602b237dc7c5018a1bfc39446ed8eb61d8c37686fb0e0e1f0c7ad47bf8e460312379c0c50e3e1c8c37686f30e0e1efc7adcf5b00f53dbe41a87be9edb1d8c3fa87c29ed707ac11a4f698776140c2094f6782161bda7b2c0770006050a7b1c8470f053d867ae80c48def1bdc0624f5f906a1cd27aec735106a1c8a37bc6f70e491e1e37d87869eb7001c2064f5980aa0872398c8450e613d5e031803b01de3d5603b8f39818a3ce4383474385aa01b419382408e6f208c3a146f78dee1cdc0a14f419e821d6a7a9c1c102853d46422875a9e9f0d241d7473f908e1cfa7a6c8450f753d2e42387209e93032c17b4f478e6e208c3b04f45828601dc7a1c7311e832114383472b908e1caa760c0951d813cfe37d8762902f213440b42278ec6031437d8726843f087c00e82269e7b07ac1194f3b818a1e0479cc8450e3d3cde02980ac9e6b01b416a8f3383e60902798c6b114c53cbe03783bf083d3cb600f80310439212642486e49e571aac1f684f09e5307f40ff869a9b8708bc6e14f278d4e0d3c36a47058e0a2102792c6ab0dd13c8e1e8848e9e431abc30286c49e3f20e43c7c84d0f1d1c0e41d87030f520e6a78ec2db07353c6e3768f198fa212e278bc6b5080e141a78ac6bd1e271a9c1a686d49df31a9c77c4f1183f200ca3ccc8570f313c3e07085629e1b0dc43744f0b8a523bda784c3711e0f1a9c3744f058c4e1992781c1df07393c0628b8a5c8f231e441ce87030f513b1618886e51d8a1e42364c69f0d913bfe17d822f063d1f7e41e87de9dfb1f6c3f6c8570fd93bee3f68857106d3be630d86d09def1a9c31386d08fcf215c3f34ef586ca0d9c185827a9de720f43c84ef185ea0bb40714eef814606c2776c20305a609ea775c6891d653ba6167827a9dcf0fe42434ee588fe121a771c83b107a1fe22dac6a90b693b863518511097a138276fc36506d2024c0fa82d104f53b7604a84a7078e120a76dcd2f085a34aa76cc2e50eb621143c04ed786de0da276ac0cb019e1572769c3730dd134be221842b1a5d106e037841a9da31f04767c8230e6d3b3620e8ecb8ba6177434d4ec981aa036c0194ec78dca200c762c83d109d07e60fb81f90d353b0e03784a708353b0625484829d7f199433682cd1d7b12c40714ebb8226135a36cc6a70db13ae603480ff0109157e034845d0109156e2af80df0ab53a76372839b109621343d34701909e1c0c3c8884b0e0220e474e4eb78d163ad61bb86e89d670dd43744eb190ae2122757c69f0d8e16a4756c839100321344004eab8d161ba2754c5ed1d353a9e2a385349d4b04740c84ea38d3e1acc3644ea1899e13440194e9f8d3e3a763648677061d3a6e0fd82cf04913a662a386dd0aaa13142994b0d8a2e14845864adf8a2e148456f4e97845e097a362c69f0d89) (ReplayFast.packedGroup 6 0x42a62a790a8a19b1474865cf2309c14326266853e9fdf0bac7f750c786de1ba2850c549214143167c7839ca187143436450c182560692148c77f052142fe13a863ca17b1b9433886c8a17716242db50b99f121b1285bc27506c542d61788668a167148c77b50b183ea09ea857c08d0116428a856c83b103142ae7c486c8a153022404390a783be068a3f8c5350fe2429641d86c8a14715ec31950a1897e14da84fc0650f863dbc79f87bf001608d284ec08d093e1ff284dc01b043942661df844d08351d562e6880f0ea9425e7ba8482a12b0eec21a9093881a42467fb807aa11f018c281849d1da2052a846c03f00c603a4844883521171cc4389508983360262843c2b707320dfa842c6a90445420e2c7863aa10300f4214840d20ff3fdc03c453b8a763a9283ec5c30c9941ee07f855f80a2157a112c69b03f200cc2c58224a0f3071c18e81429ed30aec0f58f68a0ef03b4021809ca0eb00ec03d50198b2e4062839c52d0ab917a601781110226108c2f1c5e30bd21a6a1e5c3cb07921a6a3b7c08b057a1dba838cf4104693e7618e8f9d1e8e08ca151c2a303561bfa837c1e71f8a41b67a08232a0d7113c20e5069892e1ff2833c06b03a6038a832c3a505ed0e9e1d386e8a0b700dc21d905aa0c700dc0cb809aa0c316242da505f859a0bda82ec4991e35416e7538078a0b30afc3df471b8eea1c6c413505785461ba282ac39520a70c141b450518716038a827c1d71d7941362c78640a0970ecc20550498cae038a823c10d02a941161e28400a08712b42114ebd85b23af2820c4ad084140fe2c48640a07b1cb438b503b895a106a81cc717013540de0188222a06b113c20d50338bb2108a818cecf0de940be15286e8a05b0efc20d502b888a01fa814c5030295409e26f812ea04b04bc811c72f0de940861df8422a03f1e1c17450138b7e108a803cf7900f53f8e25783bf083934be69787709fb70ecc2064fd3895e038a7e7c75f0fa93f261df844f08013f1e16c83949f7f3b1c2d64fbb8b6610027d0c5070fd61e2a7bec10b03721c4c39e817a9edb0efc2004f6981323e4c13543c5878a0f0c34d4f6380ee3d5e7a18f529db7126425c4ecd856609fc0f48f6304d53a9e3848715013534be3af8f3c868b3cf43b08ecf1ea50cf619e86930689215e7b6840c8e4701b43914855894a194239ac0870e69214e0328fc690a301bc76646ed80ce1bb2427c1bb1ead213615b8fba909702347e7484780ce3df224ec49d1ed121160438fa0907b17f476d48358376404a419c069200d1c9603487248eb701bc3ad483183763f4a415c1bb1f7d20a624a8fda904f021c7f14825888a34ba03dc06100f501de030807680fb018403e407980c201e203fc06100fd18ce36d86328c631b6c318462f8db618ba299c6dd0a6516ae35085aa8b5b1a842d6417b811205ea119c06504650276043809c84d7022c135417d811205f20bfc08902fd103e033840e881b019c2064099810e0262237c08d08dd102e033840a8827019c209441180ce104211bc065046d08ee032823a846b019411a423980ca08e20a5c063029505160318144828f018c0a3414980c605220a1c063028511b6046846c88e30234238409b810e026a189c6a506250c463528310862b1a9418a44e78d46139a272c6a309c9138e35184e2861f1a94187426d811609b2239c08d08e51b1e34f86c68a6f1b7429b48238dba3a9a365c69f0d95138635184e08b5f1a842d745a78d42169a2d4c6a10b51200e41e8802903f21344154749909a1d22378c8350de1204641a88108e5b20d439647fd908a3f22375c8450dd51f26422881e8f6321143e447af8f621eba3cbc7b10f2d1dfe3d8877e8ed71ec43b5474f8f621d3a3fdc7fd0ff51fce3fe87f28fd71ff43f547e38ffa1f8a3a6c7fd0e990ef641483bc903720a440d480f9052203a3e3c8290f8d201641488048dfb215c37e41f190ae07c240ac8571029202e42b880a8f4b1e9441347d78f4a1f5a3dcc7a50f711fd63fa882490271fd440944cb9046132a181c82306051d4e41187528ddf211c37747b7908e1eda3acc8470eb11b9642a86e4905f214c372482b90961b923ecc8510dc91ece42786e48d0b20cc342478b90621a123aac82f0d091bf6415868489971f6426543bd8f660ef2181c78b060507c63aa81f0802b1bf400a46f98df2005237ac6f500291bc637880148ddf1bbc00a46eb8dd6005280ec1c3057a0dfa79ec0651e793d4e08580631ea5406e0dc901a9f1b01b47c645358dba14d2776c0931dd93ba60498ee88b6f1aa42db4ea980da3aa2120c06d048109260368248848b01b4122424380da090a123c06d048d09ee049827a8da31a9c36844f38d5613ca20ec06f083905560358154815b023c05645bd8d5216f22dcc6a90b7116ee35485ba89f31aac27c44f58d5613d2278c6ab09e113de35584f6810b01a404246d38d4e1b4a36bc6a70dad1b5635386d49d4b024475241918122064220fc06f083d108603784209df31aec77c4ec3878e3b0a75cc04f1d713a6e0368e9aa0370224083819502f540662ca80328efb20a43be470b8e1620d43c28fba9ee703c47b95017856e03d41cc82e2a02b092c1724f9d8386019418e8f9c884701bc2114fb19eca1e863fa87a08ec73ec43b147cf8f4a1f3a39ec8450e79404e0828142a023)) (q (ReplayFast.packedGroup 6 0x32fe0e0914c919710ac46548678856219c465d1e11195219e213842f0d5612d425b86e906e2219a5d0c839113f1e3c1874867911a17f42868e930d561ba444f887d0d960fe441c88751002218c74a836f10cd227e277850d111a0dbc0648017015a035c036806b00d2017c010889f19820d541ad81911742331465f8cc71986332c082808b057a06ec7fd4ba180da01ac034805f010e00fc0cd8cf519c6335c6728ceb0a7a041415e81eb038e466c678489f8a9e01a46678ba1197a077c46b889f116a46543654e938d5646ba666ccc1199e32f40cb8ccc99833304661819919b933060cd81951981396604d903d025d223644691d10d9e467c293842500de01a401280171cb23a4c6894e59884a01a40128017085e109c72c51eb9c7a344a8f4c54d0ae9424e009800521254796037806919ee10b467751d1a33e34d68f08d34a33f239c294888c9e2b0dc48ed4e958c8e467a749c42f087618842008e669cb347946884cd580de33546d4c42f087636a266ac06f00d2334e66a842719a538f6217843b1ccd36de35e834b0da534d603780691a6a3a4c2238d2c9a6b10bc2168d34919701bc0348d31085e3a3a446d1e11119224625e84e0911b2244037806d00d2005c0118d311cb23a3c217888d049a095471991d11d29223603780691119224603780691196224428a888d9c7a2232465cf1500de01a471e8db700de01a4465842b088a479e8f08d2ca3cb18842005081876642026dbc06f00d236dc71ec62708cd385670a82571c7936de8f2806f00da15cc6f6806d00d6237427f8db6a3cb01bc0368069085611146814d0f8496093468751e3a3160c3a46fcfc105c9232e4658ef911bd478606d80d70ac5477e11d8f47029547761bb80ab055d44761bb911ca3b706240d74df18f1e0c426f4c06d00d237a46f88cf69bd301b40348de919c6093c6704de984aa09746f451d984a2093470d48df845e237a8ebc5870bed475600b91d38046088a8e8c621044545be373916e9fd71c343e0842f1fd5421e0de90868ddb1bb411a51cf8d2a1a6410251cd84f60c148e5c36f06c947260f391c7858608d2803d0070fa94716257841c9bfb17848a84df19bfa09446f851c38cbe163c2f85143819e033433047199e52090204cc281013205ec001800f228502663a287370eea1c6413480050131470678680aca37f14c40bf51bd83960b141c251438566450a8ddc2bb047546e608c8154a36f03ec042477784d61ddc3d2864ca30b461432651b5a18a1b2a88fc7d9103618ba6cbc36d223d35e66ca8d9709fe35e28d9c06d048600a407151b1907220042d351af86da1ba28d6c6af0d89148e2918f2aa3570f648d4c57b0b4d45ee33a867722f5469e23f848c8c33161c30c43f786ee02ac15543e587ca0fdc019504d812a024c82651a590121dac12f51a3806e1cd28d0c7b31de60c3a838d07100f5231634f85210a9e42aa30cc6190b6921fe462812b10fd467e10685aea33b1aec369519b87763d2a813d0270ae9466610883128f171e2c8cbc7e309c1465614588389b0736346c181971a89464e188879710861b228c8c08f0032024c014918f84460ab28c6c5a9231720143c94fa386e63e8a8c4c2fb0621461e0478091026e06ca8c2c7f51f01460e6c481971a79442688486e4a3031aa4374517f8af616a28bec4bf09c545d604a809122e945ee2719179862245de3cb87e4a2eb13342a25173803200a410e5171811e024c15645d18ba21a6a8b7d085055945b63ec88050b4d425624d9094a2d70ab48b4c0190052088a7d1c08f01263e8a8afc79722bd459e01b80791f3e209a8b2c70509c5435686a87b2a2c743fc27051618d3e1b1441c8801103e19e42d4515f90861b1a6b5c1991ad5457616781fb0485456e7de91599e86050a8abc2c922a10a2e352878f103e0a2c18a51558402080c34d47f79d32145c2aa87ef0fee15d28a9c08b05663e028a8c1f30485453e03281e70dd541ae1df906aa29b042c7ae4e8b8582072c3df4e0b9d16159c2b98e0a9d173a2c2b58e08a29712bc21051499d5a1b1a8a3c57b0b59451634f8f891d4541fe83f840aa1231254217909108213b363168ecca2870a0404c8f9304d145060e0810b02f53f2e7e584b8a04f1fec4174047808e409a89fc62d0c9d44f604982d101c544ee31e8edca27304140858d38a26f1bbc3844f5d80c63d7289ac28103d609a2899c05d0b66088a898c05d006544be0f4828304d144b635f869aa2570bbc1b99129814a0aaa893c4a30b861032892c0e1019e090c00e8084a247073408a8154a217129c8854f6183763d840a451219de61ea288fc387060a0d8a88ec0ab0369446e2bc85a8a23312f428784e2a22f1af431086d2a22b0fb427c51138d2a16d2888c4cd1e55443e1688394a21b1334278510b878e1072884c74f0349441e4018818a20b1b4434785b6a207188485d510185f61e5c18750ff8fc620ba87ec5470ae943ee26684f2a1f3190c85750f7899a13da87ac6230b6943ce26690f187f213da877c3f309f143b63ef84e0a1d71f6440d86328ef320543bc50e987f216ea873c2751dad43962a98540a1b3144c86c84e2a1c7162431d50e188fe14fa86fc1890a8143762c68032a1b7192433250d98fc6435e42086c8a1ab1f7c27150d390721b22868c13b09ed433e2c6858b0065) (ReplayFast.packedGroup 6 0x33c629e856099cf165423e863a99c7338c673892f041e24ea673c20b041a253a671c919124a084448d4ce183a60e5266ec275054d335e1648242999f015c0564cc58112042c0e08f4a91d71abc2bc91b10d8d223e28e851711d50dfe2e491c680e701ac034807306fe10bc72a8cd68e5712ec27043a38a9212fc270407387463fa4395888f00da01a40398cc5084a331c6b486e899871c0c365407386fe333c6cf872b111e0e8c24a8425198e04140348e5519e2330c0468073096e07242818f5d056a36cc67343a3874610944478cc71b3e0e9c06c80c90dd20dbc17b4735852e0bda1d1c88f090a1cac1bf8ccf0242035c03480211caa339c661849523ca03e41d181c9038233d466e853d1b6206d40c843a3807e01a40368ce3056a017c39a8285074633826e4c53d032135a637380c9002e0dbc8e04d61843a16ea447c72b1caa3722444c3a50729218e4478863025622223a8c19b032a3582395c42f06fd1c6e0e4850302890dfe72c8ccf00de3954700872b1bf20dfc0378c391b650dfe03780391ad2039c1bf903906fe01bc6b480e700d636ec082806d1bda00e42128f790e5a01dc7e2812f04aa379426c8e110ea210ec703437f80de35a4073806b1b7604140368ded01b203244358e951c0a071c160831d20f23f9439c824d0f4237941bf839705ee09f414a871b1be93a5606c80c900de0e941af8df51f721c6e036806f1bda07ac15d80e70e3609a2395cccf00de01ac72a8dbb020a01b46f68e591ee60ad4383876d0e6241e4702872b1d2a35a4435835f226a37d274acccf1cb23954037872b032601b46f68f730e1e1e1c15a825101e2032400b900301591cae037806b1b760414090806d1bda3dcc383873120f2381438487590e561c5401c812f09b201b40378ded04a203c421280c9004a005c21d8447194a38443a884011bca166c0f3809b042e35a413e827f015a37d41af8e6386e206ba3f5c4bd0d62141c3f590d69cb7093470e4e5980d201bc6778e558ad601ca6f0c19b01d2026a6efc5b51ba71a5427b4db587f236d26e4c06f00d233b6676842719dd20ae18e882a9b6b161c2da4d2b907e1b2a667cd9f1a56059c6674db381b203241d3905705ed333e6d98069085e01cc2b58cce9b6701cc0378db30ad6363a6d9cd9f02ce34aa6d8c0d7004236b61b881908e2703bc3894da78f2e0c526cfc0731b3e01a4217856b19d1367e039806f0ad638026cdc6b10d911c4e08587129a5701cc695842f088a01bc2b58e0c9b2b1b1c6bdcf1f062135de38380769a5734ac21580690ad633ca695c06f00d233bc2b98d2a9abf07ac4294d3585763d6a66ac24d20dd332e8af9188998f009400b86ab0d521002654c54922f932962178e0691e3109c68848d79a5610ec74348d38cee0c42461c8390f1e4622455c445088e3a42389c1970e2521f63e08f6f1d9e1efc004814490f31e4c3b4826090e715ec32185a890cf161c2db485d85823f922fcc78f062917d62fc868f0be91d4601280171f7501ce212888d00de01a443380731a26111471e8e6f0ea2368c277852a8ea301cc03580690e5f04840b543a38b664752039c86700de01ac1d180731af621746e44073884a223425b8867198e0e8c2b8852b088e12d406d80d700de1cbc66a8db11b66363c2ae852d0ea201cc00880030216361429e8dad08da1f343e78f790e3a21cc04d8d4a80e701bc6c781bb00da366c02f801700461c4c6a588791f8a21cc6ca80730b66088488e886290f314b40dd806d00de366c06b805f0e0e1c34398873d0ea641e40a1817d03c6369c18b8d85072e3f1c29e8db51b5a0b0c84e487380da01bc6cd8017004601dc7e282511b2a367c2d982a104411c4e043803701361c5c3898f791ebe1ff403b822b02851d46355806f03261d446a581971b0a14f424547518192005c86380ac8e5f109444684b710ce331c1d185710a56136421d80d700de008401c810510ba383c74481bb09d221cc6bb872f032606546f084850a7e0642397c06d00de395401c80d9025e1cb439787510e1a078c7e28f73072e38b47c88e6290e7066c72c485d998e10944468867074615c429586ab0876111c22280db01ae157437484cd09ee032400b83f906e221741b780ac90bb01bc245853d08fe2174435c86b1ba606646b4486b833606546af485d90fa21d443c86cb0af6190c8d8457180d601a40b643a3998e10ec223844510ce12d425b8425111a01bc036806b00be009400b81671d223a1c6e38e531c1a15c4455886b10ba33946658e8508020e8c09b88d303be21ca455ccc7088a059c433806f194e1ba2435c06f00da059c7298ca9194a01ac6e38e87024221ac3f488390d96230c45a83110f2a1e5c3f186e51dc223c409b83f910fa24140ef864711ae0dcc45548b58d0619dc283486b837604843c787dd103e3b84435831506223f1417d82ff22b12266398814290d722e409b83f910d622f40ef8647116a0dcc44c4ceb88fe18ea672c31d05823d82665c06b00de371c0dd806d1ca616cc715824d1f8a1c1c398883102920024085831d109e377c74282bb06be396a663c86700d201bc8f34cc18156123a433cd35084e10bc215888d01b6035c03488671a4a34446938cc10aba13340b384f6998301a4213842f08563494212852a91970eec2364867884a2234433852b1195))) (q (q (ReplayFast.packedGroup 6 0x2ff2598c5170a422cc2862c5f9107136365cd8b89135a147436584bf0256459258cc12b218920f6255847501be036c334836f1e0e48d4132846b245648bc58c91811b19209641e88249b1b1a946c691f3242e491a6f3c98b248a2d5258cc299091e0dbc8c0801b052a0dbc7838401243a47fc6f38b18a43b0c3400d836f1e0e41ec22c921d2396468c08a816ca45f0dbc7839229a4522a4a915c299091e48d41388edd012a00cc0c883fd00b60fc4028826f06de3c1c37486650d1a1a1c3448629239617ec1ca8327066a05aa90ec379243948a6560895515724904568521da3fe429290bcb8516e612fc91751ff971212fc90e4bfd853a35ec5fe50c583be3dd68c491210741363635291f3164d2aa6132846b15522b3c132922a9af73dd42414bfd97fa09c414e8483003e088c235829d246a120c012802f003e04f491e836f1e0e0abc04a826f014a038c1328d7b03b20de41c98d8d0d4a47fc352921723e643128e0c0f91e3536369068265245135ee138826f04ca074c8e68351246e1a948ff86a51af636348f991c1134d363635291f312e604ac6c6523d853a120c91e8f7585323dd2923c98b16aa2d74922c1df0fee2d32808c60d20213e3e1d08f8f0d8d488625e9220a48725245558aa12483077c3fb523f803e088a91ec29d090600bc0c881cd01960d7c1b0801f027a48d41b7923b8cd219b437490090d4e1a1c39285db068e48e61a8816aa46f4834914d229159d48d61b7826f05e23adc2418025003e48d491b82af05e209c45fe8222a46f0bc475b8095014a038c769838b0d1a472a91ac35f07553ade2558668853b3adc14e50d9897a43627adcf5b02e53b8e77186ca9d6f062475b8540a467101c2e552318c4216da917cb952442269a916c1f50b7548ae3519229a3e62b22913c12b10f548961ec8ee0a447189c336429d853a487a90ec9ad02564872910c12b21b1432e351882f0fc6432a90fc5410d16431a90ecb7d1736436635890d8a4370174247521987e2123a852c98f16322d945a78f030d62145c85287a8a18b2c9c5ca8b01134e077c28e90c4a42f35ec5b348c391863a8a90ac7e50f2e46226bdcb9b160e26b428e82fb025635ec75150c5a18a3a8a909c21b0b75484631183ef08c9483e779831097ab03240528bd4a41b1a7c3518aaaa4170ff42474f6180c63d82875c6db21d522de03988b69bcf263c5ad89f316ca077c107860d1bcd36366c6856b1b4948260b7845b02d5481e095920589ce45dc18a4aa9954a2aa4901c6a123e548060ef81a0a3ff2d9c884c6db22122d7a8fec08502d547ee1698666a3f304ac0ef8be2a38304ac0ef8d8ca347043c09e4b398a3614742878b38a1db0d440b74bfd8cd219b416986150cc1206630e9008853b0a7423b847b04ca025413e836f031e0d841af82710dd220648fb8bd580662306247805d05e60aba45dcbfd0ad62f8a436cc3f0ad632ea40cc68708d6005c035806d027a0d1c037806d00d601a402f848f07a2331c212881911762304436812b11e921b6036806b00d221144368bb5175a0c745d148c197fa2fcc5f58b9f092e03b40e582c1234522ee5ea8b9d178a2f645ee8bc7179e072c07984a1020a140c1608f5c90331aa435388b9117a47048f388c1117615ec31984bd21da206214ec477053947de137818d01c50a7614e82990dd21a9c334866d05a6198430e852b23c347848fac5670ae630f28f9c6db2213190c88451f189c63e26341831097ff20ec3a54be582563e245ff856b17c944262bd90ea9f131a8c09591089c173e243654d938a1a159c2b98e0b09be364a8f7c6b3150547b656386431599479e28e850f156d47967518a82a3c330ec2b58cb2a3ab0d4464a51d18db62b3a8e3c5172155470645e86431181026615b80988edf070c3b748eb8bfe23aa7f5c0f31fd546fe07c82e89d170194745509181e64242847c1c9211d41f6251907c9f3b0b047ce45e9895e17a237dc0f30df53bb634b8eec9bab1ac46ea4e5b811e396a8ddc1c5237d46ae32191aaa36f03b404d5089807e422282dc0ed20b546c615e8268909b03d4426484b8936212a423c2bf108d1276033849c908b00dc422501783fa405a72ac05d1ca938162498e04a28f074467a4dc983a237226f0c03f1bc1446632191469f8f075c7e3487b8a9a4462419c0fb106520d6031883490ef03fc3ad482781ce209a434c04b236d14ee0e8853a8523021c045887b10d20a4443b519f8b921bb28cdc1890a8546560c4917d8a821a641b4514d89620b4c07150d7895a4262857c6e50e9e068a70ac1891c2920760f98240852342bc108829110394276182833ea127180c1068647223541be1648246a07b20043b35039805a006c1114eed86ca0dac1b78eec9fbf091c16b8fdea02f0c8c1224ffb83e609127f4d093046d3eee34b85f69f7303c43764f739e8601e27add04702e93d1e13f90168ddb424c3764f1f8faa12e2774c1eb23753af602c813c9bab144c25e850a9ad73a7c4aa47518ea235ac6ea48ab8d7e161c2f8483d915620f274ac369052a3b7a412c8ab104a34ca455c42f1155396e03480fb1d7939667a381489cab0a542d981f50441385626685409c231a6c1e28593006538161da846c9beb0e541b683689b6717648e24db183f63ba26cfce1504a2396a6b4c0490872168c1ef4cf58952) (ReplayFast.packedGroup 6 0x3bcc41d87df062a0c44341867709ca168c363528f90ea40bc943cacf23a24a1a946c6a323e609946cb8a92a517182c8d5528788d62b2494386430aa21a8c944c3610f66192440192891af648ec35188c123564a2c10689c2a517289c7828a18a51328a45659093139d4a1e32185510d460d843d9864910064a1c33285fd0c3a46ac54f52878c861a8c2a887b3107614747c48acaa4f7186c93cc34d0da5492635b86a10bfe3e2a817c12b0aa240ba484c6af1211490e16d866aa477187433252358a1a3be290fc6a313561abc92552178422483617d830ea3ff137c88c519586e246526d3cda70dc947e63108664a3ef185461085f50cd622ac79951e5948229ac8e9c36d1e0d463e25d81770a8145f61088314879f00c400f83ce9ac303840678d60a2530dc40c48eab0a81440688086e4a23f0b6c33650af86da0c141c383649ac30bdc75b43cf879e0f046b050a58a3a2f560958de690eb21d41b78bd522fa062482ac54d0a9e264a5ead055012a0dbc5f2847b04e22f5423b8eab0a8223d48fb50558a9a21d2817c51d1bcd3e262ff91ac9bcf45ec9244d93840e16f26bdc5fd0cc919d635186e5105e207c85587970fc620e433a86cb1d3e13842d189a68b330f3c2cc4c278a563922610c5870c2a16da5f2c4d5031e15025d0c20f223524461079216921317fc363467b8f2a1e5c3f186e50cf61392477cf8909c923b635290aa91ab2b1c9018acc919f1184028846690eb0dbc05b9195017720f405d487183224152431c643103d21865918e99163d0e7e182839306c502ee05d836f016e0e7c0e78860873f0dbc1cf836281770dbc05b80bb10c30da41cfc68d218d02ee1b78f07016e02ec430846b02ee49e40c891a3061a0d8c1bc839f10c6429436d8b1d16d221c43218de690e31a9437287af1e06264a431caa324862a1a1cfc46b016e48a4351802d23fe1b6c438886305b6088c1568097073e3a741cd86430f4e26743f790a090e31b6c3518223055a025c5938643105e2f943f990a112e10e7e0ef90a710ea0e7a431d039054d21861b782f1054e0aac75b902f09061a340178ed710bf0d8c0e78190817702ec41ec6a9218d0a767f7885f04320a9a05dc0b706de45f40c6818f02ee11dc23d883d10c20a74352836f16ce1b6c05d88cf10e2218c47681df012e190c85740bb8d4a0dbc04a8fef0176217c15382ab03ee081c04b836306f20b6433585fd1182262c58a8f03214e21d63a487a6853b02dc1b7917d107a21847838875002e468c14e891090c7005c011918e853b01bc034801700461a942b8852b04460ab424284650bfa1ba445d829d10c6083c4604875812a02dc23b836f22fa06340c7847b1fde217c15381f710ea0d8a460c6db0af6190c45fcec70b5122e617d8ba090eb3fbc05d82d90cd121861b78f07241a474405b883d22fa06340bb8477012a2b3c4308aa5129222e454386431fde1b94155874f012e429a430c8c9016e0dbc04a847b08ee3c1c8be818f031a20f44308363241a05dc7f780bb054e0aac1c88ebd012e12146c98a9310ea429c4aa4875a3a21d2c3a7883b0dca47948f6486186de0c2c464885f9fde00cc05482aa907b11dc1b780951da60bc4895868b0d1a0a9c155854106c602a40c6838923a6038a1b0c6db0af6190c88f429d90ea47e446a40bb9fde44a407140b7816e495414e846b04ca244c05d83610d4a47cc47743618d4647cc48440bba40622fa05bc36110be3b7414e80af001a02ec05b80b9011220f46bd84830782123c14d86690cda431c80485db184a309c60e8c210b7e307c213824b213e10321b0c85f10c2217c93c91a311820d7c1b0802506de09bc04a883d0906038c1e081cd091e0a6491d48c190be48d2430c0cb24f5217e1b79181243e063c23b847b04e20dbc14e8265012a11ac42f803323ee02a4460485f90be480c430528590721fbc74c52838c2218145015281a18a1b2293fc6b315f149f606f83949df73bec29b527b8322033c01784828fef2dcc3fb8b84a4f3006c00f819101be120a93bc3c124e543461fd90d0a4eb0dcc78352738a4e13c2938c69f0d422b1a937c6ab218d49b603988e691c701cc47148e180e62382935c5251e55499e0c7827123ee00cc052926187f6123a8e3c6b1238d49660708482a19b147486686caa4a70484188510985f60c4a5fec0ab06ee44740d8812102ee0c443418536804b00949294aa985b60e8214ec29d17fa2aa4132925524b2498488492669f533ea43644b4d8a2e2d32884c6a508d64424055846b097e1a948f992698a3a433436486b116e5499e1bb8f0708d6498a851c643214549962878b70a4c71a948f98b94a4c3495413286a508d647cc5c25259853a2ff45c48b6724aa496292fc1772141496625f925924bb02ac5c9851d219a1b2c92dc60d142149661bb92579e0e2e6a554caa924ab0ddc8c0525381b6120a866c8390fba4332920c6db0afe1abc4169240a4a31f8c403461987de1862927c341249b073408a8190a497147485552498d9247c641c878f0fba47c2923d17709c53bf674c8efd10f549165d086caa48320e4363523d86f23c0a469c81f0f6620e477988d30d8d487630b8587243948de0ef81a6a1ff43fc272522ba4562122917c6cf19d148ae3f68e9916f9487635d85f0a42f3bcc18a51658f1a0c3a5fec29d107a)) (q (ReplayFast.packedGroup 6 0x5e60bc812b0aa2064c11280bb1dfa40bc1a583cf090612ac33291f90c461b6c3518b8b14ea2d2c25f86450a3643521a5c12b0db61544351846b21ba19143d988490fbe20541a5864906c218bc5ca867f0afe138c91a8b8e86971a8c36d86450f663bcc33285fd1e0a2e54504834b0416442458050dd8d4611ac8b18a6c9dfb15440c980bb044a430486e8551032602ec0bc812b044a3bf42a886a308d6458e1b086491af63c1635186db0c861ecc40188c1235608445288f0514e944a610888c09dfb11ac5c28efd16e5437681781789d631b6c35192908607191452041798aa2064c112817901760c0c75886db0d4611ac94450cb8d0e1a242f84eb1844a05e42a8819301762b241e78483095647e456843038c8a19d45138267879e188424184ab0cc905e62a88193044a11ac0bc839706da02ec10982670af61b6c35191f3251a099418148c7a4be0da2181c6a310921fb45608a83097e42843598eb102ee0be41b44267844a15440c980bb04261b6c3518edd0f6620ec56483cf090612ac33291f70bfa188c5658a9f0a3e46b2109c645145105e636d855103261a8c112846b2196190c05d83610f661924401928b02f248ec54f41799452154435191f304ce190c36d88490fda1ecc401808b0af62b044638acb097e428435785ff24923ac40bc88c123520c0c10983d70de921c60c88870a19715440c9822501762b24860c3cf1ac2120a438c87106cd364e2818d5094431a948d048c5a2f2139a1a5c3051b2e0e1c35e834b1b620cfa450c20f137921d620386050a321b2441f880f0b951de617d86b70df919d63218645144119be3578a7e844b19d411291291325089633a87790d5246bc43a8be5044a2c742358aad11422d9c36d86450a9e077c33748a1812a11ec0ef862111423eac103866d05b60e843d3878f241a432c517466f8c4247e4336864905b60e843d38817103e19bc31742258ef21aa48d78675163a1de433a809510ea2f94112846b118a364a7d5c5bd0b6e0ff486e4f1d86f23c72462c6a516ce296c5b48b370db619142a781df0a421b943ec87b3118a1ebc3cb881b107619cc1d0863304fe3a7a6c9c67515591de633a887508d61de26b5d18b06291de65568b6714b62d7c35286db0c8608442a787788fcb18344fb472b9f5619b233ad0c110ea19d43f2809517ca08943958d931ad53ede7db866c9b271a8c4a089ad0c8a153436d86e5105e1e5c3f1854d130a18844cd90cb1dc225a41e88d93241935ae43a86750fca02545f282250e561a8c4a08985135e26b42a6851b0db6191437287b3243e1e5c41d8c21040e35aa860c8750cea1f9439589548fcb0dc40c485410d2a1a6476f85bb090a06c2112c3ef0c4608942da85bd06e2062434b8ede8e5721d433a86a9235e4304095872b0fc9445e90a887a8fcb15443518b2d14921b6c322882f0fc621ec58f472ba18221d4395809517ca19d40c982250fc92aa692391888fcb2aa43f2851b0a1e2cea3f2c1df0256445c5cd862103be04ac3f28b7ca22f154435186db0c8a1b94417874f0fc606848c784e2955329d4531862103be04ac3f2c87b0fca19b43d78aa8a18321d4395809517ca19d40c9822508ee11ac86050cb869a445a860d1d10aa2064c3518a2915a22b3c54f86210c8a146c3ec881b0cca19b432482cd0c5e198433f8c211ee2432a395d02f012a21d45f28675032608942a891d10d521a8c5148acf153e191428e882f0f66312c3f1883b060a3c8456585870c2a1afc2da869b07a21caa112c3ef0c46123c2da86ff0d2e484403786a907de188c24785b50b7a1a5434780550449241635191628ceb19d448290c1135a0dc492b50c18cea241443a846b2182465423591e51282153410886430db61a8c3bcc7d9100a1de2911c6bd24f1479632186db0d46254c2a683610fb219244028f05128e46ac307891aa183269c1b88f07172919d64828675225226b2856c211117322e47514675a15a241423590c10cea46568ca82650a9a480a33ac51d0c861b6c2a68674a183269c0c4851d06e206bc090854d1bcd42b6482912912a93dd685190ad1d45312e3518a830d6615349254a5f841a273a3bcc57b0c8644642d483d10bfa123c332866d012e192416d862f0ef20a4a482c875250e24148178a5f18962e6c35391af1659312e5c98a730422191c0958b9b062a04ac2a886a30cf60f645838b492446077c16d8f7494bf04ac2a886a314be43046258a7123a62912860cb9123a62c9252fc12b0aa21a8c5238a5f189708443238b9b043e0c543cb86e5069a312a52fc12b1372083c18a87950fc621ec52f4a4794d2077c502820b1f32448418a49058db621d4943812b0aa21a8c9478905148e190c3d98ef322fa3a7609591891475291e48286db025615443518a6d0c8a1ecc77991891601241636d812b0aa21a8c23589050c8647cc1b087b304ca192477988031b2e3a748be8a471e0a26cc51e860f23553a7636d86a30aa2190c3d987df1de60d84324830502563a7453a8f05062a0c441078683136a0f6427249058db604ac2a886a308ee025486091e50c8a1ecc779929306da42bc1c38f07031a241477883aaa52727741058314a1830c142358a6d1d3b1b6c35185510c8a1b943a787b31de604ac18a83110d0243ac132828304fe430474e817706f20daa948c6430f66) (ReplayFast.packedGroup 6 0x49644844a3d8a8e21824a9c13709ed21861b88b8514ce434c2478b870d5e24cc34a86990b6a0d8c2fe837910c22802499c37109e213dc286812103521b241b4883905f237c2430c2df0e0520be860854713391fce34f90b88adb15b4140854f0d3e1b6c321882f0fe611ac430846b0d3e0d8432486430db61b943d781df1efe0e822b6c2810ad9238e0ef8f8e8adb02dc35590c70ad91fde34b83628adb15b423590c10fed23567c286c88fef2c9c0ef87f68adb152c7828b84850302dc35591af05010f56306892c853b3ab4362428382424622140c28315a202dc266854124d611dc23d828305022f9404a83d511c60a721eac3d51c2a2cbc4d783f9099a13dc35281210a8205dc36d92010e9e1b943228a7487ab38542a789ae85070a0405b82831d3e49bc1fc84cd09ee0484278850d10ca38542a7856d10720f54364456d8f1e0c544a0820b12590a0e14080b70db615b446a86db0d3e1ecc41d83f910ca133414184f0853b06341b792670539235605b84cd07f213dc09084f10a1a1a7c46a88ed0f6619dc90748d5816e0fe443284cd09ee0484278850d1c2a1504935869f02ee1ecc417883b0e9a48044a38f2112a115b614080b707f2219426684f7024213c42868e150a8249ac0bb864511aa45e44998a3d14863c8441c87490ada069246ac645016e133470a854124d60a041fc886509ee0484278850d02ee45e44a0864514a229bc9008bff1e4121962c386150b6915b604b848e87ab1abc4d5428396521abc8614281816e0a041418e15135d0a0e2a7828285233b0c2fa4283816e38548bc84cd0a820a0414186a5052249ac1ea89831b1a183c49543d5965e11ac266854102ee190c35286db0f6620bc1b0920310061d3415f90a72402048409484f707a244640768211225e3e4c04e429185022e52141c17708d6289c8ca8953158e2a448f692710db61ecc41788d503be200c3a681a10346048414184f707a24462140d179050243ac37180b71c2a47dc14884cd24d611ac90a83d5107215b4365860b13090f562bd84cd10021e3c40b91ab214618bc1048211042a0afc432893504d2182c3b891a907a20f5427b86f102420bfc18852159c2a269a8fbc54f050146ae26691aaa3cb04846718d6b223146ae400878f223246ac18a50eb816e3a7e70a88bd8a9e2552140d179016e22f414080b71c2a3a7c266869f0db61ecc779883b1006269c54d850d09e20f4467191189d3f190c322893a850313349358281164e1a7c52491290c162c42181c64306050a0634f84cd0a8205dc36d846b235a1ecc4178ef310761d341408e9f0a1a43ec09092009d3f3a7c36582110c162942140c69f099a15040bb90eb024213cc2868280a1d71b6c417874d24010a0636d869f103e1e9c417874d11da29b433981df214e43ac14083a0a35b190c8a4c64514d92a6e74f8211128122f605b8e1512aa45e433a80b715261a7c36d882f0e9a1ecc401883b099a15040bb8be50d560254900812109e613dc28683d107f60fb475188bd2352182c54f48bd917a2a6c53e8f21060a452456151ab87a2048427b5197a31a0c528cac54f12a5463e182839106c545e693780b6a2c7145c4cd51498d7e38425a7c1210a1a13ca112c517169d02de05b822516cd440635291009d8f1a945af912914b508961128ec721bb1aa48d74909921209ea4c4c5470a9e2622381c7030d8d08961128f051d8d434e76e85870c2a47dc2da84ab07d2120a829c605166d3b1e05b8ec7044a434c82950d5860a0daa869cb5708d6151c8694475812a038406f847500660e541868362a1a7190c36d86a5105e1fcc74c8b52a143190c8a491a8a0a702dc5af4f05907a4302763c0b71559312e323881e900f0f648d59197100d1c06108820f136505e694286c481773b1c8d440b7816e02ec0bc86a7189502ee05b8179044a02ec38086a918973c344d649098b1a48b2380cb9304cf15343518b89159e29cc5cd86dd0c8e084428e8700817715344848225016e153405d8b89173612fc92e40b7816e05e41128f0504ce1a9c786846b134e2554351854d189617f486d83609e0b02dc758c6a7218d363649f91291349312e4d3912912811ea640187a8816f089405b86a9189646bc8604c4b816e15344844bfd897e2412484d2550175231e17d882d21a50d2e1068eae82f7183450040b7816e05e4112846b0696231c2a686db0d4605ec4d78b9514ea498c1b88643042209943d988491de61fb490690a1161205dc829417b897e153436d86a317fa190c1b092031d621ecc42482bf024e20ec3f68533214212940e2817b0e8a1fd4484865097fb1b6c35189a714da0dc4322851d109223b43f686730d6642848758b0102ee099482948c78a9a1b6c3518b8b170a299c28e864304221c021a5c54d0db61a8c4aa867515922b0456883712406312c4248265060a1fb446340b78db61a8c112846b0696153405d80b7172a2e2c32187b310923bcc3f68bfc816f0dbc11280bb016e02ac15682070d4614746c686430db61c026c6cb85097e49a21a5c179044a25545648ac115a2152425f80ab139e18348664179844a05e41a58f05079e120c25591f90cca17f42a881931b1a2b3a782c1790aa208941a58acf02563c12523ca4716493c163518b89172629cc36e82110c8e369a77ec6270db10d2e2a881930175)))) (q (q (q (ReplayFast.packedGroup 6 0x43461e5842291831a8446050c58b6a017410e47f18d621fc2596c5291659430e02b81b2a183082c500490f921e138a715ce2b0a8942f61b4910f06c942e60678562a1571b6c5cd50a787a243d2829c2fb17f91ed60f486f10ee209a21efc6eb0f6a0f7a7dbc5870b71208e25f88229f271aa42c3912c92231b6c4884f8f97ca1e5c187867d0cee42aa599d053166618444f84aed8d661abc5764f678b1a0872790c0a724153c4e28d8ae49deb0b7c1cd4b3981a2267a598cb3916623bd2782cd6106c509de011820504ee038a77dc0910052242205bc0b7090d3bd65a8851516693b1635986af16052a5e28b8a96955f145c5574e9f8d661fca715c4a90ac5385656085551571382e34f8e0a9be30d941b380931ac13636048809306cd3586185830d00652ffe048808f03652ff63528ec497cb210c85e4b97858e09ea5bac527165b0d3c36c4ac58a2e148459d4abd80c63d9a55dc1370a4a13e255ad0af1b2e05dc6d88535213a1afc5ba4a478a1a13e24c0c4bb0d062602512c20b061d26a62fb85f3095e106a4cfc0dd03ae3bd24cbc6a91e19260692984f683f307e410e491382ee14da488c6dd1711243e09081ae920f082c90648e18d6623b245ec6dd17f922de3d383a0834f077c1aa81a6913f0a1418a45999d5e20e4340889e8afb19dc8f1440580a602b2140d0c50d9504a60948025016e1aac23585990502101455e8ac524e215f48638a248afb151c36e864710921fb474c8ab4880b45e4140802502521a942358b890e9e1b742a3922a850302dc0948e930d56431c8604129804a2b3c09480b7099a385401286ab218e0a0420289a3127a0844293852313023be488589a9132e087c28a84071c55101674984cd0a821aac8638177080a22dc323857d148a06843a58911137122de2be8a468e9f29cc3238b92880b153c3528b2d14e62e4c108857d080a06822bec1210a4e43ea202c74b0e9e3bcc372867d06250d56352874b0e9e3bcc372867d062106862a792008253009405b8e93099a38542a0926b11c211ec5f2809503420d541fd8033159e07941e884cd0a8205dc2358128877b191c5374129965a2e6c5c989ad1226243c5a481df0a9e182c29086cb107220fc42088430e921fec3d79201214e15d478183a1024604a407681cb092e0adc39086ef16fa15f4263840507790d5605b80251c2a133493584f709e205940b38ec31d262cb44d68b4903be38f467441a19d261334935817707f2219427b84f1024214345968b9b135a2d245cb81df1e42153c5ff81a0804b009405b83550b331aac2cc8483079a49da2ccd1af218e35821aac0b7004a1aac8638281235a02dc26685410d56009437483590a462f9404a83550b321aec93983fb116e38422ccc0b706aa009470a828108ee1b6c2cc83d1170617f456486a12352201445e87d88b3302dc55d802486ab1a9405b84cd0a821aac01286e906b21b6c235899f0fb2206c1aa861b0d761a6c2bb90db0c5d0d5605b80250d4a1b6c4cf87d910361ecc401881f0ece13342a0828108ee2f941aa868f0d7a16642bd8abb07a2169c2fe8b828b331aac374835b06b2431c93b8095120e49cc1fd8033043e3f7c10243558d561ba41ac8355218e11ac34d85770b3207fc317864924e60f445c186690bfa0b6c8d48d8d069a42726c6cb8f141229b4580820b1d2d2e0e7db8664933f02dc0128e150d560a0455d899f07a2431c2a7852723ca43ea55fc6bd0a4e3c4a55dc4cd24e5267e2a789a6850313341fc9272804b02dc35590c7004a267c14086db144e191405b8e93157e151c23590c124e221243f68e99156d267e05b86ab1e1a267a537c2112201267e05b8025050229bc937899f1d261a9423583610c922aec267848301c2033c17b8668957711ac4cf86a506c2192432186db0f66200c55d83d122322ca6108820f13752aee27b848f0cd22a6e02980fd015929be05b926f14dd267e2a3854f133d29be05b8e930d4a009414086db08d643045c18a6b0a8e191442487ed1d322dc2012c0b70d56431c05b8475004915b66d8836288eb1aac78640258502009401884830956033c00e80b71d2615b434f86db08d6430451e80ad0cea1ecc2478a6f10060f442bd8a9a804b02dc93780b70ada0a0455d8475004a2ca433a869f0db62a0c35990ab0a2e2ae2594c547158100961b88025012a0c14484818716523a8405392609653025486880330782123c0d484f692130da41b282d104f511d61b88e93004a0fe41e789091652123c2418305014e11d2594c37107f20f3c484848f09060da405381871d912aee2b6828108d602dc7498a3d24512a6e6bd85a694df1a7c51e88490fda2aec74c8ab0947b151c2a7894c8adb02dc749856c90c30bec8c9482f8d3e42aa2b6c82f016e0a042b686ab1e1a2182499c6b116d5218605b926f10c21b6c321869f0f6620ec7799163153521862a389a0905f02dc2b68281105e21844bc926f164e11ac1fc90d31212123c5918b290d5e24ca430c0b724de0a042b68a3d105e02dc34f86db08d621845c28a6d0c8a21243f68e9916e5218623583f921a62424430848f1266290e35786b116f124ce1b8893309761a5434c85b506d217f40bb8efb0d8d28f605b86ab218e43044d3482f816e49bc4178a3d0a8e2c8a51ec547147a0fe45c24a3d8a8e28f45c28909879e) (ReplayFast.packedGroup 6 0x227e40f87b30f4e3bcc44f83a098971a8462552878e7e4502942c1df0a9e15d293dc08f012a123293cc091012a151293bd10b090d49ce195869aa4e3053c1a152698cba19aa933c6910d26047a931c58b07d616d204cc0eb0131497e39f8708a4bb17ac34d4af18d7e17da56ecadd15e1466e35f8ea1233504ce0998032a4b3163410c85b6a4af171c4f341878066061c6f8525586621a6a929c6590c79492e2038b7ea4930fe4247524787d6133c27b524387f22192920c6550c7948d6048809306d148b68a1866a8f4702543d1522b83ae0d92914c6110c0a283290fc5630a8546de07091b6a42b0b1c166863c9d3f16242db8e9f241f01742da4f4981ba3d228dbc0cf05ed431602191b683ef1a5c0fb90c4a13700b484d47a3878200ca327c64f0f4a1e8a905c0090ff94806266895295bb148456e47918f220c3a8ffc33f02c20d1a8f9c2d5048547b616c8660835f12b420e4181830206ba65fc503197d479607e905095cb11ec2434185830a1502099c13306e2061c0d74add95ba147457251e383060e4c0a881d88a3727a428d89f4a38f1afc8cdc3070d35465e54f88b915cd46565a3860713d545f616f825ea293082c12f512982321a6a88cc9f707462802869c307067d41468a186689f1314745254e9f8b1219047d685b6860f0c1c74f4a4f949e146c52c4f7583aa05ca789c3511df7053c0b64eef8d3e4902763ca670aaa298a74fc3090065397e16b82429a5723fc2aa88f69a1723d428788f697cb346c72f82511c99270e30289c2967302ac2454af19e262bc2088c11102261a6a595c5290da129ce5398e3b04aa342a566c34d067d1dbe0f5876e956b290c3634a7384a6097468040a181420aaa1c4c38920a11dee1089196851b08442d6877b051918ce132863294df06242a2463388d618ca52fc0cd01960e52317c57b0c5d20ae67c8dbf1c26386c710882b1bc51d3e16583948c3f1b6c5b343ad8c3e1b4205bc997016e2e4c05b8997075a151c52f874f1709297e2a680b7132e2d7a1d6c3ad0db602dc4cb914916e6267e34f91c6875f3bc41d7490f89320afc06248eb8d42434a05bd20b016d15f62be85a8917b0fb424348038c861b6c35082110f663bcc40191ec84ef1acc13b48a187ce13da3f2c6470fc92126350920084ef15ec3218276904703dc78d47f19a5616a205bc475016d1f9635082110f6616b64018ef3062a0c3c09086810b5a13da1d6c47507591d3e2668b388697190c8f142678a2e1fc205bc3ad0d3e265c133834b0a9a14743a787e51222208c1c380b71712207c42488390fda3e241a48ab4816f147405b88eb114245fa05bc51d0a9a1a7c05b912914be45fa05bc69f0c1a244450084bf109222f43f680b6904724442a6882314e62c1c5378ace9047244428e854d0d3e15ec487882322523a7c54148239222208a487ca67097e2b323f2c9970e9e0eb41a5851d0a9a099c34f8189215e1f945398b0717ca2b3a3f2cb390976062485789970e9e0eb428e854d0db615ec4878acd133e1f92566c69f1452231c51d499f8d3e44a410691ef23c5243e0c490af132e1d3c1d688238c1a1f964e789db14de26f23a7c6430e9d0d2e1d6899716ce0d2c8d08aad0fca3b1a1a5cb670af6479452d8267075a06248578af30d6627dc13bc60d0695099e1d6869f1e1209dc48891a11046147413386430dca21243ec87970fda201448784bf117a02de1e880b7090e154c2358532921f299c8be8ac091d718344de4823a3421a7c52d8b67155a1f948944277875a1a7c4cb82770a9a14744118a730e9e48045674823875a09dc28e854d06e206241b482650d3e1b6c32187b323e61f7c23585450976243a13bc37103120da44848203004636c41b28edf1df647944118af307263bbc13b84770a8a466c2438691095a413c1e885fb11d62d8a411cb6706e206241b482651df60c5c85e899f0a862d4c23585171ee90eb61d68f09132e2e521d6c3ad1e1229d21d6c82323fe3c24538854d0d4242ac56882110dca1dfc3cb920d1612365c1c3834904ca0eb416d828c90473c2453a8f0923fe153453886a121561b943cb8823060a2b4490b8b0890473c245cd8f0923fe2b3453886a1215615343ec880510921fb4372877f06e22b445978b8b042244641e88b2b02ee208c2a980b6965729c41b48265232a284a566cf0916562b3453a4b2b8d322ce2566cf0921561a8453891ff0a9a1b943bf818906e20da4132920f159a2cac8ca8a0ea41f47fc2a689971e1242ac53883711df606241b2836904ca242401181890d420dc456882112252498c37285fd08d61dfc8cd828d1dde413c9214a718c8e190c538520b8d1a3c328ffcf0916d145f63508647042245f48ff8f8ea40703e425c520184223e3a695c8051a5547de30689d0a2ff45fc36548c78d66231a5f2c21105f60c3c3cb8be4a3db446426f8314a3cb191c3218a56a3c71b148bfcead22fd46b635d861b0da515b6182856d213946ae10888a0a34315342a38b5691432284514519584220b7c14651798d7649ea2d6c3d10b59458e09b852709e544be2bd8630a25b083c88040bb8db602ea59cc18906e2151486f84771672158a887c54d0a8e2a8a880d20d231645fa87dc21123c645fa81ed03d04c52e0636e86db1701173611785cca1d70fb455d4fd380de3f4a869c2112341)) (q (ReplayFast.packedGroup 6 0x27f45b8820f223a4ad295dc2a1043d4ae6340830ea56f1aac5a952b5843e4ace2b98c2ca5631aa4027822303ea087c37388691d720aaa957c6e708ae21dc43482aaa483191c92052ad83ce4aae15a82349fef029415749a59fee01f2479c6a90d4e23cc4d252a981e6227a953c6a7254d494e34492528177190c05d52a7956e1a9c3558b5102562662952c0511ed94a8e35486ab1ed92ffe25885f091e71aa4355851d131521fe09086e70d4e1aac5ff887f11e53fe63738ff8a5431a2c06a92790ab94a7e27f84fd19554a5e35f83468b9b1adc2e6528b8b3241bc3334f879f0e4522943c55117f914e63558eb4879b0f3429c8482a4bf04440195241842215f291ec2711dad48e6107857ca4570fe4278519f83a248aa66dc06100c6019c66d4e31892a126471842e39fae095c1714ed9a516147c14e436784ea0d9c1b18697023637243204dd18b1e49026aed19f1ba23572075c28501d63b628edc6552105467e0cd8d5c9ab7066c0ca8d5aa3270b0411c51618b8e39ca6c7c4a3233d362e3518551103d36166c28d4a9b03360469f4d879a9e361c0cb8d909b0b363c0cb8d849b0336040cb8d8a9abb359c0ca8d5c9ba306646e850fd940e273410889ba958f082c1068ac6a1bf437c53e820b1465437e107820d142907e602781f89faf00ec7eb509f84ba01fa845c03b00f140c60858144a0530dd40d850278376078a7e0c52d03210b8e7e082e2a02f175434d4fd784ae01da7e1c3bb0936103201bc03700f13ee63dc871c9f4b013c2da82229ef707ec167824096b32d6428e8b8c9e4f129c1e384229ce7427c206800d0026214a329c4a50ca537a603180650641379e190890b00c640c26f0c47f0a89166616b82468afb1664339857c8b3316643634ddb825615446f348df81e2237c03d4dc38aaa43f2382c7051b3523862a388b90b422382695c8371b35231e35288c69a17124c25c4d07847a0872662c54f204d245635091610ce619c445f490b863e0c840e381448be7163c2f948ff8a96207a47bc57b100a206c94b85a891eb0dcc7e147a380ba1e8a473c5c90b8a39ca46cc2b51f7123560308fd6919b3ca412248c98bc241aa44ac0f905ca12e43eb8788820f00e4083819501de05f492f8078911f405c21190d100620cbc122488d878e3b7489d858f0845220e24d83bb081521660e0814490af0724814472f9bc2422c41a44c58b1218f206dd17710f501ce078807a80bf154c2ba40179192036c02f8017098a23dc397850d1b36210c3d780730d6201b40358167119a239c44a83490a4a236447a854d214a220c1828f15068e34ac47f8379198a23541cd81dd05ba341a0f7c0ef106a00e47b940db862e005c26288f70e5e143403986c311ce059c29283511b3620e43ee88f510f604ac44180730d620e5c1ba91db01b6035c2b18d2b03dd1cbe2868d9b10721f74039872f11cd15c62c790be898b245400b852924d9005e2b8805f1192005c26288f710ae0484036806b026e220c42c89150d62464c6cd82f905f6210c46687af06920d1c91e88d890b301cc77b88e690af01bc0358517122a223427e84fb0ad236ea262c06b00d205ca00bc8f70242017c03580690042005c68588f5027a21ec3f1884102e623dc06d80d70ac603641b88d9b122a2234793834d1a560e5486f80c983121a641b2405f8d22131406491631a16017a064c05f0a1a01ac034816d254213144468d2b00be15a4286868701b2032403580690042005c011813d02e64434366807311ce0fcc11190c705ee37a444a44c580be223c48a405f80be13144468914898b23dc262805f1229131635e86bb119a01cc4738529121601b4035929f1b85017e95088d900be34ac262405f898a017c0ef885680bf017c26248578aa6376c441405f8d5a1b2442187af074203e402f839d056e072c24b86910aa620e43a4885700e63c6a42bd0a910b1131695080db01ae23dc42b856311b21ab436488410ff64a144418317106e1f9c6ed88ff098a099c2848f53250e1cca6edc69121bd341e36488370fce20e43f784c504ce3a64284808909262af242bc8c9119a1ab436192a100d601a417d88572325331642187af03c3078407c83a090af048491c450786e20d92115c4a303ce215a0f7c6c9106e1f9c41c87ef0fba1a7c02f88f711ea23fc44a887b097a235436e8e990a6a04b446385090a0e03dc0dd83bb093605dc68381ef04563312683c06d00d2341c6ed8079032a3e92447c517111d2376095918890b3437c42c488f80e62374348888e8e5f1494035806911ea1cbc43d488f8a1a3cac44741e381de078c7bd8078a5431a1c8d74dc39b86225294fc06f00da140c27e890b112a08bc729529d87e643d246ac54d0a3a235294dcd010b92344a89bd13700f54a662818830a52f42241038265054d4a56178866ca52720e43ee8890a5231afc5788697068d42de1b790b69ba7374c2dd528fa17e09d43fb528d9ef201e2944d1af1f8d46fe1699155239946a62f68e5ea25f0ae48df448d81561232317c6430c5d4226321912e931315344c4507f8c8646a272dc1d71cb533761b78cdc9fd703a48444855858a2152672c06519c91c4e03187128def018c37b487d80c621f242bc5c910ae0dfa44fc43b007a01e2418cfeb085e3b3c4188011000641fa145c89f05131b7c144828b116d) (ReplayFast.packedGroup 6 0xec5b68317029e05c460a80b102863b3c38692b51e271c54017801b0d521aac212840108763282058c317017e02c40e38cd5193a0c9c6354b6d8d4e475243bc71505e201c443b4ab398922fc44f8cb77254d21de28686a920721a9c5b68b771e26312238ac01b0042009c01682f305d60bc438a8085084a27c433188770c3a117c83d824315663fbc2488ebf0d5240e408186a706a2058c0ae831725ee329c60a8cb918d630ec2e482c301ee06ec48686f6a5ef2db45bb8c0709fe31425bbc6a70d562ddc287851715552dde35486a70d56143c28b92be96db4a9c2b98be295671aa481c86870d1a1a9c345814d04560d440b192fb068d08ae3548c49191e326c64a8c0d192231941d984ff0b9208ac559820f16d927c6179801b0e2a021417886a92072008401386890d0e1a9c35582eb0cca27c432d80e3029a4be497b85f716ee114422a83511892323c64a8c650b46093c4f78a070a2627e297bc665029a00b4343868d1f1a4bf497f834102c64bdc8f052ff805a3e340108027209e0c9c8fa8c94a5fb0534343868d0d1605a40b2834125f7073c08f52f9836e16fc212810322de305c18b81430e761f145bb85ed195a1254208840d09fe0ecc65a845b19452dde343868d0d164a5c1a181cf02c6047a4f8c2f105d60bcc38a86650042009c01686870d1a090c4f8916f029e0d1c1a18c17209e058c0b48cbb180232d4501c4fd254d27c6175802d048619943549039005e27c45018c430b8e27ec6284a0393e20bac016824305e21c54343868d14062d645bb814f02d20d0a5bbc2f105d600b412189f105e61c545018b590cca008401386870d1a4be41a38343209e058c94f85c7181231ac5f58b77254d4a7e6098ca717ee4a7c9534b598d4e0d4464885c718c9280e332802f13f527c6332802f13e227ee257842293e31c54354903913e227ec0b48c4893f71aa481c89f118a21c5435386ab18ae2d6497c8c0709fe27ea4f8c2f30e2a27c400d80850d52116c0b4815f02ca4bdc6478c97181a32442d1850316d927c6175802d04860bcc38a86a70d564be45018ca713e231a297cc15d1d7f30cc657c5731929280e50186a70d5627ec5bb8c09182a27c612789f10a3a282a5bbc6650042009c28184ff196631ac75f904f03a2079c1278c9d1f3a30a24fdcb770c1a27ea5ddcbbb0b8a171c6574bbb98de170c6344a038d521a9c3558a0316b2093c635471585e2006c97a814f17460c5c35490391752040c01786a70d562e9c38a8425198e100431486630376050c5db85bf17861ce42138f3f177217845d682c303ce08ea38acba717761c5297ac6a706a22eca5ddc573177a059c5d94715974e03dc354903917520bcc17588bb25ee198c5e184990e2a1f4c25c471597862e7c0178021004e1a24346868b04fa3dac38a8feb173a0a6431e8baf057e07a4135862d177612a476080e30a7a31f60a6811e91772e9c34ec56b177d0d86354903906c200ec97a436181e61aa481c86ab0d3a09f445d80790e0e1c24388876d0e2a1d643eb92f9197630f462c8feb04b62f7414c8c7d03d212e410b80c3092645d41b0826aa5f3125c25c52f78042009c346868b1d7e07540e8811e9f2b3e5425c52f580722f9a979d15d22ae0ab2978c4a5109d45be353835119313e7e018801f22dd331e6638439086e10ec65a8bc102d23262663c425198e21a47cf92a31946111c5db52a380ae4a8a7cfcf9f085a111c5dc4cc78cca109434686e705e64bc4977848b055a18e466384ab1fe2467c09452f19946111c2218bb7194205a464752ef8d521aac02e848b078210022f9c6550be5389e7ae887d1a3700442054cf999f2389c726824d1a3533e69778255049e33e2977ce1304b63402976d06f1ef6374294cc49725312f9676b81cf06c529ce5398be4a5d707dc10f526d8d2e18dc6fa51758a9a153c49045618ac2373407149dd93821c044ee4735a42a1964333401980323b942ad40198cca195c395866d24da006439a81d101c603f48a3848a8e6b19942ad847f0cae1cac33687351e0d006600c802b242645d420052e981fe4a1e02880848e6b15142b186910d2a032c3698641069e1cd293dc4bd0a26138a90fc095012602441b586990a89361e09592868ea31d446c3518387f249ea6e6c0d501a20254048921e9b130af437b4d7f8d261a5c2f84d63a30635fa0cccd631b9a06646c4517581aa03448ba855c9b0b024c04883051dad35960cc8d6490d721ac6c24fbb8d263eea973cd3d0b463522972c095012619027fac4ef0801127624e8ff5237521e643c8312a5c70fbc311848f0b7a3dc433652e1a216122a96fc3f91ba544b6321912ca5bb153c4b6429d853a41fa76cc60b1db14b6e1b7829905960da40e780e2a5b31b8c91cc60d24714b5e2a7854d13154b562a789a0a5a700cc0c78df0a427024c04a903e87ff0ffc90952d18b1a086487452cf85fe048c18852c98a9e207a95dc6a92575320e35486ab19063f246424f9fa5922f02413cf9f104d4b362178c50a59711e431d52c9885e32b2963c42f194d07b60f381ed061d08de0f3824d046d4b1635386ab16614b0e64892c1892a12e295fcb5d041e27d295ec4a9096218ea95bc6b322be483295ac0f300f14a9e95392b70d4e479a81bc05d206e1002953d2b7256a147495352b582424adc35486a70a3a))) (q (q (ReplayFast.packedGroup 6 0x1d6443b8cd5046e0b0c12685bf03ce3cf410b8c7f0b8e168c6408c7718ea12bc81048778d56302441a8f5317d6307c0d486ea904f1f2c17886a706a209ac19383170e2a0a640a38c31185e0aec0798cd484d70bc435387cb06a20c5c0a3803b104e05840b3826b186a2f8c60281c7020a050c767870d10ee331c61f825b00f921de3e586a705e2209c0b0826b180a059c5f18105186a071c43b8351062e198c0798c4109322112135c87701161f2c41381610e2a051c01d806101de09ac60781bd057a2f1c3318c1909321efc7bc8079113e10942178c112546304a5e3c8770f96209c0b0826b181e03bc0a381e904fa331c84587070eda46c2135c0ef028e21dc0f487cb104e059c38a827d03762f1c5f982bd04d6331c84587070eda09a2135c08b00c2198c60184990e421efc7b58f7904d6227c3168bf5090a2fe25e3c0ef028e21dc0f4808b0d1a1a1c17886a70f960d444138161068e01b418b8715011e00ec03080b10d52041441a87331d9e1bbc38683b100f210946638629047a17840198057113e10bc64f48778d1a1a1c17886a70f960d444138161068e059c18b87150532051c01d86a918162fb4618883501de3b3c3868079084a331c31485e1085e31da413c7150532209c63d85731861209e38a80710d4e0bc43e5814705320d4443b8bc702da1aac05886eb03520c5c13e81e9179230d4602882718352f2638a86a705e21f2c0a3829906a221dc5e38bc90ae632725e4c14703d21c5403886a705e21f2c0b686ab01621bac0d48351062e09f42b98c151852209e4138f52978f0c5c0ac832d17c62fb45f98beb01de0af466a487785e21a9c3e58351062e1c5414c814700e204840b6832d13e230ec63d8c6b01de0aec66a484581163622413c7331ed646c23e5cc3301de051c38a829918e607a403087cb04b6093464c8c650cc601b464d8499108a1c1c845889f084a10bc4138c8e908b0afc045827d0eda1ff413581b7037e18b40a68c970952324a3e5cc3301de051c38a829918e607a401d827d00ee1c2438887590fae085c3e58c8f090a324c24984b9084a10bc413d2a319211f2e2d18c990cc6326c21d8eda8e2b051c01d82f10f9603cc03c87070e621c545e986a706a2209c18b8bc5108a05845e58835178d21164138bc513e22f6a413c6a706a20c5c0b3815917b62f1c4138bca8e2b03cc3e58714904f2ddc0dd81488fa713fc95347cb8d4e1aa42128cc70c52198c3738147040e0ab4178827d01e6111421787cb0fa61a9c35486291f8a209c2f08f7b194e324418b832d02ce304c5fb872f1871209e3538c6518d60d440b38161062e2fac604908d185d1f4e13e88268f9716fc5f08bd90bc22f3c1268fc51e82472239ecfd510511c5613e91668dd7014c09e43619a1618b43e987cb08dd051e17582f1028e03bc0738c2d1f222f2a0a3c14706c2109437582a1189e4a8c96646eb884a1bac217848b1d863142375c42525de123a1b0c14701621aac13e83610dd61c5461b8bd7108a064c0cd8ebd17e91c5613e848b0e2a459c5e547158d52017411181f303ca008c35582951f3e02c413e873d1d7a459c5e88bcf178a0aec01c80790e0e1c443b687d704d615ac25c87150c562f740608bc91d8214b4083473d8d521aac37386a705e209f40c981b1108a2f445e787150faa3de43af807f04aa2f7c5e986631f920d445f08bd9062e211a38ac56b09722f7424881d102991bae3558c2d189e2f34422819303362f9c21fc05b02790d860a382a1189e12140a382a1189e015c05886ab18aa0d8403c803917ce02ac09e436189263f2a0a3c2eb05e209f41e8803d028e3c8c150843b00f23de43ea83611a1631521b0c2a100f21c1c39e80b10d5615ac62c8cc1015204f46e48be7203630720bec5c71885051e01e8c2d1f2210ec5e5814720ed053635486e705e63fbc7f8808f22d5051e946871681631aa481c80b1029a059c0a392b318ad051e38a80f30d561aa41b0801b005e100405886a705e205342128351062e043438a8103028e05f21b0c71505e21a9c0a68351062e02c4087810d01e605f41b08c2518223d4c767870d088a422a1b0c2f10d4e05341a883170162043438a810302fa10fc0a3d08b0e0e1cc45bb81470ae630120bec2f10d4e05341a883170162059c087810d0e2a30a47898c151eae422a0a6c71501e602c408687150d5240e4624814d0042009c7f780710d4e1aac8ea8172829b037c058810d181a043c61186a92072312438a8071005a1a2c175814d03ae325c2a08c3301de05cc1b08c8f113e05f438381e70e6231947a983171f190d86077802f00361aa43558401089a4a64648417d8e2a02c408686a9207231240878c23186603bc606808900760184081802f113e1c1c38687310dd605f438d83b5032e32446498bd308463b7414c8dd082fb07047678737028a15540be414d981a1a1c3468341191a0904632824d03ce3e72058c6a701621aac0a6852a830346a47fe414d85d600b443b868d0d16053408f81cf0d0e0bc4353871500e205ac1a88347048607443738181084a187486d836090ef1aa481c8715016200840138fef01e6124495a8be7007221dc35386ab0a554ad638a80b10042009c7f780f30d4e1aac8eac52b0e2a00ec2488877884a05c67e58078816321dc38a80710d5240e408182f118ae) (ReplayFast.packedGroup 6 0x24223e5c001001641c23e4c08d09261c7a3c4c07f19791cce7f28d368d3b0dc40da42eb892a0bac15c84950c9a18ac34e83b11d8214f438ecd390dd706e469d45d1801a0ae407c849500ce3c6a173d15d1a810a8615c80f9092a019c21682a10ba244bc12982591a8a34fc69e87431a76351c0de82e7224e003478d42e78542174489782591a7a351469d82531a7e1d0c6a381bd01f20ae4173827d092a019c3e18f6f0fea1efc83e808b0c5636c46a045d18ba2094c12c8d451a7e34f43a18d3b0732351a2e8c5c3085a12542e8869d881a3dbc34e45d1885a12542e8869d8faa480a2e8c3b31a92004c00382b901f20a84172827d0b8610b424a8f790ebe204403d82350c2632f469f859b00a2402c69e827f1a8236c4315907d05d71f243e89202854310b424a87890fae480a135cd45046f05740b08cbd0866353a115cd3b0372448c69c422782ba35120d8c5d70ba106062278db2829b109c2178d24828f35746c140e986de2f92058cb1b12ee04ac548404b81e6401c6854041828e01045d380410d4e0bc402583511865012e025806900821a1c34680e902d205745f18c3b180a209c95384ff09fa0d1c61c8c3d03ae02c2074c041186502c6256814c813b315c6038c510fa62f9a025c04102c630ca020c14705e2010418b92f500960594058404b85e21a9c020831706a22fc413e804b17a6051c04e92f4816315cc5b6409d9fd61c743eb80e90d4e0d44355857316da14ac22a84252585012e17886a700820c5c1a88bf1028e4bd403482f305320a84434804b18e6312404581e913e201145b6815f08aa116c606826b1922323c03181bb020a323407b849507660af47a54041828e0bc413e8227045608dc97a8ba3008205ac5cf8327211a20d45da8b9d0e660a641508f6b175e20cc5d4404185e2051c11b822b17464bd40d8822700da02c4343868d0dce0bcc17581670682010404e92f304861a7401884910845027611e818080831a1c346822b05e2051c11b92f50362059c1a08ba3044e01b405886e705e62ee424a869d25e608f40208059210901060a382370dce2e7407b822b174609f45d482ad00820d7c04e8ba5032e3df234ec1bb01ee1aac04782990dd606a45d78ba50116042c37b82bf1786413c34e4237836205941138237036205a411586e70f963dec7c68c0d18922fc41568c7303ca018c0828835008a21a4045873308aa116c3778c910766323a3e5c227036205a4115806d0d0e1a34179834104d6012c1a2c051091d09ae0b4808508be1994135856b192d09ae82781d7254108de0278758845706c40a3815f068906c6115826b044e06c40ab8c95258a02043ac8ab2836308ac135822701621aac0b7804d027a02ac3ac86870d1a1b9c15681b11ef60d7c1a0422b828e08dc0b1822705e21a9c1a8832d04561f2c5fd422b82c61a9c178822706a20c9c196827d104e30541158c9d106a0a64150873318f6315c7b5883383d246c2413c16305e21a9c1a8832d0f971a9c3558b3101021d6497b87158e2a093e257824e8eb31aa4807424fa35217b40188422844f051c343868d0d4e0bc413e8227175a093c6358c6506a2058c0ae834717d63024953908d09fe13f45e78c6918da21a472d871588ae1992127c16918c9089e0a38227049e09ac1a2c161176509ae0a38236849f089c0ab815d17e2089c178815702be05740a382eb192a1b9c16d827d13e231247c88295036a2f4c63980e903363fac01f8f6911e61c5c3af8f3d1dd2180c81e8872844f09f4113824f04d60d140b48c0d211a05940b48bf0868b05a45e9426b849e089c178827d0ae61a1c3468b6d0456058c1a1424f844e051c343868d05e209f497a8ba3173a0d0c8468b9f02ce08de2b98bbc84572f6c60a908d17f5089e0a386870d1a0bc4113822b046e0d0c97a886908aa32ba11bc68d0d120a8414c82050d0e1a9c1788351068e19941798147054208dc0378299016212bc0a681cf04d62e8c5d78bc1174a093c1a2426b80de023c025886908a200cc1e38486846f01bc0478ba9180e21a422a816318ae2f9c33292a709fa413c62c422b844e331c346868905420a64102814701621a1c35382f10cca08ac1a88347046e09ac1278ba902d2396c8fa8c5684d709ac5d18baf177206ec15d80f7092a4582135c08f00d2012c434816900660f842304237978231fc60b8cad02c6022c15d81bb01ee12542d18c0084571a1c34485f70d1a0d0c8b78b591892093c4ea422785420a640a38663046e08ac38a8227175108ae33182a10532051c343868d05e20d0c97a88691066117c83d826b084a08aa38ac2370532198c3ac82a1028e1c54113d07b04d6089a38acba3175e1c5404580f70932059c7b08b77177909ae02592ae844f1d6435486890d0e1a9c2fd862904d61c5422f92f7044d1c565d18baf173e06ec04580f70932168e08286f6844f019463d8ca7182a022c423849501ee06ec113426b82c6059c23142378cc60a8414c81471786012c4348833255e117c83d8425197208ac0b192f6828f02c435382f1028e1c5414c87cb06a20c5c13583270652209c07782370cc6168c66a875985760b0c64045a381de018462f8c0910ee31bc04581bb1d9e243a11bc82701de1f2c17886a706a209ac1948327062e1c5414c8147007602c413e8cc721161c1c38487311ea2)) (q (ReplayFast.packedGroup 6 0x170c25184350de6310412d81f31a79076609f817703b2022405980df0c9232f45e28cad006207fc0f981fb1a7a108c12d85ef109e3ca424f8c371a9932b60598cbd093231060858089036e037439140b381ba32f405982bf058a0ae46a08d471a8607ec0e981cf1a6e34e45eb8d3d0076096c7b18bdd862e09025ebc3931e65214e42987fd000a35da422c06f1fe6038c1658f831a85164e16184910ca10aa60eb8d3b25e23542011c1fb03e60b542c980310052007404280231a9617845eb841708a2354c83385b925ce05bc154906517b9008e00e8085084a07ec6a08d55057e022c11e81f305aa00b42df84a30046104462088451a6d310669d81bb01ee21f2011c02d108a34dc011850303ae35420a0c1fb1a82022c0f98d3d1a6e310416a85031aa2075c0f285bf004632b40a08d4c995b08f40fd81fd05aa075c76a853d1be930de31e83cc804734f469b84ff1a9e140c6a881e50052008c07184a91a9a05045e8c909197905061dd806700763f6437d87bd02821bba309c1fb1a8207cc69e8029004630dc2f6861317a2352a61bc1fb1a8207cc69e80310052008c4fd8d4b0a0635448278c37020131060fd8d4103e634f4018802900460afc6aa8bc9209e35442818d4b17ff17b44fd4bc9857e35541598d430c2630da422c1d302a916465e48d4082e30c5c0388067092a03cc42287071ef23d347a8817117fe34dc6208d3f064e45746a385911a81310621a82550b8e3fa25ffc071108a1c1c7a68171086a17f4201832d02c234fc233825524ad211621780f3213e01fc8458d4304aa34f469f81f31e660cb44228d3682e3125465e80f30b7e10bc414800702e12ace7bd8d40908b03cc164842d1fe601b424a8317064e0cbc19182431a8e16fc0e390811a92211469e908b0e0e3d3439888290022050a422c1c7178a301402e821d02060a544228d408b23071c19240819a6e34ec62080ff05923fcc18b806d048616fc35f8081010a1094559816f241211546a48d4b0766125420687c11d9e3d4c0a481431a72140c0818d51006607442c88bff181d02066a28d5300a235240b48d4f087a013c7db92e701022d0a64fc2c922ae091c6048d3c992701b4199869b078a046475084d6991b0ad4640c6631a8531fe2128441083a0efc6a44c199832350a63dc5bf059e35041648d4305ae355403182b11fc2454a63ac2cf1a82022c1648d4305ae355403182b101f212643934c73838e018c18e8c730f7e3ddc3af800f047531ce004800b23bd31be16a8c5596da34fa4dac257136931060dd81bd17ef34dc19a8d468c27022c2f68d4b00ce176c6a980e5019e032c06680c70c2632f46078d3b1a861254159827f04b22fdc79d46138bda352c2ed8d5301ca00ec21a825b00f6184c3834813856609fc17246138c26125424c8d4b0bda3552309cd3b01ca033c065803b0b7e022c5e286131a96424440982bd057e351c6aa85e50bd6310462a8d3698830cd40aa81172251204e030884f0ffa34dc0dc81bd1a72351c19a91228c2734ec067803b0bc2354c223807d0b7e081c383870f1ea2204c61e8d3f0bc2354c12d84470c2615cc97390991a9d30f60f482bb049a08d261bcc3d01ca03fc65e8d3b186e34fc0668c6f1a9631041214c6f9a7603fc65e80e5019e032c4188c558a06158c6a84c418062033c2114c3d8926125461ccd4d1e4e352a61bc08b03760aec1268cd5109e217418b8497093235146a38d511aaa30d61d28fc6985f140c5ef4c29837e34ea612c1d7184718e460fc5450ac9307607f84570cd9306e22b85e1224a107260cc6631aa5303e03480ff01c5302e0de82b70ff90c9604582bd0f7d05d61928175066305846a2432582ba01ac24a84930932352c6a68d55012a0f1c7938ec318161afc2f6808121a505d62488bc5197a05d41968331064a34fc60782551aa6125424c8d4b1aaa17648684c0f997a0c5c05a84911a9e2f140ba8331064a0ca46a38495088a352c03f90d10e0e16fc7a89192981b08cc7a0807e9817124404a8495092e12646a58d511aaa0f1c20d8083209d30261268d45065a34fa602c3c52261300e6a2832d1a6d2fe63318d5497ef06ec1138d3697eb15cc6a74bf3a0e638125f8c4b117db35442b58d3a921f10ac4874be5881a171c6a94be39a86095c07c82b922ba0b9413f8d4097c30e946a24bdf82aa34da5ecc36f05590aa60fd81f305523f345ef471583e6007469e8bd90e2a02125efc24f0cc92f766a08d3d1a860aa413f8bdc97b307fc0fd8d41040e033c07f8d43055209fc5ec845708a2354c2dc92e717bb09644db4bd98062106a5ebc45517a7106c067808497a3413c6c94bcf84fe4052410cb6d1a7e07cc07c88211ede1fd4251806705d616fc8ae91511a820b548a98d47038e34dc12285d1865a3512175c42f094620a47ec84110ba235342ac82eb1aa12f0e212842d17851dde15f8776979712a41e64bc99ef62f1e1938d4497873b0c6a54bb59ea634e25d2c451250d2e8e032872910a61f3c0098472973b022c6af4b6d91e62d6665e8b1b9a8a2ace0b48a919a9e25de2b98d3a921f353c484c1691a8923ce07c82c304a221de2178d8e908f14f476e48338b8a094c1ae8827811602246a0881186be34e23e9c62b0c990d7615a806510a63e0479d81e503d61fd413e8d410c9a0d4c1af862b06ba) (q (ReplayFast.packedGroup 6 0x74469b8d471aa231cc27e841b08aa353a0ffc0d1001a34fc0ff80890002002469c81cd039e34dc6a38f7320f107fe69d80d1001a34fc0ff8d5304aa054c20741ff801a34fc0ff8d55191a07fc6aa80d10046003469f81b70e3e094464041ff81a20b8c6a5800d1a7e01940db80df05861efc7bc889f1a92074e1df903481af350c5fc8d5281a303dc69d40238b7e0b8c6a58023197a34ec068845517e903461718d4b01be1082011c5bf05c6352c0068d3f00ca06dc01180d1221635340468f1a8047003469f82c1046208b46a381ff004503462df82e31a96003469f80df01a2353c38a8d4920d6354c12a81d30002035a38ac00d1a7e01940db803d113e035c383822f0e621ff404480091a72050c0e68d3681a30b8c6a5800d1a7e06dc229844d1aa6352412a803d11aa0234068461380f2001c2064591884e412a171c2e31a6e34ec209c1d5081f15ac6a842e3892a003469f81b71a7603dc20785031aa2075c0e88d471a7244e4160831d05c5103e69d849501ee20c45ac43cd844e32f20ffcf4300fd076684c8d4883a7003469f825502a63544224807f0e0e3de43988e8b1a8e074c0e78d371a7213f489c885881af003469f8065036e3d540448d39039a073c06b4153801a34fc0db81d503ae34dc42e8d4681af1ccc6a340d19e4e3532059c0f51a75008e0e981cf176a34da006c023001a32f42e883cc801b02cc0118d3b01de01840ea8d5103a6351c00681b700ee3de40688f7b1a82125c19240d18ba2008a059c02301ba035c0688bc5007600f469e8d4903e6090c12086bf0666054c60240238166008a0a4cbc71a8d05162f08242804734dc0118d3a816724240a44023997a003407780231aaa103c0f981fb1a7a350401d80770e0e1c3c3988787028a351c0598f47183105160db81cf0c2644e40a24023997a03bc00681b70932008c0ff8001000600ec37b8d3d057207645eb8d4283ff003401180ef036e07fc03b800922b107fe030800d036e03bc0118f631eaa34e416281cf1a8d05261e6800d178a05bc191832f02921c541e5840f18360204335414982de353c69b8d3b03fe352c1e6832f06460c9c00680dd03a2104c0fd915d239a103c2df858f1aaa05242f843cd81ba09047bd81fd079a075c209c1d106d50f366a281691a9e34ec0ffc5691aa1003658d800c8293032c2af8d49062e34ec25183b301ee109c0ff840d1a8e1f040e781d71d9e44e442b8d50801b037465e800d22a2091c69e8c091a6e35141938148801b1db46a98cbd00c206dc2df85db0bc235546a584a3001a34dc0e981cd1a8e34e469d82c5011203bc393400d8eda354c2ed8d550bc2352c2518cbd079a00346a881d702910f363b68d5301ba09040f98d3d1a8a0f3430d8350879b32f46a282571a860e940a4c3cd1a7500366a585031aaa16fc0db831702921cec3e282a9082601d400680110dee0b1415f85911a8d1db665e80dd04b634f46a2881d065a0c9c427440f81ba090c2ed91a91a96103c3b6484f9a6e02cc69d440f9aa6037412081511a6e103c2818d5103ae34ec48480b2881f037412081511a6e354c18b82430b7e06dc0a4873b1d9e1f143868909197a10d403e8007081d1db606e82430bb6354c8d48d4b04820c5c2df81b71a9e10c40a88d3709fe052439d87c5092a1042154c5030821008e3248317019603741208f7b048e07cc6a08d3d01160afc3b682a9004632f23b6c3171ef6350415f808b01ba09040f98d3d003a091c0db80cb1a8a1db4042871502d210946a58d4f094613fc07b8e268edb32f4059884f1aa6128c2f08d4a879b02cc6a98cbd01de351c0db80dd00c20f3418b881d1ef6091c69e8d410bc2176c6a58d5509460c947bc842f21150f360598d53197a03bc6a380df178a076469e82571a8635143318d5503fe352c2f0888e83ff06dc16284a303fe140c6a881d11a7244e4171c0890ded07fe43e8f61011600346a084130b7e45720ecc0b31aa632f407780dd03e637f48a88d4b0b7e176c6aa84a3210244cc6a440b3997a03bc06e80b31aaa0764171825b1a7a20748ab8c37062e16fc6a5843503fe35440e88d391ea61cec76787c50e1a1cf2171c1d90166355465e80ef1a8e06dc06f80dd00c22f1417183171e6634f401d859904823dec03b85bf0bd617b40f28d410e0e3de47948d4b057a0c943b69095094235346a883cd070718ac13642e3997a03bc0db80df05c634f401d8f6300ee34e4383870903a21cc43db8d510292050c28184fd0022352c6a790991ad23522171c0b31aaa32f40778c371a9610d40ff807f1aa21c1c0e88731176907660598d55197a03bc6a381b701ba350c15b839904ba076418b901f1ec9076665e825d1a8e0e6415b80ef103a34f401d82e304fa09fc6a081fb1d523a6c13d8d4b0b7e18e484a8d4c816732f40778d47036e037405981d91a8609741c1884d062e1e1440e8f791fae34f20ecccbd01de076469c81d11aa2129405981b701ba035c0688061178a215412d8d3d1a8a07cc40e81ff22ae0c5c19783231a96179c34d811d180a35247de915b24161c1a42acd51094a215418b8f331a7a32b64278c419ef6022c6a048559a8e354425280ef036e3d943fa88550b7e455c44b884f1a790e0e077839904ba3ec41c14c3781ba17b48a841ff81de4a620ecc0b3036e32f404481d91a96) (ReplayFast.packedGroup 6 0xca4115433b89220cd469f8065022a34e404480b9018a3e0439b87f50676355424e84a70952352c2e487d30251127608a8d39011202e424883351a7e01940628737067635543df8f6f020635348dd8d51095a352c2e483bb04d6103219dc103067511ce08a8d39020617442f7873708e60cee25884ab06763542239c5ef0e6e174406881151a72070c1bc83351a7e022408c81170172009c016800d178a11cc2df85e30362352c6a9876f0706350424e86130c5618e46a88d4d094214c45d14383838602e4081802f03d62e7469a817f09361d742968d4d1ed60e0c241476f801a094c12a8d43181e32f2309cc23093911ce2f787370ba2034408a8d3903860cd469f8103005e184c3de84731a9a1dbc760852d02fd11ce01785d10f7a27ec6a580d1022a34e404480b903860cd469f80650c261ca43e783bb0cc20034315907308e51ef62e880d1022a34e419a8d3f005e046430985ef0e6e040c6a8833b1a721dbc3b9c54109051dbe032862b0c721dbc6a0465393f6352a309c9fb092a352a2f7c5d101a2045469c81c3066a34fc03280890232045c05c8bc5018a12542498d4b1a9a178c79345d181a235542f781151a72022405c81c3066a34fc03287150e521f3c7c087f5005e184c6a885d10b9217146a58d531e4e107c6a6844f0a6238146a445d18172194c31585d08c271c5401790431a96351419a8d3f0b92019408a8d39011202e40e187bf1ef23dbc0ae82370c2632f238ac4a3093e30e22f7cd55066a34fc03281150b7e174424c862b0b7e355469c81c3011202e48c245d1822a34e40e18379066a34fc0328117017200b424e8d4103d617448d88d4504fa057465e8499173a093484d8d3c8ba3022405c81030ee63dac39b872102fe128c24f852d1a963b746a6449da39609ea19ac5d1093905262f385ef0d3502e6158802d0172090438a8d550292352c19a80b90186040c0068bc5062e0c243de85bf0bb6197c4278d530232135469b85651aa2215c39d87c5085a0aa23dec0b9056200b4121471581720ac40168241058a1ef46a3414981721c540a480b9005e0b145ff8d548f7b2f1c05c471581720ac424ec02d04810cd605c82b1005a0cd4120433ba376353219ac0b9066a3554162814882970cec0a5433581720ac4081802d093a12bc25884ab1a9635446a687bd04920c5c42c83351a6e140c42b833b9da2220a19ac02d01720ac43de8249178a045408c833b066a351c8df871490b310bc4878cbc8f7b12742578d4b095635341dd84b11aa202e40618103005e006c0108027178a16fc2ed8d53085a10343de873f1ac246ec427811d1a7121568478d36893b009c1588021017200bc00d802d178a358424e8243109f179492e449d805e02e41588103001a046426a811d1a6e120c69c8d4d0cc216fc2f68d4b093a1d1e2b28d50817b472c6d8836a81730ac40108027005a003469f82b50576350c6a080b9017a3fbc13d40bd9a7e0aec6a082c11a8e0d7c05c82c31aaa003405e84719aa2309426a8564817b34fc15d8d410586355431c8d4d0c560b046a3835f1a72030c081853123761d1c3e78470817334fc1618d55095635342578d4b077612c46a880210576350415a8d430582351c06180bd0172040c017801b004e35841af83531a7214c48dd87410e8e3dbc3e784731c0a18ac6a48e951a7a079c378803b197a41ec4878be48fa3072c11583291a8d1f06018876508451e9622985671a9d1d962568bec8b2717141618255046a1d943d285928edb3b0c245473d805a00345ef849901a216fc03187270e7a34fc0fd85e11a82354c04582bf1f021ff43fa87d10c9a18b46a68bc309711cf639380d103ca00a400682c30e7a022c0468d411a9a0b1c0fa84a71a7a303c65e824d046a3d443838fc48e7b0b0c031849901a2079400687bf0ebe08ec18e8d451a8e0b2c4444727837634ea38ac2bd1a81104e0e38f7900c603441928d410e0e3d3409f800900221ff416082b71a7e350c2098cbd22ba16fc2f688291a95104e0fd915d1ef6176c04042e7838e018c068840f078a1c1c7bc8f4d0e62050c004801105c635541278d4b092a20a419285bf05cd0f160688bc5113e35241e28079084a10bc2238d4b1aa6178420f440f838e018c0688001000e000c01d81431a7a1cec7af91570f8a16fc4148d4b0bda3554171c499058a1efa118cd47037a34ea039c25100e507fe184811924a907663b28f510f8a1c1c206800700f906de614842f01a2128c03382bf011603143fe87291d9e1c1c3e281b703b2172469f915720de34f418b803b00f6327c69b85031a36215a0ecc08b057e128c03380d10e521f143fe8707085e1cf20dbc06701a21ca43e287fd0e0e10bc2df873c82a7022c13f8f3a804740ec1e383bf091100360118cbd001a10940658d4502d2353c94384371a91008e00682e31a96037c222843b03b2353a006c0d105c6352c0068d3f0046126424b84931aaa35446a681d503ae07441e38d371a8e34e418e81b7197a054c7a982551d9e354c3868181039b227c6a441b78046124c6a682e31a9625dc6a784551d85008e69d80231a8e075c207402381a2008c0ff8cbd1a7606dc2098d36836f003469f806501a207340db82c10f7e1d7c18e823b001e1bda0e6c0d105c6352c0068d3f01be023404480b91a9a34e41e381cd039e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38c06882d905960b546aa8d43106634fa08bc02f00362f4a011c1170046351a08bc0c1039a16fc039831700ca34dc01680b5863a34fc63a8240804702d465e84910042009c006802301c60b6408b4023983a008c24b8d50816b02d424881cd00e60c5c013802d001a089c06681191aa6097412a8d431fce34fa113c2411a7e09546a981198bb2045a05ac119016a1244017842c823301c424881cd00e60c5c0328d370e0e3d4424c84971aaa354408c85d91a7e354c18e8255044e351c6a28c350201089e0e685bf00e6019469b8021001a0c7469a8d47227a35020e6c02f0846019469b80b90206124425684a71aa235340e4808d01a23d7406880651a6e018c24884ad1aa2072405c84a71a9a02343fe8707005e13f420f8d4f089a11546a4889f197901ce03984ad1aa2019469b84910392034408180b9094e353404686f680e700bc20d842507063b3c38683cd197a01cc69f81cd1a8602cc44f909f1a9223246a941cd805a089c164833a80e70f3465e83831d9e1c3439c8f3f084a02e403981cd1a8602d411343cd88aa2a420e6c42501720f3412a8d53089e07321e6c3cd00f501ce1288073079b0014119438380ca34dc39380651a6e040c0a142378bda19aa113c0651a6e018c05c802f044e0b2416582c71a7e351c6a081c7011608dc06887be844f019469b80b9020600bc0108027001a2f140718c0f01ca32f469d81bb02861bdc767808900021c3469c807902360474212844710a2354a0a4c08b00ca34dc05c8103005a071c0a48d43044e34fc16483350dee0cee24c8d550bda090a19ac2c904a700b45ee422780ca34dc0e3808b00c602e418e8253092212b425780c51aa235543cf91bc8293019469b81c70116018c05c802f066a35340a48d3f063a089c11b84930f7d089e24884ad095e454c6a883831aa905261138d39023a046c0328d37038e018c0168bc502920cec0708491095a12bc12491531aa2355418b83838f4246f219dcbc5044e34e408d811d0292174219ac2271a72047408d802f178a129c19a84731a7d0cd6253825380ca34dc0e380b9005e0c7411b879d070908de3af90131dd1089e08180651a6e071c113817f0a5a094c11b8d3f063a00bc21185bf1dd21d843cf90871a75094e25684a71aa214c46a642378172019469b81c700c6099411b91530fea00bc1298d550ba216fc2f3913b1a9a18b4326426b862e091211bc02f092208dc129c5ed084508de2488d55093e22346a6422780ca34dc0e3808b00c602e439b80c5022a34fc08cc491005e108c2f681178932355208ac7450f421dd43a0875f03d60c748d8823305be4072032c02f00ca355408a865304d601946aa82cd1a860b5c69f811705b2351c05980b91a8a057465e823700fe1c2c69d411784a20f3208ac26b00ca355416b8d3f05a635040f582cd1a8602cc16c8d4701c2045469c8119022e02e45e285bf0bc606c46a58d5304a60e0c3b1823480cb0cec13581151a72022408c811701722f1419a8d43058e0b246a08d3f08e21d742f785bf1a6a089c65e82551aa601947658d4a80cb34fc03284a301a21c822f7c47104d60cd46a182c91a7e019408a8d390676022405c87150e42089c65e80ef1a751746017842288e3045469c826b066a350c1638d41059234fc0f5833b01c202e4081802f1ed61cfc136817f0c5618b429684831a990cd613580e10232045c0178bc5066a34fc2388d4b08e705242114471866a34fc0598227197a128c0168117023211c46a281151a720cec04480b9005a0cb412285bf046e1bca238cbc504ba354c6a2832d048a177c80b433584d6033400d833504a22db41298cbd1a961d6c6a9442d80fe109420d433589320194059833b04d6045469c80890232045c05c802f1f021e1c79f83351a8e213469d433581c203341688d4103d60dfc19a8d4a8677045438e4335801a2f144228d531d96108a135cd3b085a355424c826a86530cd46a6426b822a34e40dc826b1a9611c46a68329066b16fc7934329866a34fc03281151a72022405c80270042003419d80e301ca3e043fa80c50e6e11c46a6842d1aaa040c017817f0a5a1f4c241426b885a355419480270042003419d80e301ca0cd469f81151a7202e42e484a304d511c62168d55093e11ac0138021001a0cec07180e5066a34fc08a8d39023202e408185ef183e3542216c329001a11cc6a383351a7e045408c811701722f14216862b08e21a6c31b926d1a820c5c0f58f3d0eba3dac136447186762f140068115022e04642398d47085a184c6a68329004e008407180e51a7202e408183390ba20e541cb8ef11a860ba43c1873f237611c2309c6350c72174434d442d8652009c010800d0676038c07284731a8e0cd469f8119022e045405c802f178a47b42df85e30362352c6a986131a9a1dcc9448317092a10b425c8fcf0471184e19480270042003419d80e301ca0cd469f81151a7202e424d826b8dd609ac73945ef80ca02240e280c50e6e46ea194c0270042003419d80e308e6351c19a8d3f0232045c0178bc50ede354c2f78d4b10a2115c65e8251065117be0138021001a0cec07184731a8e0cd469f85ef1aaa2db4194cd431a8a0ca41d28a5e8bdf009c19a8d3f06761dbc6a986631a8609445ac45d1867237d219dc0d1067512762548d4c867711cc6a3833b1a8a) (ReplayFast.packedGroup 6 0xec2488021001a425403d8d4d0e0e12a47a68d5108220aa46018c2e838b06046aa8b1b197a003416181491fe235040688d351ea21c1c0e28d4b0946089a0e2cb1b197a31fc58d878882930b0c58d8cbd092203441138d4b095a129c6a88d4d088e1f242c981c5039607ac69c81491a8d089e21a86ec83033fcc58d8cbd001a0b3407180d1088e12bc2558d4b1a9a3f643e28711044e094c84a803b1a7a455c0c08d3e84a72c6c65e825504b634fc8ab8d3c844f3fcc58d8cbd095635342578d4b1fb21f1438884b11aa2111c06881811a7e17ac03c8b1b197a00845e28003007a00ec6a48d3d1e6607cc6028317066621520c0cb1b197a095403f417f85721efa0a9c4570bc244942104145892a109c7ed40739a9634fc5f88072823f35542588d5100ce034424881f303f634f46a082b31852054a08dcd43016612bc2538d551a9a090c0f981fb1a7a350412c8ecc823307240e58bf6822f1f040a24115895a108c08a8d4f088a034401883b1078e3534249915d1cbe35041b08d54822b435c08a90411a923c9c229803d1a9a354c05c8d4304ba012a08ac425088e354c2f09040817341bc05acd45062e0cb4193832f064634dc1738d46815f09440598f7900fd020669b81c70e6501962c485ba804f0efc0c04023859202d2010c0231a96125469d80271aaa0464068802100ca34dc05c810303763d72013c0af1aa2045406880210046352c0328d370172040c013800d0102350c69d81bb106232f460784a91a9a02347ae40818046352c0408c54822b00840408d3f0046352c0328d370172034408a8d550b9231cc6a382cb18de350a08ac021010234fc0328d370172040c16c82d31a8e35040e3831d1ffd008606880651a6e1c9c0408d3f0046352c08b8d4700420b2c16c8d4300e72db46aa40218042019469b80811a7e04546a28317022e351c0118d4b09fe353c03180b9001a1efc7bc811b00e6089c128811e80e7020469f80731a7202e45ce814986be350208dc22f080e01fc5e8411780ca34dc0408d3f063a045608a80651a6e02e408186f7004302bc6a880731a720084013800d011a3534254853d1daa038a08ac0af1aa201cc69c800d01c204540468cf11a99045603281171a6d02060578d5101020b3c6a082d71aaa022c05c82c91a8602cc0328d3700c60b546a381c70e521f3c08a80e1001a157208ac0731a72008c6a5852d0a7a212c6a6408181a201cc69c811d0236019469b80b9020600b45e28115197a34ec0dd80811aaa213c08c8249062e1bda040c0731a7204740118d4b00ca00bc00d8021004e00b45e282410486471c2ea8d5301020a846a1411580ca34dc06880b9020600b408a8723038e351c01680b4822b02bc6a880731a7200340468cf51a9902be06880231a96040c0328d37015e072428180b911f23dda057c0af1a7e0cd46a180b3062e019469b81c9005a091463d8240815f008c6a581491aaa17240328d370a0601cc69c80b9022a022c0578d4118e60d7c6a3411581a204520a4c0651a6e07240118d4b0a0602e408180d11eba04660398d39005e022c0468d411a9a12ac31c818f090504560328d37017207240118d4b0a06040c7ae40738046352c0328d37017202240398d43016604546a884a1197d04560118d4b092a009c0398d43022a008400680b30232038c0328d370382022403180b902061c8439f817f0a5a3b5208fc169197901ce08f8d5500e634fc0328d37038202240118d4b0172040c06884951a8a32fc37b8d51062e0c7461a8d468233047c6aa80651a6e070404480231a96018c05c8491095612c43948d4d1aa21f141dd850310b2102a08ac0b3023e35540398d3f00ca34dc0e080231a9602e4081800d01c20b641698d471a820c7408a811902fe12842968746823f01cc69f80231a96094c08f80731a7e019469b82cb1a8e0c740688148823f03440118d4b00e634fc08f825396da350a08fc0651a6e01cc69f81491a8a0c746a3811f039b00344444149804605246a5411f8046352c25180651a6e070404480b902060c5c06886f680e700b4039811f0166335c6a1411f82ee01cc08f802d04d6046208fc0231a9601940108027005a003424884a3094235546a882d70492038c184811f09aa3b5205acbc7048101ce06880731aa617542ed80b50046352c6aa8149894604660328d370112070408bc10301721bda05ac0231a96355425180651a6e070404480630172040c017802d001a0c5c19a8d43016609047bd872101c21cfc0bf852d0c7a120c6a691bb0e8d01ce0118d4b092a019401181770bfa01cc16b80d10bca34dc0e080891a96018c05c8103005e006c0108027005a00345e280c51d9e094c42b8d510962159426a91c7048101ce9338d7f0be21a5408f402380ca34dc39380651a6e01cc08b8d3f1a8a0c746a380b5197a008c0e685bf062e02e400681190292089e4448d42829302d465e8023039a16fc05c802f016609440a484af083610943e5871e829302e40598023039a16fc05a8cbd04a22e746a080651a6e01cc18e8d471aaa0d74044881082330b2c1688d431a8202cc1288b9c822f01cc18b802d1f1a3dec1208d431a820b5405981491a8d02d60e685bf00e60c5c0328d37005a34ec0dd8117016a351a08bc11700ca34dc69d81bb004607340108027001a105c22b8c1d1aa6)) (q (ReplayFast.packedGroup 6 0x9541288d3d1aa6350c004c0090ffa1efc37b87070ebe000c007889f00f208ec6a4842f0b7e41ac6a54009804201ac69b80e5163632f404580091a82050c72a8ecf1a921c3444f406b86622a42025c5170a3a2c4a015cd431636008416d8100804301ac6a58073004212b46148d50804301ac6a58b1b197a00ac0688d3f04a201cc0108d37038e351c006806f227a350415a80b300fa1c1c3878f510f0e34d41728bcf0b7e09f469e8f2d084500860358d4b0056034469f82b5163632f41288021001a055418b807d0e0e3d441198239000a16fc79390211a9a012c6a4407d80d6352c58d8cbd0056034469f8251016601f403f8d49084a40b2039c07300d6352c01580d11a7e0ad458d8cbd04a202cc0408d49007a10ec46a87cb011a0ca2040c0d91a82024c039806b1a9601bc01580d11a7e0ad458d8cbd04a202cc030800d077e02043df808d1a9a129c07182d31aaa02bc2df87cb022f109476140af80d6352c0468d4d094e034469f906b121a17146a9408180d6352c057841b015e01ac6a584a71a9a023420f85bf01010366039806b1a9600ac0688d3f056a2c6c65e8251016601840458b9d22a61efc2df87f51ef201f46a483bf015e442c8e28d4d227e3552057cb1b197a00ac0688d3f084a02ba03ec03d087601f2040c0730056034469f82b5163632f412880b300c2214a039c4971aa200ac0688d3f056a02cc58d8cbd04a201cc0408d4700d6352c0378499092635546a68095209d01ce010800d02ea0552035c4030056034469f82b5163632f412880b3001a23cc039842f092a355406c8d4101260b4c071806b1a6e1c9c42d811681b3034469f8b1b197a00ac12882b5092a02cc21786ed0b7e23cc6aa840300e607ac06c8d4723da02bc315877104d9045e0308f3881b3034469f81eb0116125458d8cbd085e00ac15a82510166018479c8b1b197a10bc01580d11a7e0ad412880b3181a071c0e240d18056034416b8f7e81a301b401582db163632f400680d11aa63fcc12e844701c6036408d8d4b0542355408f84b1095609246a88d4d062e046460185030296220c00187c50e22052206ccd5300560b6c06c82371a9503662df8b1b197a111c01580b3054235542558d4d1fb21f14388909e81a300ac58d8cbd01a2352c24a80d90b7e176c6aa82b9022e05c412b8d3d104219420b8c0b3163632f40a48035000e00f401d88291a9234f43e185b303e61e1c8018220822f2c6c65e87071e9a0baa06cc0d11a9600ac16d8b1b197a00348a88d3d0076095c0a4870f0f0e2f8c121811f236503462f0811680572c6c65e8d4301b2354c0b8802b1a7e178405c402b9a8605c4037800d03d200ac24c84931aaa3534166809501c500ae6a180d91aa62fe46a1802b036e350415d80d1163632f4030822701161efc3af8ee9062e07a40b8806f004200340e68d4d012a038c16581811a8d07366a1802b036e350415d80d1163632f403081cd044f07a40db8d4103d635146a1817100de00ac06c8d53001a030411882cb074a038c33182f7012a355413e8d4d0c5a1dda0f4c1b71a820aec58d8cbd1a8a03446a181710056018424884ad094e12bc6a88d4d1aaa07343e881c91a6d0736316808b230906de6a1817100de00343b28ff082e3352c0158b1b197a0344217849502e206dc6a641c5862e08ac69b4181863a2f7a0b8c171001a02547f38d3f1a962c6c65e80d91aa6198c6aa82c30302093469e8bc50dd20a7c10f85b3091d06de3dd8fd883032c6c65e80d110ed05c66a58bc5030205c48db418184fa036401584911aa62c6c65e8bc50cc635543748297053e350469e81e9036e1ddc6a8862d093905c61d38d44829310bc03e404b8876012a015c0d91aa600ac3318d55029234fc2e48d4b0b7e05c48858d4d093e023403782c3163632f4030800d01a206041638ff105ee12b414a8d511a7a093401d8c291ea9060606880d91aa6198c6aa81491a7e17246a585bf02e2442c6a68b1b197a35040c08f2f1a91060624f818082e303646a986631aaa113c6a48171001a01bc7f88d410b7e3c9c24c80d1163632f46a68181876a18b423787cd1ef2227a015c1491a7e16fc06c8d530cc60bb46aa82c30b92352c0158453152105c625687a51aa100ae068800d09320e5c58d8cbd00c200ac88584ad1a9a35440468be11a8e072c062879f070100ae03780e3005610720a4c5bf02e1036658d8cbd01b216fc0a4825882e32c6c05c8cbc829303647f9800d0b8a171c6aa8d4b059a3f4a06ccb1b197a05240368d3f04aa224c0a480d90d7e01bc03685fd1f7601ac1a18d4b163605c465e40d99a8a05240c080d90399060658d8cbd00da34fc12a806b01a2351c160808082933fcc58d8cbd004200345e2814904aa096c69f8d3d1a8a3f9c79981f3065e124419180d1180a35240c090811a9506062538488829306046aa8ff30bfa2c6c65e800d038a089c69f85f502923fc40718d4101a20b2c0458d351a8e1d7c7a8870700fe2c6c65e8441089235246a790d709323a2c6a84227838a06046aa8ff30bfa00347f3826b1a9635fc58d8cbd086a3fcc0108bc501a2089c69e8f3303e61afc6028d49028a00f44d2426b8922008420c826b006a3b2411e873c84d72c6c65e844701a23f2c03e41c5963632f40e28259817234fa129cf290485089e58d8cbd086a) (ReplayFast.packedGroup 6 0x155459d45df82524322005c00b01091756034804d24bd17468d585cd939e16a6106820f1451169e55c85131559166625886688b2f358485e4593860e49ca2c8c3e115c915c604582b30f7d15964ec851d13a1108e336848b01fa15721f2c623084649641f2455d8916333c243453394e229ac3228b908a47308430a829f0cd913f623f908289eb180c2d544a1a4561a54874449d86124032248c525222911ce8bb8ca881771a8405d44718d663652237c69f11a5112628e8ca8885b10b454e8611139511067128e5d049639221eac3d5134d10d64bf8607123d10b630389c28847108c2da413d805e007c09e4423a19e086c2de441983be3312209c54d25b910462058ac8881f253c0ef8a8c857b0b0415e8e38862745dc189440b96be40bc4d340d582ee4392037c30b0a4a01bc20d80d507ea106c06a869900de03046b043f5826204e40194367856a44d2083c1b9020d02ce16080b283870dbc1b34099838602621e6c49b11950a56292829485cf1a2417340d9869a03621e5c4950b2100de0738036878b03d478f43b18d461e2a0c3c371030d0e9e3528f8e87071a8c33d438183761c4a1b0c64521f50d763219100804b18ac012433b8c164a0a19ac09f24310cc61b68df0865f01647884329838240c2191c063038e3e02175c53d1d810536175842b02990bae46b8437088a348a173c68f0d2e052a16ac2d5048d0b9629290ee84bb097429942d989761a5485384e085a3148c34890b2859f183c35c84070af208bc2e742c78c4236da156cf851b350aa635d921d23ae219c16b881c8543153c3d942978a4a44420a2c7c502890a5609c83f509e90a3684987a91f3109b68dc904709e509ae2bc85cc84bb11ac243425b8c1208bc72b40eb849603aa12ccb1d025625e2124c3ef21e9090602d8ff4847735ac88d42398a9e24d211bc6b304671a7c7c54231841e089a021c04307ba3ee404d42278d4a1f6437288050f2e089a115c647042220043c78227a57216a2110c0230d2a37820fec5171b3507ee778800883d7406432041e9892a20c20e9c5790d6a1a12010c589004601948d381f500aa0a6c01041cd8bb616620e2c3ef0b7906de01680311f5610020c0c551240d05fe02b904482eb1ecc33c85a682e340248f68362821f043c0c8414b8796107a0a4c9eb0c1a2d0a0a1c647051905063208485055904be10780b50629047e28e87f28237165c011411984ea2f6208ac6212206017483040d98a521af436b40d78caa15c2068c659209103061fd84f6817f19e475740b98caa48ea05ad18b0b5502be1078a00810336b41b1407d86da0ea203bce5f0c7901b6036807c80e71cb4097406b83ae158a01ac2750c8100ae019859704f2008e23f8640804302b40668ee504f5003e7b88eb31f21003607a817e80130dd41d5400381ee41a2000c003062e002469f806b1a6e0004010802b1e6634f45e48ab280072c6c0108101001234fc000806b1a6e00840068d47000635045e48d3d03e6008a001c00d1a8e002469f800300d634dc58d8cbd004203940fd835f1a723d8c01a803b1a7a0a5410e400d8042002469f800300d634dc58d8cbd0002030c05f80e5058a103c6aa80770e0e104c44c40099a8a00041608d47056a350c1d282bb1a820b0c6aa8021000601ac69b8b1b197a0394066800d06be34e43318d53072a111c18b8f5700fd000e0008021019e033406380031a7e0ad4161876f01ad000e00080c3163632f40018d47056e350c05a807280070004061800e80032c6c0008101004100060408001092a352c060806b1a6e008407280cf019a031c58d8cbd0932355424b8493000635446a68d3f078e351461a8d4700122172040c001092a352c060806b1a6e008407280cf019a031c58d8cbd062e000c69f8499092635546a683c71e8a00263b790331aa5000e24a8d4b163632f424b84991aa235542f68114800300040018d3f0012003e5e3806b1a6e008407280cd163632f412082471e6a34f412d8d530bc234ec6a581411061000e00180098002209c0358d37004234ec0dd80e5019e2c6c65e80610ffa3d54383803d00fe40ac0048d48800700040358d370042039406780cd018e2c6c65e80610ede354c69d81bb104e1ff43df87071ede227c0078d49000e000c37b822f1052074c6a5400f804203940678b1b197a227c03c8d49088a00262178d4f2132352a000c06b1a6e008407280cf163632f40308d47038e00046a1800f1a7e0c7442e825519aa354c0048d3c801f01ac69b8b1b197a00046a18d3b001e351c7998d3d195a01ce58d8cbd1e6634f401d8021017201ac69b81c701ca018412d8f8d1ef6354c0fe8d410bbe0c947bc83c48003003c58d8cbd0002095c12880af1a7a07cc69f40018042039458d8cbd00d634dc6a381c70002217469f4001801e2c6c65e8001007634f40f9802100170334120400180d634dc6a381c7163632f4030802101ca3d540078d4700d634dc01080cd011600040058d4100e634f40fa80af01021c1c7a880b3103a34fa059c31d046502be01080cd163632f412882411a7d020601080e5163601dc65e4073801e01ac69b8d47163632f412b80731a7e0c7444540739882003e0078d3f16360084039810080fb07cc6024073963602d465e400f862e01ac69b8d47038e008407280cf163632f4030885d19aa))) (q (q (ReplayFast.packedGroup 6 0x2f491d8655025222f211fc149017a14947f985fd1af60cd40a88295119e118494883e3047a179411f4335829202f46bd865b0cba14947f985fd01c6020c1f68468852b105412792970d320a54183425582f62e1211fc6ab0e661d920a2c65b0ac502f605e85530b7e0c5c42988350d920fec11f8839106e21042f187dd0fce1fec8f484bd0a9a21ec44881450a1108fe1fd87eb0bc502f641a88530d92210c3d780bd06f217f488f839a830f376c4d340bd84aa08f411f81491fe60c140c3841702520cd405e44178bfa129a0c3c255047a08fc0a485fd030e105c253c6550cc9105e41a88530d9220e43ee8129090e0f442f983fa866b196c20b84b2830f1afc7f985fd1312478c3fa84a70caa339c0718335030d1fd60948b39016d17d6802833e84ab17f4429825506f20fec4228d9b10861ebc40a45f39122178e4fb860d16bd09562fe86bf0be604a418281490bea214c41a85bf1fe642741a391ff02ba054436484671af620dc32e87e701c6039412a85e30fea0fea12acc9d196631ac6588bbd03960b0412a48538a3a213c3068b4c909f145c4f6439b87362112425c3910726038a422c9e30c1a2c9a41ac6b107f72dcc30689fe87cf08f41fd84f309e20f9c1fa43fb899e1ccc1fa83fb09f120ce2b181d10a8902f609480bd031a038c413c48b0a7e027c32845ef854e17bc155417f890e05fc245414982921844413483180823d22413c60b1411208633a8ace902b447c1cd45f58cb6105c2fa481183ae038a3ffc305070e493c857407d870e01f23fbc55124411fd635f84bb0d2a1a645788347080604fc28547d38aa215244ce4309861249c23e8c51713f11f3e36d8b928f970e3c0714313897a04ac18984e28f930dbc94742938a9a153c4bd419f833e0a4a3e3c727166d197e32188f685233dec14844a78cbe470c25390828bf717ec84147c3860a07540e880bd068d1f0692683468f7b1a848b647bb85ea19a23d2c54f04651e8e3038b3e8f430f440908a468f3b1ffc40a90888f171ccc27947898a9e25623c1d189024244723bbc3d11302231a3b5d17f159d18b61bb8f9a8667083484982df10121dac1994017802e18b22f5c0170bd5194e00b86528ca3005c328432f802e0cba1fac01707e90f9600b83e48663005c1984593802e164a2cbc0170b2d07ae00b81ea836f005c0db41fb802e07ea068c01701a11dce00b87a28edf005c96d4765802e471a3b1c01725a51d8600b90ce8ac3005c2b0475d802e3fe23adc0171e09061e00b81868267005c0994389802e0e22183c017060d0ebe00b83ae8eb3005c6b04747802e3eaa3a2c0171c211d0e00b8ff08e7f005c89e473d802e3fba39cc017209d1cde00b8ef081c7005c0714033802e00ca399c0171d4117ee76185fa8e470dd478345a9841e15e417d877922c906ce1bb80ab091a06cc2358912870718342ff89e680a71b7436d88e9167a2d2402981c38d52070c34887228387005c23f85890c8209e46f0872d1dca0d6c1fe83e925a5014e36d8b490dba2cf447480530193133477283e707f600aa029c01716861b6c5a486dd167a23a459b847f03861a2c34a86990c8233ac01a827914a21944029818d0dc20342029c6dd167a1b6c5a4847f0b5203241c1898507a22a7c8d3812b0422014c02a8be88b530d4c37441c38db62d2436e8b3d08fe2cdc5a188e921c23784537818f130a1cb40e18ee513d6087c54f843f0b5204ac5f4472d802e37840c790e108fe0d7c0f5863f209e1b8604f848a87071b8433e86df0a0e472c54f838313091ca613a87f700690e0e0958a5107064662064c371019229ba393c51316751c8e00b8f0d24261624374802100460ff413c83570ca500ae00b8de1031e00aa390c71d0d351c7e2a985de8e3b005c80c471587ce13c21b3cd2f06cd1c4e1d983dc8e1b39bc72485c91cf51c2e1258bac8e0b33a42b58d188de712f41d842ad8a2e0ab2238c2fb08e11bb628987050daf154436b46eb9c46172471446d78a262242342c2571a0919ee13c83688c9b016c8614635899a3a92309c6130c6a2e343078b448c6b18243018b408c2727a45038601141516e670d86cf1c3d112e1fc8dde86230e0c188867d0d0643fa1f5c5790c1e112a199c6031d2d087631286d10d1e16e20ccc6210a4e44120a9c58d03e616da08ed1070c5d0136026808480d3358c0cc819b032a3562005c04f03e6184c04280cd019e45440058153205a1932005c613009e0214066915103e6002c8bc8069009e07cc3ac86130016021406380cd22a218d42f282230bb619341f586bf066608741f48307006617548e3811d0cf61d0c8e5467b8a5605ba1f5c3eb23350cce1998653192505160a288348c6b013c3098085019a45440f9800b0c6a013c3098085019a45440f98fd0828b051439d467981122af21e2c499078919661b783628c6f1ac493f462d9d4213da309c6130c5a07cc32681f30c6d184e31186128ca71a6c328c4d509a600ca326c04f0446161c7d2463799ae397c335463583e622ac111462d83e6013c1f782228c27013c80744ed89da3aea2d5cebd087e16ea225c8050f8e203c2d5844b049a173a2f8c035095642fa2f7c055044517b635285510256369a040c08106d502ce0e3831d1cb202ca2f5c0932299179e21788d884ab095422387c889eb15e410784f48bc3) (ReplayFast.packedGroup 6 0x4284104882d02120edc8118046911f08642dd488d96b6220c4f9488b87d22b92441c20f24190e6e365883b0db61a7c1508e0b0736220c380891c911315ec3f8848d20fd220e2bd8643041e1fc243ecec1025121862bf886090ef081c96f4861845e101c2e747758f1e48343e19188838b188c0e2429f84a20a7a380c54f1c15161638089dd041a285a207c1490d3e103c40f839b0b0a490415044db8c863a8c41b86db0d660bec26d88ec8a5f485c29746f9962a28fc90b8a868a5f012487c857b0db61acc17d91890412231c6f483b702121be437a8775099614bc31790a3057e09a242cc64310b1217653c8aeb248228ba18dc4bd0d660c6a42dc4071ba921661a5857b053a123610383d10919215e3218d8a863715fc77784070b9e0c6c6ea42a18542250a42ac6452591192e87b8a8a881315fc32584090b951f0e103812125bd1ca620f83c909e1062e186818a87270e4c3e146138676184a05fc671017d06de01481b683d303bc0f444ed86de1ca21e1c3c309d91fae2c587ea90a7133c450425d8a8e097241ac54d21990a2e352828a81d70ad407541758d4205d2401c6dd11c11de60309136823f153408f476f811e1dba154c6170551074e35081d2817f1b7c05f41b7803a06da0dfc0f51815000e0df80028ec7487c3b1475b8d4a1de2319c803149d18b66c6875a891b18b4319848c8eef1b2c41c878f10021b6c2bd877720fd200e2908f8889b71a7c2bd90a109b61bf23e3c7c70a32147c5a947478a9a2d7a39bc54725a91c9e2a68aea8b0b153c49841b387a206ca2c1c54f13450f7e2c2858307bd0fc609090f687c3147453c429585f618120a4c295029217f42928522853f0ad446f429582920a7c14a8cc107e20f8459c85fd252a02f47f983770eb204a41758736844b147411243d58a3a1d1a14fc2950bfa0a7c1ea45e3831a178c2a18699233d178e0c6854487f7010437443d58e4e02f431b88530d9220e41ea85e307f6376c6c586ed0b3e2b223e7c1290a851cde8cf90bc8cdf36046ad8d651b9d17b628e8b4c89571acc3374295852a12ac0a485fd038a3c847b38248852b0a541c144ab852a05242fe866d170619941c184ab0bd9196e02a87368bdb07141f78f710911142628e8af2852b02dc14a44358a9a153c4ad440f881e28cc3218a36881f19143238afe877b19145c943a78a4a443219ac6db13590a560a48619052a0cd41d3860d0a9e24ea1d3c54f12310cd60a483350c1a0e9c1de850d1d4620e43c789070a9e253a1dec5fd0a464b5a1d3c0bd0737153c4b04335866a0e6c2a78924873705241cd850d215a153c48d439b8bfa148c8ba4335817a153c48e429582920a5441083a707361acc19a860d12760ef4286886117aa04842488a54877b05242fe8523214a295219ac335136d0e9e0a485fd0c8a191c21a89a3140a082c45c850d0a4642945ad4295852a0e6c35981490bfa1c9c417850d0a46214a1cdc0bd146618344d84295852a052434f85fd0e4e207c3d987a71de60e6c2868523074e0ef43068907151a103c7cc43bd939e0ef417d8bfd124a04ac4f743a7886a0e9c284452387da22f48888522873702f441786b30736276a1d3c6db017a0e9c30690df14fa17b44b043a7937e200c4e9439b817a183486f83a714f90a5614a85fd0e4e052491d865b0cda0bd41cd914510a60fb42488f37091d0a5674982948e4f1b6c92d87ce852b142428e82948a1302f48fb8aea852b10d436d8294886b02f457f860d13ad10b60ef8f9885272b8c3228a2c82930a4c2848148852710d42168727052518162a8812b118910b62168435932e0522216c727085a1c9c5998727017a1844302851f13aa1acc36488390f1e23744934293885a2ccc14990a5086912d62908ea310861ebc3598f0303be0dec1be8fa9096e12d479d47278bfa05246da87268317062c63e472782923084103872710aa2cdc30888348e4f215c28f872690af05246108207017a215c308919690af02f440ac81513b5215605e884f955a22e45794845959e191450d48358a3227b240ac8b9139d1fd61fc85bc8fd70fa42da423da2ba08f23d1c58723ae0efc4d447658a9a153c4a4472b87de123a329c3f90b69148e76e8460882b037485842438db6284211ec24305920a9a0fcc51d109d02f605e85fd053e02f42fe823d0cca1cac33681f905ee18648a183078b1209220fcc5fd017a07e411ec0bd0bfa08f414fc6a90cca19b4183841509562e0c85d829f0dd1105682b848a860f1aa429186e8847b02f44cb841518423cb44328c2100ba161c35f86a91fe617f44d48307047a199433684230ca6195432d8f71212d01de8ae80768e8f145c5a94737815a3dc491641f984921a3c34a83ef20c2071430c86a9252a19945c181f9095e484232ec9fb0cc917ce5b18ddb135507de34b81f68bcb0fe4889922a8adb16f41f4874683ef07dc2db45099fe617f4225d26307f2112c2da84178b1a0fd220ad22923290f8e11f855c871f45748a882a6817b02f41c1c3831412181c5c743838bfe1834506433b86760e0c19d87a313c902f605e85fd082a0e3c1f144158d7e02f41a485fd252a129c1b6856c87c73e5c7f985fd0e6e19b21cdcff30bfa1cdc93480e2866b190c4dc4295906a20ba11fc0cb217105162a78ce2817b052411f80bd03ae051491d40bd8292)) (q (ReplayFast.packedGroup 6 0x10d4444872680970a4c15680150db605242848e0b0096191400a8293145e285451887f7016e24c2025c5090d96210c3d788410ff620dc3f388390fba0ae44cb804b116222cc53c8a7b128649ec44881df250a04941e891b50742125c2ac8865056e03e453f86f710b63c6a025c99700962ba4817895c8097265c28486cb106e1f9c41c87ef0fba1b0c57987f721b212f4448812107a221941a889631dde0be4025852b12b2101c0b7813f1ba9012e1b7889107a221bc0e282d904920f9410d804b0b16062c4af818f0b2d0ae653b8ad515ae40bc25e84cb12ad0a4e00a82ad0526143456f86230bc90a4e0a480150d9621043fd88370fce20fc40788390f1e1b6c1568e0b0c8a0fe49378a15146228ac44e899710ca2604358831b126228d44718293259e4a142bf840910ea101c15c85590a1612dc37b41b38366374a15fc3f919810ab600a8149057e145c156864315e90afe00a86db0292382c3218b00855b1a7c36d87b3107618dc3634015855a265c00a8acf05f6052435982bf1b2a048415692b7040e4b7c36388390f1e26b4095834a896b24a409589f2891b241c49442ad802a0afc2468acf05f605243598d9502424adc36388390f1e02dc25a89a314d2160c0ef88dd11c62d6c143823716de2e0438f82ac896b1acc0a486c7106e1e6417d8de910721e3c9208883115224f48178a57092212d4526448d802a123459241758d8e20e441d880102e9123600a82bf148a05249208ace857f20f400a8acf05f60afc35981490d8e365441c878f24de1234095888c891b268c35981490d8e20e43c78acf110624a2209c869055d0c0e33f84e4857f005435981490d8e20e43c78783159d0a7696f83f925a206ce10d8016828b32a41d18121036503562bd90a1091a21ca025c2671d3205dc2358ed705361222012d0f90c5e428c15f87b4802b0054012804b0a1a169c29085e50c462a5a025c025002a052495b82070a1a12840e287c6804b0054012814508261acc0a486c710721f7441e831b009621941e88955155a1b5c55c404b8d660524363883f101e20e436d829d01aa362c322804b14390a76553829d060615fc2e7441382924adc10382fb028a005401286b30d8e20e43c78c21107a17cc777834b1bb612f44cd434b94b6241c4fb431b849207142c68f590e550c0e4e2822f154d0a765508a95080e2a9a0c3c987131a101c4bd40d581aa251a0a2c9970029012e35981490d8e20dc3f3883f101e19144228a2306362862023c86920f60aba012c025002a1acc02581490d8e20fc40783f910ca265c0238a3d052e09742a780d592962544430891a808f1aa436d86b312aa08cc3228047218e2872023c6a90d661b1c42087fb10721d2402392850aaa431c50f404787f2133487b8121250a03540d040258292005435986c710721e3c8c4812110ee4ada00ac149028a00942d380150bd900960a286b30096052436388410ff620e43ee8047030e1d9410b894f15622a9436b928507a2154c0128486830f011c0a28149053a061c5af429d8d661b1c41c829d0a9e1ee2023c303028a05241a58ab1154a12f402384cb0ce9011e2a6804686971acc0a486c710721e3c3c180b686071acc0a486c71072205c42c80b6853b1acc1a5829d00921b1c41c881721f215ec32188370f321e3c36d82fb2312082447688c709b637a429784c70992409209bc13706de48d418183f4828b012c93781450d66052436388430f5e1b6c2098f010fa219147cc856f046d104e28686db0d66190c8508015046e0f442a3910d155d051693786b30096052436388410ff620e436d869f016e051420992b710424b244a7441399c604249428a5d0aa615542ef8a64828b1b6c35986430696051411b425d8a9e251a10bc6db0c8608da0f6cf2708c5048e1b7830282131b6c42a404b809604240a48b0d0c96085c20986b30d8a20dc3f3883f101e20e43ee812315122a14543825d1dc1048e2cd86b30d8a20dc3f3883f101e20e43c786db0d3e4624906881f040e01143228c210dea23740918b0b1626234458b857f080e07b43ad46f592d625bc4b6831b12e9085e32581490d662c34362883f101e085c5448a8507f2219454788611381085e0a486b3161a1b143ba883883db173c263822f229e07b43ab82168c9705243598b0d0d8a20e432586f5150a2a3476c8a868c97052435986db0eee2514546854f0c951dde0a48b0d0eee2c9a37cc4b71e95012e08492e302121b6c35981490df2012c36288390dea25145468857150d1bd620986f50f731b6c34f88628df3149414b8f2b117a133c76080248deb2c5481789728c97190c1194303861609c41b480e9021d09761e8831b10ca2a3a084c99702921acc084804b0d8a20e412e8302899702ac41a430382921acc36d84cb162a047c88e830289971acc3628839102e1e3c36d864310b2047c37c425d8fba04844618a8710f62a22084c10921d62c32084c10902921acc36288390fde04dc1fc92df12a643dc10384bb11722a2c544855504b904260a48137164e1b6c35986430eee428441783d10a8e192a023c1490d661b6c11940158d661b1c41c878f23124adc02288370f320bec6f488170db61a7c321857b21f2428410480471b1608dc41692cf0a960edc37a801509961ee428c83dc808f01143638839102e1b6c34f857b21f2) (ReplayFast.packedGroup 6 0xebc0b181b4824b0e2c972838901a24b2a004c3750dd21a34004850705ea060c77592e501a24b2c0fd4119806248fa060c6ff03d9011632386d6804b009400a80c10caa35ec02240c1808a18342ff8ff30bfa009400a80c113aa2b2c5c388030a2e2de2060c47f09da108a015c853099a0304015408f86de09d466e811908fa023c05487590c5a15043b74045804a0054022836f04ea431c929868d0729032613a8394808b009400a86a1042a1b1c41c884110861e3c3fd87af02de03244a08a49145228ec45688af11c63c0c2a792cf08e24adc17d82b706fa19c409080450b3a082436f8491105a29445628a63250a131c2ab86f8819304946e680c882df009410a801502de3b941e882170c8e1f042a68174842f296c4a0902f1451085635987c723dd04963639241107228f4092416f93121b1c41c878f024a296c4a08e9d145104969208c4b0dba2b0208fcc4b14b5030e52d8ddb1281009601281490c1a182c2cd89eb01720e0a012c4b50db6190c01280c3023e1acc4b4854f0f41047e01284b5018615ec32186db21420f4436388390f1e1a843d089810e6e20b488682fb0a1a1c044b440c3896a190c36d895523de1e92012c4b5023e085c012857b0c861b6c06186b3202245d411b40c38c861b6c361816f12b5009613e857b0c861b6c35081250d660bec3638eaf214220e441b821504120f5c40b882d0f3243e425f84c31bd21bc401287710f9a11b4061849f04d218c2092c57b0c861b6c21a87770a3a04943f84217823e12d43b2821707c21b2c396883e823f12d432186db023e12d436d864304ee0d843598765046509de25a8943125e09dc48d416f82de1c021b0c3e10e010496107891c823f047c92081250d661e92092d02f145d047e32186db024a1acc17d8361023e24da25ac4b50d563b4c2e644b58b9a1f242f88b070d664adc665820f09691f262e68acf0be33e8c1b986e90d1a1a242f845cd9d26173492087c9128117363b28aad0a3a1b2c41c85cd14521b7c62545cd8a3a17323e4d02f14b51f1e9208a3a8e5b0dcc17887c689db11fc01a84ed0d2a1cb22f8c275216e17c489583888f6b192413547a19c1605d43d0846e8ce742dc78e8cdc8b4b04ac18a85a511dd19c60ba83d108de048487b92410f6a490479882328bcf0de43e441758d3e05d4339867122d917362e6891488df11bc338867d1b29070e90981c284d7180c135459584a2179a23ec59508f91c5626787148cf3031c41342898dc60a22189c551062516a635285a88383070433c45e7892a179a007d2bb001d1dbe07e876e8fa32ef4644825718ad1f1e85a86490cbd01f61a4807c8b8b467c2b140bf817e171411947c1a4822ab23dcc16309f1150e8d58a9e8123024404a854286131a3c18487608f6b1b74533479d85be238a12cc25915251c766cf871d19f50cf66cb90af22ba0cf23c4c1110b550cf6926833c8b3316642b14783825645ec8f886c48eef04ac237414186de09d40a04775926a28b446e8a188eb71f048e54757a0f64144943472b897a248a393d2151f4d1a1628f83a28ceb19d4342471fa216471431f471d9b3e340c1258d0c8ceb230433a46f58f3a21ca335c61d0cd51b5e106852e8d0b49945ae4017a1e6005a33acb7b0a1e2d920a9c245098a054a337c1f913fa143c4fa425b880e096a325c5fd20c2052231dd24b169518be00e80ac8bf72d445b08407166917ce3508fbe8bcb314c029842f1755178604a80c70ab915262a492e483d700cc24081ea8b8b19cc29741cf839e15442a58a528a931a5493c41ed83da121a0e7c9370a9224e2087c369039e043a2e1cced087632922cbc3ed091d0e561b18395039f0d8c0e783688b07442c7f1863a8adf452c33245658a2226422accf751eb51506070927c8a731b745ab452f8d4222fa285c555170911f623e86408a1312a431f44e59c561502265cb8b0aaa2dfa034c06919990f96265844307c9136e88591c521c5132e1f28437088a34a221cc02f08010f961f28439087634ca148c65523b60a446e8406980d2093433744c98caa17ea262cf7b039a1312204c4091a0112de25b85c50b8e39d225bce450b86393a207cec3052d10262178e4487eb349c2138d2c87e318f431f80950e390f9674684471a490e6e1cd8d0f19fa094470f439b9c7e1a1470b431b80b6100215dc2bb0586342216cc5e11679047608e8872857f10ec2178e50852f0a5c8f542b9888a10ac68942ad90161f6a150c61723390a5e71e88f0852739d472785c71cfd015667b922f19e5005e96f918307f2491c2478055002e4b4405680cf09063b9a0cfc19f129a15244a4419f8aa2152c551418b8fa62d542a5898a827f1b8c7cc82df0416067a025c6b10a2e1fca00ac04b002a2c1a092d2411261012e092804b002a062c09f82928317049402580150db6062c149c9970869062e0a480150d961b8c34f83f9031602dc0d982070a9e151c4a1895f07e20a020d9d18325be43a409881390ec1062e8c183f910721e3c41d92d1057e06cc1fa81210b1643a41038315054104960258015029204940c5813f0a9a21720c5c125002a1b6c0a486cb107220ec05b840e824b012c371801502921b0c092813f0e4e0f840b7d2390ac904fe29085470a9e04fc4af82970f1104fe8758ade824b1b8c1cd85390d9620e440b88010dc6)))) (q (q (q (ReplayFast.packedGroup 6 0x34680905b1c8631942128409088e393479785dd0ba6186c1df852b09d201bc34d405b81ea400202cc4ad19e101365d28d008033169c1a2400d806e039c753400389fe0064212867f0a1a05940ad8deb1a0237040068e45089a114c7218e4d25523fcc383870f1ef21ec43c3856b1c9601346ec80031c7629cc4268e41078a1ce4727404d895a451c0e88bf31c8d000e95487090f6e1c1c3988ff3007a39140dd806101ee19fc6328c6318ce022408583291ea61ae402680030ffa392c24c84931c9e391c39c85e9078e390418c805b0dde079401980591ad2384a02dc3b707723e82026d2a90e0e1cc47a9803d0cfe0ac40268e410ad6392c2568810809b19fc1bd82bd204e064c0cb8d6f05321012006cdeb02b637040dd81651a02018407b8019084a12540f485031c96016c22c8ff3011a376404480070e2e1efc0068e3b009a418c6b7400d8cfe003415b8e4f0e723902026c1651a0201846f5815b1b8206ec07b801903d2140c725805b08b202346ec8089092a109400387bf05621d040858e4d07a2140428285290a1a0ed46318c67009a182c3838f4d0e623d4c03f8e13007604442428e46822308dc1dd8fc30ef2170418083b10dfa34ac4fa407f9ee2064c8a040079c9a100c6808f6f1ef200dc03c807f1ade001c5398cf9105212dc166800e811b340400c8425228e0744723808d1ef200dc03f8d6f14e633e40d48f70811b3fcc33f87d5011a0ac407184b11db6393a02dc15b1b8237ac0b28d0103d2140c7258495080603dc00c8c6318ce390c232803d25520ecc84085fd0e0e1c247bc873100b637648a3848680b707a428085050376018407b808902163d4c37783010b0220b43aa879b05c60c7a026c00f19f100666f5804d02ca340400c8e430e42390c95487110fae03bc9608e451d861942026c0191c8619fc02d804d0ab614b468092a90e0e1ec47028e4709523dd42b1405b9c9639242b48dea803319fc02d81111c8a006472481571c9613ec1ee415780320ed47248b31022239142158b3b02ae15ec2ac4019876a37ac0ad8dc102ca340407781111c8a102424a81e90a06392c00c831b0782156c723852d0bfe0f3200cc52b0c4247e400c84b105422e0a1eecb3b08661c02088c05b076a31947b683dd087e3cbc2c381110d762cc461343dd876a016c4cb8f6c876b13fc29284ef1c861c8426c81651a0200f495487090f6e1c4c1ee8e45076a3b0c7234721887605946804701810a340237cc495013703b47ca809a8de315cc72444ff9c9215cc6f5415789fe055c6e0467f847e16ba2c2c5850e2119466858e468bff1ec478c45af9c9615ac6f5457d98021ba211bd1a120aa08dc13e86d688471ea484943fba34a424a1c5c0bd248108de328838b0ca208dc33f905501561bc41bb85af07f61b8c2be8423221d16be82a837707f61b8c2be85a688471b2c756842287f7081c1fd91dc88471b8c2d784230bfd1bc61c580bd20aa265c05387468daf028c05b46a38d7a2b3233fd055132e1d1a328c6a70dd241541bb82368b9315148e78650893f11e424543118d460c420f5c18f03d50c0e3f1830286ff176c16b915080271a8424f4005894617240ec837f002600144d2840c8ce3022c82c464f9a3a10bc73a464d8a5a156a1fbc3f7144d0e1e16284a50c9e46f219ec38706920cf231ec21f18b6106e87e841b158e2ca4513441b940e2b1c53543bd877a29b20a0c58902820192070c5870c2e1aec4d4881d01c20b5c20d921c8c77241c16f8f868b4b1f743c78d8b0aa2169210dc4fb0a06372a10cc21b043200ca318c75906d518b6975836a8c1703bc03f408d80ce023424d87be81d7079c075824b255516163eb8584842f085c4ee8a8d041629022ffc57d0ed517c600480148bb3345468c853119bd142e2858b7282f3145c0bc42918c2a0a4201ad0e70d2e00d22e7cec31e5e121a2e6c6a51b4d167630185790b9d16362ec914a8b0b109c9604439803610e22bdc6bd0da9118e20f8e6e878713ac1e184628adb18e4330454d8c3a17da1b1d15d23e60d8a297d2590066086c2b643f587ea10bc21d8e88898f163444743ff8d2a0ffc399441788fe3a7a1e4d0411e4e107c1e4853e8627082c18942e58c464a741729263082d017635f88650c2a30843d1805d1a0d0b9e31280d883e70b9c79785b480ef07cc03b44b5934e2b240958b5e893f1a8c3528aa488db0344332442387a2469a207c54f12550cf619e86bf0ffd0fde52c812b127d0f8627a925124490f5e10788c0875f241433f87bc872b36a4669413b8276193427b438b8a9a2da21bac64706e90d862888360871312f4288880686fb0c1485b4375842214ba1b0c4bd0d6a0ec21a2d1e71555008e8708ceb0046378411f81d10bd509de31d8b9884d3065429a42378a9a296a10bc59b0b090856434834501090826434848e83f7037406f8660814f07ec012859b041202ac1bb91dd014e3ed2104c0411d6907ee0fd80090b3600542fe84a7070507ee0128009002a028c36183510ab607ec64b8f0c83f738549208ec683f3014420040a7814e486a0c1c40f090d028e1b88eab014505be3998720824b07e491c85a68013009400480ab20520bc447a835f07ed00260128009016d0406673863d04f200ca051c47f14dd00260128eeb25ca0dd4004838b024a033c05182f50202) (ReplayFast.packedGroup 6 0x7142db90e90b760f441f483fd035e046c0bc8197000e3a6c12382d501a618c20cbc24d0dd505e61e889d9141e27a449589cd13ea1b6c2bf82fb0aa20d844fe411b80e20734331800723b227644f4892b139a27d415c8294815b004c04c87cf015a041e35491af246203f48fc40ad8f9e004c35491af013200540e2899718420d445cc80ad0792046c00986a9235e02641a881c51842041c2db87570b75046e6748cdf1992344c0cb810a820f071461092e10d5246bc00a8b990d2a1a3c07e88cd000e00e42d8848e815b004c61086a9235e00545cc899700361bfc0568cde81fb3f1c77640ad8036004c4cb86ff19d2071461083c91a26042c0ca8cd123ca101204cc013132e308400d8143002602b41fe888b1fe60264182831723021aa48d781c51842006c23b812922160bac2428bcb170616c43ab869b01fa0d4c008832b0672212c00380e5020e046c7188dd71bc635b41c08dbe8237093466a89eb0586193a083cd1319b2337c15d8495038103f631890090cd208fc08340ad8026222c7f98c21090e16ec247847702520bac347839323ca212c0718eed1fba435204cc0131842006c04c8013132e308400d81428133457435483cf02520bac5e590d5072205e202bc5d1141229b41058ac88027004c08d805708ee04a42b180130236015c094847b05d6024c8d78bcb08ee006c05685e101ba075c0ea8f4921aa0dac00a86930d2e0c2c38c866d0cd2198430d83510836026437f882a813300340d480fd19c6375c7108e191c3602646b640fd828e03f42ea882a835337fc6f18df31b7237dc6b3831d04960d9a02bc01b002602b42f08056831f106c624418d99c603f60ef821680af122c00d8013023602b42ae80fd0cd219b40a185db00ae14fc8e7867880af122c24380570026006c08d80ad0aba03f4334866d0286176c2e4818f0bae18742df802701ca0f4437f853b031a1ba40d48ce30362320c6438c7118c22ec424d824d085e076461e41b18362317c6348bad04fe10bc4da41b18496079c15a82350ebe1e14174881318622ebc63b8c7903b61bea0d4cba9188e31442ca8c42831b1b9c1ac8744823711fc2a48221023618fc0f5818d0dc203420a1c48b23ca1572056c1891e1a024e373868d06d1004e0a1836d06ae1b9c049847f015a04a4009801b08ee06a47a48562835311fc23b8bcb0cd206c48044143812611fc374812908ee050a0bfc5510f05050e34685c4815b14f409440138036024c23f847b02522f2c0528201003a36c423b82650cda19945c18649015a1394035919f03aa0cc4373929722aa005435d853324d642ac11b80130fb2206c5cd9089172902b616d82030402006c6d882650ac6006c36b801d0196467c0eb81d5015a0db494b89a9091e005435d81b714ea2b440a18b94814b09ec5cb91fa8127122c00d80a51e1a157405286e906b6151426684d509a61a441ab8093019e03f404f866d0cd200cc0bf827910310296052848a82cb2e7c5d489f1177902963458a6f0a8a063c00d86a70126157424380cd019e03f404f866d014a476c13c81a90065029633686690d5609ec01888190801006e1b781650036178c374804103720abc15380a50bd619a20dcc01b06de1ba48c0816503720a6c24541b980821a341b791910556196405287390cd106a62c8862882f30cdc1294157965e077c4d7401b82ca0dbc29e847700361ba41b7868d0082467c8e583690e7e02940ab401b82ca11ec23b853d012a0dbc016801b061a1d8c8cf83690e7e1cf405282af230240e20b2c09109da04a41b78eab0a7d055e1b782ab055e123c1388772828b1ac41fc864b02f211ac7734117845e001a088c6bd1e15042e4cc84071305041e8db8f490e8503b625f814481cf4a6c68e409b8fd60382046c44d055101fe2278f2e80f3271c1068a1c809b4a4c0fe403f92560bec352840f1b0e414c20c8b4f13e900e64738292800f001c6f54011896247b2003c56b0de2392c02680070072004401f840880e721340df8780807f21a46b740399c96013472280031b3200fc680803901de01e438887d7001a391c24d84b8807f00fc003867f250d001e01f8425001a391c0268e450776126c03380031b3219fc22d84591a02393407b803900f23fcc00387070e823d3420684b70e7239040de83251c7217ac0e8901b1bb101be2c292a880b320cc2ad404da1ae00fe243800d800636646f5803f001a35ba01fcdeb01ce00fc7228deb09fe000c6cc8ec3009a109422a8dd91a021934083404d83a2016201fcdeb007e390c0378dd9011206e4039807f0b5e013404a867f0562038c0eb8e41058a0af415b8e4f1c7618e414c862f04f501fe001806f1cc501ce213849500ce208a037c04d0b5e0744678404d9bd612a40734043884e125438d85030e761f14825403f800636642428d6f001a37aa008c0031b3200360cd80ed0006366401f806f1c920034721843709be43140218717002201ca006c06f1c92000c6cc803f0cfe01fc1df800d1c8e124c04d8425088a110c6808e4d00a21c942b381af1c95003603f81170cfe01340018d99007e003203fc06f1c92000c6cc803f1c8a10ac37c406f80de025c03f8e45011a435c2d740e78ad6392a046c4551d86122203fc0031b3200fc24a807f1c86109c04d407f80de19fc22d928680df000c6cc803f1a02)) (q (ReplayFast.packedGroup 6 0x1d4133408d81122e2c03a8b3d012202345c2409181122e2c03a82e71679023606c80ad16ad0226560808914ce02340488b8507160092048c08d134201d459e8903012202bc04f82e516ad02be03a8b3d07de192a048c0892182299a046c08d132e2e12046c08914ce05ec9204089811202344cb8254811b022405e8075167a26840128b850c9602441e88b570dda2daa044c089170a02345ab8997134205fc2898b6a813f04ac18a893322bd02360448b8500ea2cf448183f3098e0ffc9354089815e01d459e80d9256e2d5c57d893303a220e40ba85f880eb0a3c500808d171618443658839108620043d78075170a026457d8ac1041e17e411588730242299c5c4830500e209d48738b2301d20224339409980ea2e14500808d1716184414786cb052a20e203aca01011a2e2c308828f0d9620e43c780750132081c9068ac0813328040468b8b0c220a3c04c8ac080eb28040468b8b0c220a3c56080750133265c4d0817f03662d5a03aca01011a2e2c1478ac1040e02645c386af21ba2c8c940807502420b7c53389971342376c0d78b5680eb021c500808d1716184414786cb107e1da412f822d04c601d435788370fce203c47e92451f521c0c3408683037a0e143cf8b6b018a03842528f1681332bec30a85870d7e28040468b8b0c220a3c365883f0ed2109448185b7040e43745918ac1248a0be47c9809916ae134426789a9043208a48be8a66813328040468b8b0c220a3c560817f132e2682046c099013e149c5ab9179011a03645c2409f9df202661478425170e07cc5c2809f15f60d345b584070132149c38a84628133101c35a8a01051e2d5c11b8098813f28040f98b85170e2b0404f880d04b5026604c922484b70b3c5b541f3970e2804212862124464a2c57d8b6b03e6096a14ac09f15810a3e28a8b6a81b32b0450084d9051e08dc06c428f9582083c26c8b8b051e48e4306864714ce02ac28e92450d0620d206cca0101b22cf41ec829515f645e45c383e116d50a56500860f041e220c1ae87931712201407e84f5170d03663138b6b097a0364785852915f61aec2878b870c0632dc2d4428f96ae2684560812b13122e2c01280bd126611bc36386df0b4a20e2133c5291679066609580db81b60c520c9ce7d0b8e39c20bac1210921046e3018ba08113447408d4087801a021c044890104ce23e205fc3cf0129022e006833c810f02fc46d8193010e226c0c98087110e05d40c9808721521d2c3ef89170116227455f88a3244e2292045c193010e05d4854874b1de6245c90688dd1106081c4518199114d021e44b81750112021c04582df05360a5414786e303461d343d68f988537077c0ba42958efa1eac7cc417582ea22120c9c36f1e0e245a0bacf09122d02fe8e98916806b099c74c817708d600d2025c04b08ea02fa025c0a7017a012c9208954817f08dc32383d5109209f411b804b0c8e2ae44aa899f0dba1b5c560404b8326009405e8647248202fc106854f02ea0f4405e854f0096169c70586dd001a2722025c29513921b7402589c6852b44342868e0b0db63b9456740bf8326009405e86470a9e02fa149c38d0f9509fe7d982ae84f700cc3ac923c84e327840ef892a84d305e454f425383de305a022c5790c06011211dc4f900a21e2a100c603047501e61008079156108061078200846b209479783e4844b2de45818b6313562d1c25e85510a222aa2110c9ab02562d8a04cc0990fc1080e39c83aa824b080c09285ed0d862cc428683ef0c32092431184610b161972092c203044a190c0924203958a080c286911107da1c5445e8f250a46165c241861d03da0a8c75b42038a42145c2488b3a8403082c52e40c18c3a03020fec555134107d6065928683d71b942f98797257107a63f5811883b715e41ba41d98d760eb20ebc2691b85074605e86c6838715e4441820f0c0646320e0c60305be08341fd41bf88463bd20dcc12b025f083c18a812f06061e5204dc5890ca50236432808d013506de239918880b706f402d41b18d623b620d7d183053906a68c1844a808f117402341978a9e0a1414381a681ab190c06a4179969626148178b3682870c2c2f7411ba0720642083c84b06f9026e30d809b184103261b780c881fb186c25340e18d6a182491940d38fd614ba056c6bd2165029635d8b2a8147185c77c8865055211341df80e110cd027e3c7888281330f641f54095801a21f2048c3f30c9501c603e800880db04ac188403fa41e16da01cc3050eb5006e2c585ba8027027c247400d8036004c051821f21361aa48c081c325c6003404881290f9e14fc24383590d2216cc03687a302850036009801b0146087c00684870b663fb4336400d8aa6004c00d80a3043e1aa48d781c31e5a025423b82eb179600e430a8621001a08fc2b184150131003600a8ffb007e0d445cc8071045e003201cc03900d618b2051c18906e2028c374868d1dbd026642590d4807307d405240138026070c00989971842006c01c80990252050a04ccc210a7a050a038c01515b62c145408a3912ce1a9416f81df021222da01fc01513b2283c4dd89cd13c21b6c322803e8073004c35491af013200540e2899718421f3c0838351173202b403880d30d2a1a3c2c580fd119a06bc0038039032e16c414b89e881a7308435491af002a1f3c0838b9906a2) (ReplayFast.packedGroup 6 0xbec00780fd16862d24321811b130a153c51090c70a85039e5a3804581aa039c54f86a5008a2d2408680530c8604543ec4045808a014c0878b4302262c4408b8a9f06de0c1408d8985024619cc3d385a51e4a2cda091c11b008a0dbc08b8275073e463c089810f20720034438411b9e12035208bca9f13d62b9c35b810f1686011444187930f1a203c3cc826b1dfe19242f341138226011208ac805023627aa089d27501a901164f5810f1686044c50c810d00a60112089c9eb01aa003c08680531686180c0ed8a50821f003c06a410d821a3ac406a410d821e294454f83170219043e57389eb0dc6035454f81c301cd04364f580d5001e2d0c84988090f2e289417c877f0f5e474c7838371021a043c4b581bf03820de411486a2821f03548e9813f0a960034587410d95a604fc4ac40e7801e2d0a06ac0d51686043c073899704b9039e06a8b43132e2d2c086814901aa2d0c087823701ce005c8c192d1024204941ff8281022648aa073c10d01aa2d0c08782371696045405788390f1e045c05b8239002e04840738314822f043c11b80d5168609742a383f924022a6208ac10d01aa2d0c0878b4b02922b9c35986c710721e3c4cb823704ba0a0c00b410f9696043408780d50d3e014c08b80af1072045440f4117969604345a1814900a6265c57386b304661b1c41c878f022e1914567890713d5045e50c8775241a46243e18a4a822b2d243228a508227081c0d9410f81aa2d0c0018997035209a206ac10d16961a7c02985f1015e20ec06a87b30c862d2206acb4b009629445a5810d0be202bc41c814916761ac406a8113159d035640b880101aa153c2a3800d12f904360868b431696043c0534113a5b227aa087cb4b021e261405781131622210c3d788410ff602f459d86b111ca2b14781928511c6072c2ab82b7044d044e5a5810d00e22d0a087cb4b021a043c528837701563ad402091dd04fe06d409a9084821f02bc41c80bd168608ac54f410d821a2a7c4cb800d130a2d2c86e8179015e21043fd8b3b05b2145c0a29285161d0436086883d14a104360868b4b15ce1acc2fe89eb0d8e20e43c78907153d04365a5810d15ce2a7c2c485b7040e2cc445c410d95ce162487482070ca617f414d40e7841627aa036c55100d903161b982f11e9d02c6185867a8153073c0cf92410315028e2d486df0385025e36e88fe812b1acc3578aed0956258c570851f02fd02067718574801f003c006855a801f020404a82c70c42448c5ba883d165a0d3c369868f2462426c2da87eb0e4610fc14782ed001e0034051841f2516001c0a38047032603144a84095810218845ba883d165a0d3c369868f2462426c2da8723087e0a3c133816a81031884911828f107a46dc31080a317061884147883d022a3d243a790bb03ee426c7d684170101011e0fe899a807303145654003a302000c2d982a5091d000e1b786150006131c11e81410c46188414e8039002a0d445cc80470a1a128428d811715b9011e14e86150c42265c01c8141002a0dbc00184c7047a0d4400380950b761a5c2c58695001a188c02391cb249a36e46ff831d161102561518270808f00545cc86a90a8205c442881b30e1900e614e899706de000c2dd81410b16025434786950c2a131c11e862122e2003431185fd00723b9c244809710d202a43b08047046e0de41b78efb093a14340bb835f054e0b6c05886cb10721d243ee8cc3163a09640d28ca912e102c611b89af02ae068c3a5874d0fbe1eb41ce8b1d016232a45904047800616ec1b791710282162c04a800d0c2a131c11e8997091202a431188691dce1a5c310810f06120a640b386691b660aa2001c36f22e2050400689970c46188430a829d0d5216c41f483f907fa011c3ac826f024616ac08991a3021a0d8c1b280030b2606cc0b9400386ca00541a890bd0a822e6400181fb20d61bac073824d142509be4cb836f008e0034311862104de49340d9816c84df0a741b7917107fa0fa43ac80470c46188476b836504f609bc15c835119c205aa15cc1b31df50ac61798ff6855305344f58b310736397c33441b3836614aa151cb99045e2b6c0ef89668543284c2908814853b0dcc8c0429ba56e2a7a14ac2d31d6e15b2147c6210cd9089648391211f3103161108224813f084404f405b837a0adc02d87530189099e75c92e90b7901a6034886b199a1d4421989ea84b724f40bf8a5683d3490c36186190a562cc405e86151cf21864361852b0b0e1afc2db81e9132e26a412a832d001605b20e8c0af10721a7c40f86dd011902be05e86cb0a1a074435786b10d5a1b0c09288fb16f202e459883e7015d09563548788810f021c82e4073810e01ca116c0870b45089e04391c0843b021c1914219810e0b8a0f9c0871bcd06be0438f4a82f7021c6724175810e1bda093c0871eb903860438f1a818b021c06240d9810e3cea063c0c7250d02be2c784c8815b1504035409f8c8e089a048c3150dc61e4c402811a80eb02245c58075167a0b445ab8ac1011a2bec11b8b6b0a1e445c093812d0122021c25e808d15f61ae40448b8b00ea2cf406c8b850c4a2b0417d86a511fa1e343ca87e311220f44830891117120f7c37e4091811a2bec35c8089171601d459e809101b22e143128ac105f64834103821d217616dc1e889110aee1bca048c0891716))) (q (q (ReplayFast.packedGroup 6 0x1042138c8e8083004435486ab00a210041e08869091500de35380450d5600dc6488431008100de35380450d5600dc647843d008314ac64a403780221aa435592a4804f10dc02240118d16004402080050cd212c402c401180de00143348027006e1a2434380490a9a010403c847f002101e602080050092154c343868d0dce1a9c2cc83ab03aa0d1c1a880ee80df156c0204053800a19a2024c037004e109400286e70cda19a430e837f1fbe457415380491752311c62880f3188a3124030849505660cb41938c07189a071c07040498d52015a01bc037004e00ec2298bbd0ae62e9a01dc0050cd900de01380050cda113c229861d01e619a421286a90d4e1aac026824f1e4e046401b803b00f61c443eb866f004e10946858cb0804f0124022844500920114002866d0cd210ac21b8bb9004e2eda020c04123ea00143368053117603cc03c8c1508a61164609806f182101e68f08161192e15ac6194053a3ea012600286690cda1a9c355858d009214ac5de4049808a1a9c355852b258d01068fa80050cd2192433685fd0d521a9c024820722d2087c81c811906fe09f4026804100a627fc03c80870caa18a4212808d0d4e1aa45b88ab70d562d4410380051d7a26640958181173e2fbc5f583db053d023600286690caa1b9c353868b0996061429f80d1052a0282043c6a70d522dc4002868d0dce1a2c5bd811d0dea11ac132809301d214fc15580ab032101e63548b730c921aac55c92d9014e02bc5a9817f13360014373868b107220fc3ee87ef0cbe2df487080ed0119014e00280528083001433686690d52012408c804d043e09f41bf804100a72efc6458cab18da0ad4217849504a22252020c0630392140c020404d895e40ca020c005190a2ee46348041092e0ad412880d8809347d400286690cda1aa43738049009a00ec2ed915d049e0a9c02b8c590a063142026c04d0d4e284a026c6ab13ee013402980050cda17f43558a430d8a20e43ee86690dce08dc02589bd11220a9c1e88295090d014e3548a08809b0014334866d0bfa1aa432a861d008a282435386ab009a27d450782370711013635589f703622842024c0050cd219b402485db007627fa024c9ff000a19b435386a90c52018c8fa86690dce00ec8ae824f054e012422c804d175231646238c4518a2313c07981c9092e15c47b783ca809b1aa403c4049800a1f42020c00501e603e45d8403b807601045d482511885010612b870a807700145d88c47049a318201bc03b176e01245d44005800a010402986a9043e013400280871d8600dc3b64087800a011435386ab010e11142958ca6810f001401ec42f008900ee01e803b189d014e07f8214809b015c5d44037a546121a002cff3006e01f4026800500a618741234005809a039c35480d508a6010410f8663084a021c5d980071922326c624824d0009021e026803701ce1aa406a84530082087c3318425074a058466d80571752310c6168c4d18ba03cc04340d58d52010410f80d500324aca073c037009a1aa422f8041043e039c07b86a9009a010410f845f08ae05740b18057013903de35486ab022a325400485ec81cf0d2464a8019189101ae60a8c3b18d632746538bfb063a03dc16084950459014e1768037809a014c16484250d520104331821f021e0bdc7d380e501fe015c6168c4917522f3462e832d064e018401b8c07189a3de40dd821880a7010402680530d4e20c42fe82db0d52087c08782f71f4e08fc035837901ce006410b8cc30835039e616856b18b101ae343868d0dce0cfc1a38365029e05640da800d0321014e02685fd084a1aa434486870d1a1a9c35582cb242a010410f810f062e0cfc8ff85f5068e056411b816501ce0064092867480331aa435386ab003219bc5bb820f0bda2dc2026c425027e013403580ff08ce0bd4089831700821aa4353821f083604545d48c2d02ce0584029406b809a04fc35486890d0e1a9c086811700d6010410f841b023631440a292ed0bee048a035c04d00d5048e3538b99251605f208bc04d02690436026813f0d4e20c40358041236e417c7f390cb17762e62035c0410219013621286e7028e013418b80bd02823264035811702d2059c0b08bc1187e094c2be406b906211b2026c147027e01341e886890dce11942308169193230cc0a4856b242a325c091806b0ac20ea4418404d8d561aa40538b5f0d561aa405385ed046e01345b941478d521aac09f80cd0196033c07f823f08ce119411b850d07a2051c31b80a70d9220e43ee8b5f0d5201342738ab1024204ac3ae8994828f02f443641458dce0d2408a82ef05260ea20a0c349193104fe09f811b094e3c9c8108486827f1094373868b026a04940a48c99196a1154226816702c230fc5e08ca30afa305c01e81ef03760c5c8b7839703c606544368c2b095a211c02c4135826a04fc35480410d4e106c35386ab16fe2b440cc8b68827f1a9c4d74135808202da091c6892579046e06f80cf08d9045e0928149196903be34686e7233e325a073cc3b18d6327462b80ef0582039a08ac6a90d4e087c0c741138082043e35383510d52087c02b8c48821b1aa4353863c81cf079c126906d20e9021e16181bd010d0356354821f00ae315a029cc0703de2f9a022c0d500a60d340228b47235a0352029cae701ce03543538053153e) (ReplayFast.packedGroup 6 0x2bc41c87dd0016003402280750a3e32a405489410c8a26b2054c12b04262b3a053c081107a027404b8015015e210c3d7809900562c7405381df1f32296a053c9370c8a263a04ec9970101025e00a8097001a074204bc081005608da040c0250082269c00280af107202040068075004a1a7c1de8096810301040928025134e0274002808103be03145934081804a05242a780810aa6177c285409d804a104204cc0a7013202dc0a4869f048628444de892d0c8a04243d288390d6602bc4ed40998152273c0228521013216243158997001224b404e8317017a02bc86e90e9107e210442189e3040e07a44ff880f0ff61ebc9228f03141a290c9428681080e0e1c2e540a9860e0262053c83d0131028605e8094813b24b481789f681330094504409580160022012c0110049020e1b78305001a09d442f90e680e3107c76191da802f361406b8275020e005c23e871f08f2195c259403580ea02bc41c87ef006a2ae2012c0710049012e29f8074804b166c0418041004a02f405788390096003429c80a9023d012e020804d001a012c01280af10821fec049cec7158a25049428a488107010401284d9010602bc41c87dd009625045148a5b02561122046c0890516069a044c6e3051248dc3a5874d1de61eb418a81970741021e78a80748107003403a407b9452273c5418a9306662b2a000c00120ad01e6000814a80df00040ff406b80022332032c0010d35013600083ed0a4a2aec248813109e204e434886950d3201ac972816f0b2e121c026863904e61bfc54d866b03d901360358597092204e4292871507da13c409883a715760fc403286ff07860134234406b80ca0fb455d85250b2e030429140658a4a0fb427886990e2a12441d38136802f36141be8275020e1ce42844009800a01140048521046e265c00b8149107a019456791d11c16191403540658292148436588390f1e08dc0328149066a382c0378965091a096a037c645128101966ed806480d720f4514406590721a7c0358065155901ae577895b021228ba032c8390f1e0d2a00bc005107a001400b861500d6019479684db0d8600244cb8207008a14842fe80950d8a20fc3b488390f1e1314150806f00f22b2c541822f057e098203cd20d205e25a2035c045000a002429080170c2a265c2fe80950d8a20e43ee878f07a2003403a83a32232296c035806f955a4834579406b84162ab200bc0050522001400480450a423b1485d820720c20f4400686c900ea20e43ee83a3109d0026002801700d61854004858921d23cb426d85b31d8a17f43618997008a008410486c100de13e427b850d09761b1441c87ef008e3ebc92440478ab601d481f846b07ea0e542e18047032a067429b406f8002426c7969213065e13ac0a64017800a00244cb806f002e1014924406f802a0014035861522861eea035c001000a498c00489970fea45cc84d809b00d61a54347832f002d01ae3298004801320f4002c0a700122c04020800480a70014580404f80021ba2004c00900a63a4c027840a80b30004769405380122b22027c0011d65012690984ec80870a5c022404180023c3201dc64711d500de1ec8044805720f405f8ee6803300048d740118002431a005c623038a092430c83ef0b12196c2474005862e009459380050b7e1acc00888390015004618b80251592004400a878f241a081c0474011862e00944d380050b7e1a7c536800d0112004441c88430f1e025c3d78ac9241a0a1c0ef83a080231acc005c3830d8d001618b8015000a17f42538317004a2e3a002c317004a00145c78317002a413423881210d66009436388410ff620e43f789a7096a1244022802b16e6026428c81d6800b0c5c0128ac88003014c0088037000205740b48163000a002c22b845d253e00640248c15194232cc0828042803300148fa400b8076001400880370dce058c0b4815d0afa32d460b8a031975001600880370dce0064354821f009e42140b1800504fe057407d916900160004343868d0e720d1c03c401980020044002801908be19b200cc0190002010400886a90d4e1aac01d806b00b2115c2288c5b1946137c95f8aaa80b300640358059254d01ae01d8041003221fc0908001006e004400286a90dce1a9c62b8cb508ae11746538ca108360abc15380fb02ba0b4c61d8c15037604140218cb30e7201ac2ed838e80b3048401b801102ba2ddc04e403b8bfa00ea00cc03700320126008816900b1006601b801102c600645f3400180220014373804908260002024d2b1002100060088869002200dc0b18169008a010437386a70d5606d4024800100de30b45e68c5703361594953406f80821aa4353841a800300145f38bef050a0002024c0450d4e1aac52c83f717f6144453040419fe60124020812100de01e401b80110106057425886870d1a1b9c39c834705ae467c07140798022020c01b815d02d2001437386a721da3fcc101406f8d5201bc0a48655067501be020804500de00dc00880050d521a9c0b48c89196a18a443492b10b7e176c5ed8c5701d631aa037c519254d010601b8011008201140b481630a422fea020c06f008200da037c01108be00ea02cc16317f5012601b801102d24782020c0410d560f545fd404182c6004201bc005006e19b4008845f1d7d00de01b8c99008216346484041808a)) (q (ReplayFast.packedGroup 6 0x3be47858057043e01e40114071803201944fb89e3139e00444de81df0a9e022404683550dba090c0d0800502ee041a037c1770a6a02f2032c003139e0194095800f13fe036c008805680cb0104496405f9e5e1ca202ec0030032003c5648527157e3be4008807a802f000c00c8b1d03be005c5798aad05f601744fb822514b6003c5af8883041e03543c78791225a1e9c1bc8b67074242dc13a82db0131017600c8003155a005c5798b1d03be14a44fb801900062c7402e87a7101a0e8416d800f0c4e3be45af8b630f6a199a02ec0030f1e220c0078b5e802f27dc00c800300ba2c740ef823722f2488c2fe80190006003c58e8aad16be2d8c1eb828d16ce005c52d405d8222000a02dc0e70e39005e00c80832072005a02cc037025d014e2d8825480970024564404999a200f46d14047a35a000a005c00b000500fe2cf9204806b091c12280dd005a0552019c22f021500ae001861b0841008e71680e71c65006e77c8002802b189c0014009801e000e00a800300120fe4081802a802b000c004804d0066490c4cb864d01d602542e780811c1d000e019803f0022010400180150092014a001c0110082008c004803501d61b7404e804d0006006c02380498082008c004803501d61b7404e804d0096000c35086470f663bcc62587e90422027c07b830f01a622d200dc6a10036191c04f80d9083100d601a800924de010403780c107c6012201ac041006600249378023000a02740268003006a011c045809501861f942d680650ff2017c024404b8082012c004804d0dba019408080808097012c008809d0006008c04f80468097000c004804d01e50126060802480673a4c0044025800a012a010c0dd1e1d003601b83ae8013006401f80410012027400880250046011c07c800d0b9a02341058058801b19f401a80490042143c18940098012000c3238032801300240068645006700440234009860e14ac5988997107a00240388033015e016c02e829080b7008c598809300ee031404b8075025601f40db805a80671624060864104f2484c027835b02060ff401940af81d6193474740758dc61b7c00d8015163e04ac0464033817201d4057803280ab01540738cee821b176401e8e711bba14c4736410b8aaa2de2084c0d50461041e06080748207030424341018182476a07cc0f9004902fe0688d1280133cb400440b9817202fc03a40b186e2461c05e800500ea02c409d80bf026502862bc80a103b503e6011812b004103de35081ea81e70354024400b81e603d40058a0c81eb003c50440f3801e035c06a8b8e81df001427940ed81da002c06b89d281db275406a8afc81d7155401a40e9818204a2022c4270089039e215804481c710cc02240e18876011206cc4430089035e304804481ab183c02240d3887a0112068c4450089031620380448187145402240758a8a01d2060c47f00e902fe2408074817b062403a40b989a601d2057c4d500e902ae35b8efe8153092c95640a783060112050c6e30ef502762a78020813738043678e0c811f08d4022401786de0ac400b808e81330dbc0a1408d83be0232001c0031729025e001810a812b000c0ab409380062e62045c00308350206001827680ef000c2fd406f800614ca032c0032155016e0018af680b3000c4954053800624fa024c0031425011e0018a74807f000c597403580062dfa012c00316d1008e0018ad08043000c4d7401b8006298200ac003133100360018b9a80171804022400987d2006a002c4cd00e9000e020801500161624124800b0012000c0058009053a02640228611002a002c04d8005156a210c3d788410ff620e43ee8521046e484c00480d302061624830858307a21b0c0068a430a562c747488e79030e0d4403788e31e064a146e582e105ba072c24b821b024d004e07a805a8017002c02c80088017002c0128013017a00844d38b5f0bda05fa010d26f0011004e01280528017002c00a80090026012401a4013800a0054004800b02a602643618a83159608bc003829d06a1002e0128ac88013009400580091591003634284e100ea12ec011400b801228a40048095000a002c55a88430f5e026403e8955085a2a4a005c009000a026401280bd0c0e0254561400980160024012840a80170024005802514d9002e004821f009a1b0c00286290c26009404c820b001a142c2ad8e368013005400480990416025405788390f1e0c54090830f0d061fbc18290dd0b12484c002800d001601d4022802121d20fe427c90f100ee082493b8691008e47fc7d68faf0026127c42540218132082c05788390f1e0c3c33b8315017a0084095879d1639008604c820b015e20e43c7830f05fa0bfc33b8681062a210c3d7883f101e1da43ee80bd000a25e4110888113260b7c77a8f99025a1a140f0914904c60b040ee83d3035e10a424c85ca8013008403e80088043028400a8589000a092455a88410ff600fc1fc8021012500fe361863301850016032803f0009019618280150172005435f80810b1e019401f808b0b1e195427e8ce70cd201f426b87270872123a045c0150d7e163c972808100ca134432a86691d26040439392608103035c00a403f802a163c61086151ba200fc06b8fac802b022c00a8081053a002600480951dd60922045c081132e022c00ac09d012e0204053883d002a) (q (ReplayFast.packedGroup 6 0xb40098b0100020b7c00480831632269a009c001001a00b400580030012020c04f80a500ee04ac88b400d805a003c001800b001229b4046805716024834117863b0f1a17f406b87ed0f32036c0558b730d260de401840038006001e0208006800700b400580030256003402089688007002c007800d041e0804009820f0dbe191c3218003062a1e543cb87e3003200b457c4019802a12f40e984e305f2143406980af0d1e2c1c51d87350191004e1078090801b002c00785790c06083c01780a3097a1304261822f041e180c35b82fb0af20f6c26e910910f217e43c680610ece1e6c406825f0156242c19081f304d616740788f5f038e07c425186708017003c0258011001600b403d400b815a036406a800b0036143407991d10026000411b8acf0c86003450d40138002006c014823701aa03cc56780bb006e447403a400b800203cc567820d0136035411b88c0800f0004022400580022de411091168007035402c40018006000405680048003001c005803b000213ca005c04d0006002400980110015004e001856e801700ec0058057043e0192003c0030d22001601d80b68007009c002801d0002000c06384f8800b00ac06c8027001200b401585fd0036004402f821f08ea001c0118005004a01e411f802100aa004c04e8019003e17941cc803300d6016a019c1211412017404980a10131009607480248047087c013801b0c9a015c011855502162dcc03b802d001e2be41998a62800f11d401380090022087c00d805f005a03bc27c80070c9a015c011855502da09b401a80cb199e01a44cd40038076000411d84f900064a1a018c06f0a0d005e00b898e805f02d4906400182c60002016c0bd000100ae05880008053059c0004027812e000200fce1d01ce03aa00ec001007611743dc4007800200ec27984f9017a448c31a81f502d90006023801f0172173c013800702a200ac00e84a90b32122c00080e2803b0074014402b800e007401381510ac600a6003801f017203dc02a8029007a1c12014c56b1ce1009e00f80b9003a029c003801f0172007407b803b015e05ac029804f0356007c05c801d02d6122c1e080090481007600f803b0172001c057815f10d20c141a1834123e600c4247800903f1001e00f80b9008e007400f803502be056c01d8029001e001c02480870055001e0078047003a007c01a80072246056c0af803b00520024326802d035a00ac6d28033004d00b60218485021900a620f8421005e037c0aa401d8082007c01d8009046e011c014801d001e009c0168045802e264a016c02d222e2de406b805916e500b65658ab9159208bc35b80c510f60ab42ce402781da009a00ec029008e048400e800f0057001c015807d150604ac4b4402b845e00e200ec247048a033400e91fc805302e400f402780fa003c5418b01086a016200fc0710052007c00d80c101ce009c2af807f047e159c738402781ce009c0608e67005a00aa014c01b0052030200fc01b001201c40608095015e007c72e86690b1a073473784950052019c0228e690abe014400180dd0446380c732844100e5007e0608071005203fc97480851cd2007c02284628053018c014807f017e39ba031c063004e034468840639cd2038468b402d81ce399c25685671cd500a6073803d1a2d004e00980d101ce347a009cd21007a3a12001c1e50062033406780e5011e03fc07d8009003619b420e806301ba091c044816302ba00a40fc80f9000615cc0094029811e007400d80ff0112058c03180dd006203ec065802d005203bc34e8fc1091619a414a86308113006c04780ff019a018c123800901f60254349868f091619a414a82050022087a031c0af017a0252009c0131afa355c6e380fd1b89004e03180891c7e36746b880131ca5022618e80891aea1cbc6d74089863a0b040de8045092a040410e817b045a022479f80c51af202a46d040038166000c6fd8d911b7a37bc24a82b7038e041418e81748167009c07380c31c0e37e46dd8ded016602241258de4820336ac7438e611c1235cc07ec067002712540cd801281f303e474280451d0503e601380e71d01023e00d808f0196006c06785630062107407c856b00ab17f402a80d1007a000a07cc0f91a5a039c69840f981a200f4747405b80b60e6a029c13d00a60c6a04dc0ad01b1000e04d800280ab015400140f7a446000a00cc019031901ee00c807a81eb076400140f381fa000a064c019019103ae2dc800281c700648db40dd8032297a06dcb2b00050366785800281a73bdc00140c18db2000a05ec34d000502e62948002816f1b4400140b18d9a000a057c6bd000502b635d8002814b00644b9409f80322b6204ec01905ed026600c89de812f1b3c00140958daa000a049c0191365023600c8b2681170294001403f8b4200fa044c5b3206d020e00b898a8103005c490407d802e256a03cc019015901de00c8b1e80eb005c4a440719dfa000a032ce3519fe038c717403b8a4e000a007c06513ee0044007892d00761b74038403b8006003c496806513ee00ec002916280e302c405b403b8006003c496806513ee458c348800300ca27dc859800300ca27dc29389ff0aaa19342a38011137a273c0618e77069a276c17d803b01e9003e001801100ca27dc4ff852700e2048407784f30c9a15543488699001e) (ReplayFast.packedGroup 3 0x2000c002802d017203d45814005800200540458003000e002c020800480030024020800d134e00b4000800d0106002c09585510006003c58088dd0f2a1f8c27184bd16e5003e286801b171d00360068001000600b401c400d800203cc0058237001a005c30f864302120202006c001046e006c28680f3001600dc006800f002224a4095803f00d900460008037046e006c286800b0db6190c036872b1209003e00082370176002c494860505f600b44eb400d800200dc11b80d503720f5c4d640038022003c001800914da000c00680090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31821 : (runProg 6 (evenMask 217) (s31821,get4 s31821 0) p31821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h48 h63 h64 h76 h80 h84 h90 h93 h102 h104 h107 h110 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31821 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,Z6162,Z1762,Z1762⟩,⟨Z2669,(R (R Z7446 u28 28) u80 80),Z2669,Z2669⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4117 u63 63) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1079,(R Z5325 u90 90),Z1079,Z1079⟩,⟨Z1914,Z6490,Z1914,Z1914⟩,⟨(R u57 Z2946 57),Z7769,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4647 u63 63) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u57 Z1250 57),(R (R Z5498 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,(R Z6808 u28 28),Z2204,Z2204⟩,Z3331⟩,⟨⟨Z626,Z4998,Z626,Z626⟩,⟨(R (R Z1577 u29 29) u63 63),Z5824,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R u57 Z2522 57),Z7055,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R Z5202 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1816 u107 107),Z6250,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2703 120),(R Z7522 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z287,Z4214,Z287,Z287⟩,⟨Z1114,(R (R Z5373 u90 90) u107 107),Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z6614,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z440,(R Z4911 u84 84),Z440,Z440⟩,⟨(R Z1365 u28 28),Z5630,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2259 48),Z6852,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3384⟩,⟨⟨(R Z675 u30 30),(R (R Z5035 u63 63) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5959,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2573,Z7124,Z2573,Z2573⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),Z5241,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1834,(R Z6346 u80 80),Z1834,Z1834⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7588 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4298 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2091 57),Z6715,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z506,(R (R Z4936 u63 63) u127 127),Z506,Z506⟩,⟨Z1390,Z5696,Z1390,Z1390⟩,⟨(R (R Z2344 u110 110) u125 125),Z6889,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3445⟩,⟨⟨(R u7 Z716 7),(R (R Z5075 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z6022,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2616,(R Z7217 u28 28),Z2616,Z2616⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3959,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z994 u28 28),(R Z5283 u107 107),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1865 u104 104),Z6406,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2877 u127 127),Z7708,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4498,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1199,Z5449,Z1199,Z1199⟩,⟨Z2157,(R Z6779 u80 80),Z2157,Z2157⟩,(R u62 Z3182 62)⟩,⟨⟨(R u76 Z582 76),Z4960,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u93 Z1490 93),Z5781,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6928,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3503⟩,⟨⟨(R u48 Z778 48),(R Z5125 u84 84),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u102 Z1739 102),Z6098,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2649,Z7380,Z2649,Z2649⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3783,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z873,(R (R (R Z5182 u63 63) u84 84) u127 127),Z873,Z873⟩,⟨Z1782,Z6182,Z1782,Z1782⟩,⟨Z2676,(R Z7464 u80 80),Z2676,Z2676⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4126 u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1092,(R (R Z5343 u90 90) u107 107),Z1092,Z1092⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6518,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2951 121),Z7800,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4691 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1277 121),(R (R Z5508 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z6828,Z2212,Z2212⟩,Z3352⟩,⟨⟨(R u93 Z635 93),Z5013,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1581 93),(R (R Z5834 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2538 121),(R Z7068 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R (R Z5207 u63 63) u90 90) u127 127),Z917,Z917⟩,⟨Z1822,Z6278,Z1822,Z1822⟩,⟨(R Z2716 u84 84),(R Z7530 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u102 Z292 102),Z4239,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1125 u118 118),(R Z5378 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),Z6639,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z457,(R Z4917 u84 84),Z457,Z457⟩,⟨Z1373,(R (R Z5646 u63 63) u127 127),Z1373,Z1373⟩,⟨(R u76 Z2288 76),Z6861,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3390⟩,⟨⟨Z683,Z5047,Z683,Z683⟩,⟨(R (R Z1655 u80 80) u128 128),Z5974,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2582,Z7145,Z2582,Z2582⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R (R Z5246 u63 63) u127 127),Z969,Z969⟩,⟨Z1838,(R Z6362 u28 28),Z1838,Z1838⟩,⟨Z2825,(R Z7593 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),(R Z6721 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R Z518 u12 12),(R Z4942 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1426 76),(R (R Z5704 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2354 62),Z6893,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3452⟩,⟨⟨(R u7 Z723 7),(R (R Z5080 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z6038,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z7275,Z2632,Z2632⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4055,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1044 u29 29),Z5299,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1870 u104 104),Z6422,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z7744 u28 28),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4512 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1207 u56 56),(R Z5464 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2164,(R (R Z6783 u28 28) u80 80),Z2164,Z2164⟩,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z592 76),(R (R Z4965 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5788 u63 63) u127 127),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u48 Z2461 48),(R Z6939 u80 80),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3512⟩,⟨⟨(R u1 Z817 1),(R Z5136 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1744 102),Z6115,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2656,(R Z7412 u80 80),Z2656,Z2656⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3795,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,(R (R (R Z5189 u63 63) u84 84) u127 127),Z882,Z882⟩,⟨Z1790,Z6202,Z1790,Z1790⟩,⟨Z2686,(R Z7472 u80 80),Z2686,Z2686⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4154 u84 84) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5350 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,(R Z6542 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z7828,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4718 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5597 u63 63) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2244,(R Z6840 u28 28),Z2244,Z2244⟩,Z3359⟩,⟨⟨Z647,Z5019,Z647,Z647⟩,⟨(R u93 Z1590 93),Z5858,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2547 121),(R Z7078 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,(R Z5213 u107 107),Z935,Z935⟩,⟨Z1826,(R Z6302 u80 80),Z1826,Z1826⟩,⟨Z2741,Z7551,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z304 7),(R Z4253 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R (R Z5384 u90 90) u107 107),Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z6658,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z470 76),Z4922,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1377,(R Z5663 u107 107),Z1377,Z1377⟩,⟨Z2310,Z6878,Z2310,Z2310⟩,Z3422⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5058 u84 84),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1659,Z5986,Z1659,Z1659⟩,⟨Z2589,Z7155,Z2589,Z2589⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z976,(R (R Z5257 u63 63) u127 127),Z976,Z976⟩,⟨Z1848,Z6374,Z1848,Z1848⟩,⟨(R (R Z2850 u56 56) u63 63),Z7605,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4431,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z6738 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3118 u128 128)⟩,⟨⟨(R u76 Z525 76),(R Z4947 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5759 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2367 62),Z6898,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3471⟩,⟨⟨(R u71 Z746 71),(R Z5092 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z6054,Z1712,Z1712⟩,⟨Z2640,(R (R Z7297 u28 28) u80 80),Z2640,Z2640⟩,Z3689⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,⟨(R u93 Z1054 93),Z5308,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1895 u38 38),Z6450,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2938 57),(R Z7751 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4582,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1223 120),Z5471,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2183 u110 110),(R Z6787 u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3321⟩,⟨⟨(R u76 Z596 76),Z4983,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5805 u107 107),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6967,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,Z3521⟩,⟨⟨Z833,(R Z5152 u84 84),Z833,Z833⟩,⟨(R u102 Z1751 102),(R Z6130 u28 28),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2660,(R Z7421 u80 80),Z2660,Z2660⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R Z5196 u90 90),Z897,Z897⟩,⟨Z1803,Z6230,Z1803,Z1803⟩,⟨Z2695,(R Z7502 u28 28),Z2695,Z2695⟩⟩,⟨⟨Z268,(R Z4190 u90 90),Z268,Z268⟩,⟨Z1105,(R Z5355 u90 90),Z1105,Z1105⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6562 u28 28),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z428 65),(R Z4904 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1353,Z5613,Z1353,Z1353⟩,⟨Z2250,(R Z6845 u28 28),Z2250,Z2250⟩,Z3376⟩,⟨⟨Z657,(R Z5027 u107 107),Z657,Z657⟩,⟨Z1614,(R (R Z5868 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2556,(R Z7097 u28 28),Z2556,Z2556⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z942,Z5220,Z942,Z942⟩,⟨(R u40 Z1830 40),(R Z6322 u80 80),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2761,(R Z7568 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z309 7),(R Z4274 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u40 (R Z2053 u38 38) 40) u56 56),Z6698,(R (R u40 (R Z2053 u38 38) 40) u56 56),(R (R u40 (R Z2053 u38 38) 40) u56 56)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z481 76),Z4929,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1386,(R Z5678 u107 107),Z1386,Z1386⟩,⟨Z2332,Z6885,Z2332,Z2332⟩,Z3428⟩,⟨⟨(R u7 Z707 7),(R Z5069 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1669 1),Z6002,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2610,(R (R Z7192 u28 28) u80 80),Z2610,Z2610⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3899,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z983,Z5275,Z983,Z983⟩,⟨Z1858,Z6390,Z1858,Z1858⟩,⟨(R u120 Z2855 120),Z7627,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4466 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),Z5437,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R Z6754 u28 28),Z2136,Z2136⟩,(R Z3123 u128 128)⟩,⟨⟨(R u76 Z575 76),Z4954,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u93 Z1479 93),Z5774,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u48 Z2408 48),Z6918,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3489⟩,⟨⟨(R Z754 u80 80),(R Z5100 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1726,Z6074,Z1726,Z1726⟩,⟨Z2645,(R Z7322 u28 28),Z2645,Z2645⟩,Z3703⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4106,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1067 93),(R Z5317 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u102 Z1900 102),Z6470,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2942 57),(R Z7764 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1235,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1235,Z1235⟩,⟨(R Z2188 u110 110),(R Z6796 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3325⟩,⟨⟨Z606,(R (R Z4990 u63 63) u127 127),Z606,Z606⟩,⟨Z1553,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z7039,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3527⟩,⟨⟨(R u65 Z847 65),(R (R Z5159 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1755 102),Z6146,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2664,(R Z7437 u80 80),Z2664,Z2664⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5178 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z6166,Z1765,Z1765⟩,⟨Z2670,(R (R Z7449 u28 28) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4118 u63 63) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1082,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1082,Z1082⟩,⟨Z1923,Z6502,Z1923,Z1923⟩,⟨(R u57 Z2947 57),Z7772,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,(R (R Z4648 u63 63) u127 127),Z387,Z387⟩,⟨(R Z1256 u29 29),(R (R Z5502 u63 63) u127 127),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2207,Z6811,Z2207,Z2207⟩,Z3333⟩,⟨⟨(R u93 Z628 93),Z5000,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1578 u63 63),Z5826,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2524 57),(R Z7058 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5203 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),(R Z6254 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2704 120),(R Z7524 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u102 Z288 102),Z4215,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1116,(R Z5374 u90 90),Z1116,Z1116⟩,⟨(R u7 Z1996 7),Z6622,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z446,(R (R Z4912 u84 84) u107 107),Z446,Z446⟩,⟨Z1369,(R (R Z5631 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2282,Z6856,Z2282,Z2282⟩,Z3385⟩,⟨⟨(R Z676 u30 30),Z5043,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1633,Z5962,Z1633,Z1633⟩,⟨Z2576,(R Z7130 u28 28),Z2576,Z2576⟩,Z3612⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),Z5242,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1835 40),Z6350,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u62 Z2777 62),(R Z7589 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4306 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5403 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),(R Z6716 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3071⟩,⟨⟨(R Z514 u12 12),(R Z4937 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1391,(R (R Z5697 u63 63) u127 127),Z1391,Z1391⟩,⟨(R (R Z2345 u110 110) u125 125),Z6890,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3446⟩,⟨⟨(R u7 Z719 7),(R (R Z5076 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z6026,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,Z7223,Z2619,Z2619⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4050 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z996 u28 28),(R (R (R Z5284 u63 63) u107 107) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1866 u104 104),(R Z6409 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2911 120),Z7715,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4506,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1203,Z5450,Z1203,Z1203⟩,⟨Z2159,(R Z6780 u80 80),Z2159,Z2159⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z586 76),Z4961,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5782 u63 63) u127 127),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z6932 u80 80),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3505⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1740,(R Z6110 u80 80),Z1740,Z1740⟩,⟨Z2651,(R (R Z7401 u28 28) u80 80),Z2651,Z2651⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3784,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z875,(R Z5185 u84 84),Z875,Z875⟩,⟨Z1787,Z6186,Z1787,Z1787⟩,⟨Z2680,(R Z7465 u80 80),Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4131 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1095,(R Z5344 u90 90),Z1095,Z1095⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z6522,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2952 121),Z7812,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4706 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5588,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2213,(R Z6829 u28 28),Z2213,Z2213⟩,Z3353⟩,⟨⟨(R u93 Z637 93),Z5015,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1582 93),(R (R Z5837 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2541 121),(R Z7069 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,Z5209,Z922,Z922⟩,⟨(R u40 Z1823 40),Z6286,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2719,Z7548,Z2719,Z2719⟩⟩,⟨⟨(R u102 Z293 102),Z4246,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1126 u118 118),(R Z5380 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2019 71),Z6642,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z459,(R Z4919 u84 84),Z459,Z459⟩,⟨Z1374,Z5648,Z1374,Z1374⟩,⟨(R (R Z2289 u107 107) u112 112),Z6865,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3413⟩,⟨⟨Z695,(R (R Z5050 u63 63) u127 127),Z695,Z695⟩,⟨(R (R Z1656 u80 80) u128 128),Z5975,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2584,Z7148,Z2584,Z2584⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,Z5248,Z971,Z971⟩,⟨Z1842,(R Z6363 u28 28),Z1842,Z1842⟩,⟨Z2837,(R Z7594 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z320 71),Z4322,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2105,Z6722,Z2105,Z2105⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z519,(R (R Z4943 u90 90) u107 107),Z519,Z519⟩,⟨Z1427,(R (R Z5707 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u62 Z2358 62),Z6894,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3454⟩,⟨⟨(R u7 Z725 7),(R (R Z5083 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R Z6042 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,Z7288,Z2634,Z2634⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4058 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,Z5301,Z1046,Z1046⟩,⟨Z1871,Z6434,Z1871,Z1871⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z7745 u28 28),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4554 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1212 120),Z5467,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2166,(R Z6784 u80 80),Z2166,Z2166⟩,Z3317⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4979,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5795 u63 63) u107 107) u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u48 (R u40 Z2463 40) 48),(R Z6942 u80 80),(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,Z3515⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z6118,Z1746,Z1746⟩,⟨Z2657,(R (R Z7413 u28 28) u80 80),Z2657,Z2657⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3799,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z883,(R (R (R Z5192 u63 63) u84 84) u127 127),Z883,Z883⟩,⟨Z1791,Z6206,Z1791,Z1791⟩,⟨(R Z2689 u56 56),(R Z7491 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6546 u28 28),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z2957 121),Z7830,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4719 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1312 u28 28),(R Z5608 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2245,(R Z6841 u28 28),Z2245,Z2245⟩,Z3372⟩,⟨⟨Z652,(R (R Z5020 u63 63) u127 127),Z652,Z652⟩,⟨(R u93 Z1591 93),(R (R Z5859 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2548 121),(R Z7079 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z938,Z5216,Z938,Z938⟩,⟨Z1827,(R (R Z6310 u28 28) u80 80),Z1827,Z1827⟩,⟨Z2744,Z7561,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z305 7),(R Z4255 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R Z5385 u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2024 u104 104),Z6690,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u57 Z3022 57)⟩,⟨⟨Z473,Z4924,Z473,Z473⟩,⟨Z1381,Z5667,Z1381,Z1381⟩,⟨Z2316,Z6879,Z2316,Z2316⟩,Z3424⟩,⟨⟨(R Z703 u110 110),(R Z5060 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1663 1),(R Z5990 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z7156,Z2602,Z2602⟩,Z3627⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z977,Z5269,Z977,Z977⟩,⟨Z1852,Z6375,Z1852,Z1852⟩,⟨(R Z2851 u63 63),Z7614,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4434 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),Z5431,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6740,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3119 u128 128)⟩,⟨⟨Z531,(R Z4950 u90 90),Z531,Z531⟩,⟨(R u93 Z1475 93),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2401,Z6899,Z2401,Z2401⟩,Z3472⟩,⟨⟨(R u71 Z748 71),(R Z5096 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1714,(R Z6062 u28 28),Z1714,Z1714⟩,⟨Z2642,(R Z7300 u80 80),Z2642,Z2642⟩,Z3690⟩⟩,⟨⟨⟨Z157,(R Z4086 u107 107),Z157,Z157⟩,⟨Z1056,(R (R Z5309 u63 63) u127 127),Z1056,Z1056⟩,⟨Z1897,(R Z6454 u28 28),Z1897,Z1897⟩,⟨(R u57 Z2939 57),(R Z7752 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4584,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u120 Z1224 120),(R (R Z5472 u63 63) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2185 u110 110),(R Z6789 u80 80),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3322⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4985,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u126 Z1541 126),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u48 (R u40 Z2472 40) 48),Z7012,(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,Z3522⟩,⟨⟨(R u65 Z840 65),(R Z5153 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,Z6134,Z1752,Z1752⟩,⟨Z2661,(R (R Z7424 u28 28) u80 80),Z2661,Z2661⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R Z5198 u90 90),Z909,Z909⟩,⟨(R Z1813 u107 107),(R Z6234 u80 80),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2697 120),(R Z7512 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4191 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1108,(R Z5357 u90 90),Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R Z6566 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z430 65),(R (R Z4905 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1355,Z5615,Z1355,Z1355⟩,⟨(R u48 Z2253 48),(R Z6846 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3378⟩,⟨⟨Z663,(R (R (R Z5028 u63 63) u107 107) u127 127),Z663,Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5871 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z7100,Z2560,Z2560⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R (R Z5221 u63 63) u127 127),Z943,Z943⟩,⟨(R u40 Z1831 40),(R Z6334 u80 80),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7578 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4278 u90 90) u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),(R Z5391 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z6702,Z2083,Z2083⟩,(R u121 Z3046 121)⟩,⟨⟨Z484,Z4931,Z484,Z484⟩,⟨Z1387,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1387,Z1387⟩,⟨Z2334,(R Z6886 u80 80),Z2334,Z2334⟩,Z3430⟩,⟨⟨(R u7 Z710 7),(R Z5071 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z6006,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u118 118),(R Z7195 u80 80),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3903 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z986,(R (R Z5276 u63 63) u127 127),Z986,Z986⟩,⟨Z1859,Z6394,Z1859,Z1859⟩,⟨(R u120 Z2857 120),Z7669,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4467 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,Z5441,Z1182,Z1182⟩,⟨Z2141,Z6757,Z2141,Z2141⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u76 Z576 76),Z4956,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u93 Z1481 93),Z5775,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6919,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3498⟩,⟨⟨Z761,(R (R (R Z5101 u63 63) u84 84) u127 127),Z761,Z761⟩,⟨Z1732,Z6086,Z1732,Z1732⟩,⟨Z2646,Z7329,Z2646,Z2646⟩,Z3707⟩⟩,⟨⟨⟨Z164,Z4107,Z164,Z164⟩,⟨Z1072,(R (R Z5318 u90 90) u107 107),Z1072,Z1072⟩,⟨(R u102 Z1902 102),Z6478,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2943 57),(R Z7765 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R (R Z5487 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z6799,Z2194,Z2194⟩,Z3326⟩,⟨⟨(R Z620 u29 29),Z4992,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1558,(R Z5812 u107 107),Z1558,Z1558⟩,⟨(R u57 Z2512 57),Z7046,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3530⟩,⟨⟨(R u65 Z849 65),(R (R Z5160 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1756 102),Z6154,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2665,(R Z7440 u80 80),Z2665,Z2665⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z5179 u84 84),Z859,Z859⟩,⟨Z1767,(R Z6174 u80 80),Z1767,Z1767⟩,⟨Z2674,(R Z7454 u80 80),Z2674,Z2674⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4119 u63 63) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1088,(R Z5340 u90 90),Z1088,Z1088⟩,⟨(R u102 Z1957 102),Z6506,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2948 57),Z7778,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4686,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5504,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2209,Z6814,Z2209,Z2209⟩,Z3337⟩,⟨⟨Z629,(R (R Z5001 u63 63) u127 127),Z629,Z629⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5827 u63 63) u127 127),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u57 Z2525 57),Z7061,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),(R Z5204 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1818,Z6262,Z1818,Z1818⟩,⟨Z2706,(R Z7527 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u102 Z289 102),(R Z4219 u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1119,(R Z5376 u90 90),Z1119,Z1119⟩,⟨(R u7 Z1997 7),Z6637,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z447,(R Z4915 u84 84),Z447,Z447⟩,⟨Z1370,Z5639,Z1370,Z1370⟩,⟨(R u76 Z2283 76),Z6859,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3386⟩,⟨⟨(R Z677 u30 30),Z5045,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1637,Z5966,Z1637,Z1637⟩,⟨Z2579,(R Z7134 u28 28),Z2579,Z2579⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),Z5243,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1836 40),Z6354,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u62 Z2781 62),(R Z7590 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4308 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5404 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z6718,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3092 u64 64)⟩,⟨⟨(R Z515 u12 12),(R Z4939 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1392,Z5700,Z1392,Z1392⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6891 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3447⟩,⟨⟨(R u7 Z720 7),(R (R Z5078 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z6030,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z7244,Z2620,Z2620⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4053,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z5286,Z1023,Z1023⟩,⟨(R Z1867 u104 104),(R Z6410 u28 28),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z7737 u28 28),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨Z334,(R (R Z4509 u63 63) u127 127),Z334,Z334⟩,⟨(R Z1205 u56 56),Z5452,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2161,(R Z6781 u80 80),Z2161,Z2161⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u76 Z587 76),Z4962,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5784,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6933 u80 80),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3506⟩,⟨⟨Z811,(R Z5132 u84 84),Z811,Z811⟩,⟨Z1741,(R Z6111 u80 80),Z1741,Z1741⟩,⟨Z2652,(R Z7404 u80 80),Z2652,Z2652⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3786,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,(R (R (R Z5186 u63 63) u84 84) u127 127),Z877,Z877⟩,⟨Z1788,(R Z6194 u28 28),Z1788,Z1788⟩,⟨Z2681,(R Z7470 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5346 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z6534 u28 28),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z2953 121),Z7813,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4707 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5589 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2242,Z6832,Z2242,Z2242⟩,Z3355⟩,⟨⟨(R u93 Z641 93),Z5016,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1584,Z5855,Z1584,Z1584⟩,⟨(R u121 Z2542 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z5210,Z924,Z924⟩,⟨(R u40 Z1824 40),(R Z6294 u80 80),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2735,Z7549,Z2735,Z2735⟩⟩,⟨⟨Z294,(R (R Z4249 u63 63) u127 127),Z294,Z294⟩,⟨(R Z1127 u118 118),(R (R (R Z5381 u63 63) u90 90) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2021 71),Z6646,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3018⟩,⟨⟨Z460,(R (R (R Z4920 u63 63) u84 84) u127 127),Z460,Z460⟩,⟨Z1375,(R (R Z5649 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2295,Z6866,Z2295,Z2295⟩,Z3415⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5053 u63 63) u127 127),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5978,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2585,Z7152,Z2585,Z2585⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,Z5254,Z973,Z973⟩,⟨Z1846,Z6366,Z1846,Z1846⟩,⟨(R Z2848 u56 56),(R Z7595 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4366 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5413 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z6732,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3106⟩,⟨⟨(R u76 Z520 76),(R Z4944 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u76 Z1430 76),(R Z5755 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6895,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3456⟩,⟨⟨(R u71 Z742 71),(R (R Z5086 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z6046,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,(R Z7293 u80 80),Z2635,Z2635⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4062,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u29 29),(R (R Z5302 u63 63) u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1893 u38 38),Z6438,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z7748 u28 28),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4566,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u120 Z1217 120),Z5468,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2171,(R Z6785 u80 80),Z2171,Z2171⟩,Z3318⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4981,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5802 u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6949 u28 28),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3517⟩,⟨⟨(R u1 Z825 1),(R (R Z5148 u84 84) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1749 102),Z6122,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2658,(R Z7416 u80 80),Z2658,Z2658⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z884,(R Z5193 u90 90),Z884,Z884⟩,⟨Z1794,Z6218,Z1794,Z1794⟩,⟨(R u120 Z2693 120),Z7494,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R Z5353 u90 90),Z1103,Z1103⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z6554 u28 28),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 Z2961 121),Z7849,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4730 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5611,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u48 Z2247 48),(R Z6842 u28 28),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3373⟩,⟨⟨Z653,(R Z5023 u107 107),Z653,Z653⟩,⟨(R Z1604 u127 127),(R (R Z5862 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2550 121),Z7088,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3569⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z940,Z5217,Z940,Z940⟩,⟨Z1828,(R Z6314 u80 80),Z1828,Z1828⟩,⟨Z2757,Z7562,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z306 7),(R Z4262 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R (R Z5386 u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6694,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z477 76),Z4925,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1384,Z5670,Z1384,Z1384⟩,⟨Z2318,Z6881,Z2318,Z2318⟩,Z3425⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5061 u84 84),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u1 Z1666 1),Z5994,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u118 118),Z7157,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z980,Z5271,Z980,Z980⟩,⟨Z1853,Z6378,Z1853,Z1853⟩,⟨(R u120 Z2852 120),Z7615,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4446,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),Z5433,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z6741,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3120 u128 128)⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1476 93),Z5762,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u48 Z2402 48),Z6900,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3477⟩,⟨⟨(R u71 Z749 71),(R Z5097 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1715,Z6066,Z1715,Z1715⟩,⟨Z2643,(R Z7303 u80 80),Z2643,Z2643⟩,Z3691⟩⟩,⟨⟨⟨Z160,Z4098,Z160,Z160⟩,⟨(R u93 Z1058 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z1898 102),Z6462,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u57 Z2940 57),(R Z7753 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4586 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1228 120),(R Z5475 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2186,(R Z6790 u80 80),Z2186,Z2186⟩,Z3323⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4986,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u126 Z1542 126),(R Z5807 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R u48 Z2477 48) u64 64),Z7018,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3524⟩,⟨⟨(R u65 Z843 65),(R Z5155 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1753,Z6138,Z1753,Z1753⟩,⟨Z2662,(R Z7427 u80 80),Z2662,Z2662⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3809,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5199 u90 90) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1814,Z6238,Z1814,Z1814⟩,⟨(R u120 Z2698 120),Z7515,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R Z270 u38 38),Z4195,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1110,(R Z5358 u90 90),Z1110,Z1110⟩,⟨(R u7 Z1992 7),Z6586,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2965⟩,⟨⟨(R u65 Z431 65),(R Z4906 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R (R Z5616 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u48 Z2254 48),(R Z6847 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3380⟩,⟨⟨Z665,Z5030,Z665,Z665⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5954,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2567,Z7103,Z2567,Z2567⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z5235,Z958,Z958⟩,⟨Z1832,(R Z6338 u80 80),Z1832,Z1832⟩,⟨(R (R Z2767 u118 118) u125 125),Z7581,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4290 u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),(R Z5393 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),Z6713,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z491 u90 90),Z4933,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1388,(R (R Z5686 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2336,Z6887,Z2336,Z2336⟩,Z3441⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1680,Z6014,Z1680,Z1680⟩,⟨(R Z2612 u118 118),(R Z7198 u80 80),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3939 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,(R Z5279 u107 107),Z989,Z989⟩,⟨Z1860,Z6398,Z1860,Z1860⟩,⟨(R u120 Z2858 120),(R Z7693 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4478 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1187,Z5444,Z1187,Z1187⟩,⟨Z2145,(R Z6764 u80 80),Z2145,Z2145⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u76 Z580 76),(R Z4957 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u93 Z1484 93),Z5777,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6922 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3500⟩,⟨⟨(R u48 Z768 48),(R Z5121 u84 84),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R Z1734 u38 38),Z6090,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2647,(R Z7355 u28 28),Z2647,Z2647⟩,Z3708⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4114,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1076,(R Z5321 u90 90),Z1076,Z1076⟩,⟨(R u102 Z1903 102),Z6482,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2944 57),(R Z7766 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4645 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1244 57),Z5494,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2196,Z6802,Z2196,Z2196⟩,Z3327⟩,⟨⟨Z621,Z4994,Z621,Z621⟩,⟨Z1559,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1559,Z1559⟩,⟨(R u57 Z2515 57),Z7049,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3531⟩,⟨⟨(R u65 Z851 65),(R (R Z5163 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1757 102),Z6158,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2666,(R Z7442 u80 80),Z2666,Z2666⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3782,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z5181 u84 84),Z864,Z864⟩,⟨Z1773,Z6178,Z1773,Z1773⟩,⟨Z2675,(R Z7461 u80 80),Z2675,Z2675⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1089,(R Z5342 u90 90),Z1089,Z1089⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z6510,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2949 121),Z7799,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4690 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R Z5505 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,Z6815,Z2210,Z2210⟩,Z3351⟩,⟨⟨(R u93 Z631 93),(R Z5012 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1580 93),(R (R Z5831 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2535 121),Z7064,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5206 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z1819 40),Z6266,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u120 Z2709 120),(R Z7529 u28 28),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u102 Z291 102),Z4231,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1124 u118 118),(R Z5377 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2016 71),Z6638,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z450,(R Z4916 u84 84),Z450,Z450⟩,⟨Z1372,(R (R Z5642 u63 63) u127 127),Z1372,Z1372⟩,⟨(R u76 Z2284 76),Z6860,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3388⟩,⟨⟨(R Z678 u30 30),(R (R Z5046 u63 63) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1643,(R Z5970 u80 80),Z1643,Z1643⟩,⟨Z2581,Z7138,Z2581,Z2581⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z968 u84 84),Z5245,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u40 Z1837 40),Z6358,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u62 Z2790 62),(R Z7591 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5406 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2097 57),Z6719,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R Z517 u12 12),(R Z4940 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1393,(R (R Z5701 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6892,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3449⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z6034,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z7274,Z2623,Z2623⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4054,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1030,(R (R Z5291 u63 63) u127 127),Z1030,Z1030⟩,⟨(R Z1869 u104 104),(R Z6411 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7741 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4510 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1206 u56 56),(R (R Z5453 u63 63) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2162,(R Z6782 u80 80),Z2162,Z2162⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z588 76),Z4964,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5785 u63 63) u127 127),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u48 (R u40 Z2459 40) 48),(R (R Z6936 u28 28) u80 80),(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,Z3509⟩,⟨⟨(R u1 Z814 1),(R Z5133 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1743 102),Z6114,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2655,(R Z7409 u80 80),Z2655,Z2655⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z879,(R Z5188 u84 84),Z879,Z879⟩,⟨Z1789,Z6198,Z1789,Z1789⟩,⟨Z2682,(R Z7471 u80 80),Z2682,Z2682⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1100 u30 30),(R Z5347 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z6538 u28 28),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2955 121),Z7827,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4717 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5590,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u48 Z2243 48),Z6835,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3357⟩,⟨⟨(R u93 Z644 93),Z5017,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1585,(R (R Z5856 u63 63) u127 127),Z1585,Z1585⟩,⟨(R u121 Z2544 121),(R Z7075 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z5212,Z926,Z926⟩,⟨(R u40 Z1825 40),(R Z6298 u80 80),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2740,Z7550,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4251 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1128 u118 118),(R (R Z5382 u90 90) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2022 71),Z6650,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z462 u12 12),(R Z4921 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1376,(R (R Z5652 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2300,Z6867,Z2300,Z2300⟩,Z3417⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5056 u63 63) u127 127),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5982,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2586,Z7154,Z2586,Z2586⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z974,Z5256,Z974,Z974⟩,⟨Z1847,Z6370,Z1847,Z1847⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7596 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4430,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z6733 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3117⟩,⟨⟨(R u76 Z522 76),(R Z4946 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1439 76),(R Z5757 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6897,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3458⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z6050,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2637,(R Z7294 u80 80),Z2637,Z2637⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4064,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1051 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1894 u38 38),Z6446,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2935 57),(R Z7750 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4567,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1222,Z5469,Z1222,Z1222⟩,⟨Z2177,(R Z6786 u80 80),Z2177,Z2177⟩,Z3319⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4982 u107 107),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5803 u107 107),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u48 Z2467 48),(R Z6961 u28 28),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3519⟩,⟨⟨(R u1 Z827 1),(R Z5151 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1750 102),Z6126,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2659,(R Z7419 u80 80),Z2659,Z2659⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z887,(R Z5195 u90 90),Z887,Z887⟩,⟨Z1797,Z6226,Z1797,Z1797⟩,⟨Z2694,Z7497,Z2694,Z2694⟩⟩,⟨⟨Z247,(R (R (R Z4187 u63 63) u84 84) u127 127),Z247,Z247⟩,⟨Z1104,(R (R Z5354 u90 90) u107 107),Z1104,Z1104⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6558 u28 28),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4731 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,Z5612,Z1341,Z1341⟩,⟨(R u48 Z2248 48),(R Z6844 u28 28),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3375⟩,⟨⟨Z654,(R Z5025 u107 107),Z654,Z654⟩,⟨Z1606,(R (R Z5865 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u121 Z2551 121),Z7091,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,Z5218,Z941,Z941⟩,⟨(R u40 Z1829 40),(R Z6318 u80 80),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2758,Z7564,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z308 7),(R Z4266 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6695,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z479 76),Z4927,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1385,(R (R Z5671 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2320,Z6884,Z2320,Z2320⟩,Z3427⟩,⟨⟨Z705,(R Z5067 u84 84),Z705,Z705⟩,⟨(R u1 Z1668 1),Z5998,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2608 u118 118),(R Z7189 u80 80),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,Z5273,Z982,Z982⟩,⟨Z1854,Z6386,Z1854,Z1854⟩,⟨(R u120 Z2854 120),Z7616,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4462,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R Z5434 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u107 107),(R Z6749 u80 80),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3121⟩,⟨⟨(R u76 Z574 76),Z4953,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u93 Z1478 93),(R (R Z5767 u63 63) u127 127),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R u48 Z2406 48),Z6913,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3488⟩,⟨⟨(R u71 Z751 71),(R Z5098 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1720,Z6070,Z1720,Z1720⟩,⟨Z2644,(R Z7310 u28 28),Z2644,Z2644⟩,Z3696⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4099,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1060 93),(R Z5314 u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u102 Z1899 102),Z6466,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2941 57),(R Z7763 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1229 u84 84),(R Z5479 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2187 u110 110),(R Z6791 u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3324⟩,⟨⟨Z599,Z4989,Z599,Z599⟩,⟨(R u126 Z1546 126),(R Z5809 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,Z7019,Z2507,Z2507⟩,Z3525⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1754,Z6142,Z1754,Z1754⟩,⟨Z2663,(R (R Z7434 u28 28) u80 80),Z2663,Z2663⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5200 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1815 u107 107),Z6242,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2700,Z7518,Z2700,Z2700⟩⟩,⟨⟨(R u102 Z286 102),Z4202,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1113,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1113,Z1113⟩,⟨(R u7 Z1993 7),Z6602,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z436,(R Z4909 u84 84),Z436,Z436⟩,⟨(R Z1363 u28 28),(R (R (R Z5624 u63 63) u107 107) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,Z6849,Z2256,Z2256⟩,Z3382⟩,⟨⟨Z667,Z5034,Z667,Z667⟩,⟨(R (R Z1630 u30 30) u64 64),Z5958,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2572,Z7121,Z2572,Z2572⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,Z5237,Z961,Z961⟩,⟨Z1833,(R Z6342 u80 80),Z1833,Z1833⟩,⟨(R (R Z2769 u118 118) u125 125),Z7584,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4291 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z5395 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z6714,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3059 121)⟩,⟨⟨Z493,Z4935,Z493,Z493⟩,⟨Z1389,Z5693,Z1389,Z1389⟩,⟨(R (R Z2342 u110 110) u125 125),Z6888,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3443⟩,⟨⟨(R u7 Z714 7),(R (R Z5073 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z6018,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z7205 u28 28),Z2613,Z2613⟩,Z3645⟩⟩,⟨⟨⟨Z88,Z3951,Z88,Z88⟩,⟨(R Z992 u28 28),(R Z5281 u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1864,Z6402,Z1864,Z1864⟩,⟨Z2863,(R Z7695 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z331 71),Z4494,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1193,(R Z5445 u107 107),Z1193,Z1193⟩,⟨Z2151,(R Z6769 u28 28),Z2151,Z2151⟩,(R u62 Z3181 62)⟩,⟨⟨(R u76 Z581 76),Z4958,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u93 Z1487 93),(R (R Z5778 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6925,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3501⟩,⟨⟨(R u48 Z774 48),(R Z5122 u84 84),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R Z1735 u38 38),Z6094,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2648,Z7379,Z2648,Z2648⟩,Z3710⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4116,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1077,(R Z5322 u90 90),Z1077,Z1077⟩,⟨(R u102 Z1905 102),Z6486,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2945 57),(R Z7768 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4646 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),Z5495,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2198,Z6804,Z2198,Z2198⟩,Z3328⟩,⟨⟨(R Z625 u29 29),Z4997,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1574 u29 29),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u57 Z2518 57),Z7054,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3534⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z6159,Z1758,Z1758⟩,⟨Z2668,(R (R Z7444 u28 28) u80 80),Z2668,Z2668⟩,Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31821 ok31821)
