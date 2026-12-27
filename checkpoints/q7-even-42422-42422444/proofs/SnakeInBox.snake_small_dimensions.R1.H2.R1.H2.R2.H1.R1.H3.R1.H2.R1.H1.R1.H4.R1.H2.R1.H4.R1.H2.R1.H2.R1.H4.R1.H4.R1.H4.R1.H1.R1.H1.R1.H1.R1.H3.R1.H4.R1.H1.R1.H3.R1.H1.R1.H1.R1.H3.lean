import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s19973 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 963882476215304244) (lf 286739) (lf 286739)) (node (lf 35738356244535) (lf 1080980467258097748) (lf 35738356244535) (lf 35738356244535)) (lf 16175177901) (lf 85769020833820)) (node (node (lf 1220629) (lf 8043645207327418089526) (lf 1220629) (lf 1220629)) (node (lf 118760746287240) (lf 16845471814) (lf 118760746287240) (lf 118760746287240)) (lf 16577650871) (lf 8486403079600620503068)) (node (node (lf 3422904355) (lf 123159530078266) (lf 3422904355) (lf 3422904355)) (node (lf 135804653084887) (lf 138002265882694) (lf 135804653084887) (lf 135804653084887)) (lf 3391829) (lf 131948912001064)) (node (node (lf 12819243183) (lf 123158188081216) (lf 12819243183) (lf 12819243183)) (node (lf 1008928926708973774) (lf 15972810822) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 15033491496) (lf 1008916279237083180))) (node (node (node (lf 7158066364012550996100) (lf 1117009263874179124) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953567408) (lf 1117015867520909402) (lf 12953567408) (lf 12953567408)) (lf 1974385) (lf 900805692213329948)) (node (node (lf 14429708439) (lf 1008922876978036790) (lf 14429708439) (lf 14429708439)) (node (lf 8707854107422429315212) (lf 1130534358420930582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826438225983) (lf 9150539909450900865052)) (node (node (lf 55528894341157) (lf 1117012562409111610) (lf 55528894341157) (lf 55528894341157)) (node (lf 136903762043093) (lf 101165405634586) (lf 136903762043093) (lf 136903762043093)) (lf 3359079) (lf 125359358771240)) (node (node (lf 3959857203) (lf 1008926176720928840) (lf 3959857203) (lf 3959857203)) (node (lf 15369789635) (lf 1071975470382039128) (lf 15369789635) (lf 15369789635)) (lf 864791193073483830) (lf 1116987274044571692))) (node (node (node (lf 109960357789828) (lf 119855223881780) (lf 109960357789828) (lf 109960357789828)) (node (lf 97926681079912863791333380) (lf 136354475262072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2007267) (lf 8043600157037493141532)) (node (node (lf 118759605059720) (lf 1035927978309894198) (lf 118759605059720) (lf 118759605059720)) (node (lf 14295916739) (lf 16845881406) (lf 14295916739) (lf 14295916739)) (lf 3277079) (lf 1116978477548781596)) (node (node (lf 1035927981061849222) (lf 8456585274) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16711950553) (lf 118759068074072) (lf 16711950553) (lf 16711950553)) (lf 3482023) (lf 1026915279751774252)) (node (node (lf 105015777091751) (lf 1008922878454431820) (lf 105015777091751) (lf 105015777091751)) (lf 1892455) (lf 900825487650652224) (lf 117653516009524))) (node (node (node (lf 1695883) (lf 136347495776308) (lf 1695883) (lf 1695883)) (node (lf 8412670170696942895236) (lf 138000118906922) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2023543) (lf 85770363158556)) (node (node (lf 121506572181645) (lf 954873077803057210) (lf 121506572181645) (lf 121506572181645)) (node (lf 1531272257522401300) (lf 1130534359494672422) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3359031) (lf 119852807651368)) (node (node (lf 95668988559498) (lf 918839885556187200) (lf 95668988559498) (lf 95668988559498)) (node (lf 14832853197) (lf 107764488699972) (lf 14832853197) (lf 14832853197)) (lf 3383707) (lf 94565114003500)) (node (node (lf 4228341787) (lf 1008923978502946900) (lf 4228341787) (lf 4228341787)) (lf 16175112393) (lf 126458870685798) (lf 1035933474257109044)))) (node (node (node (node (lf 1204357) (lf 1035940071326974004) (lf 1204357) (lf 1204357)) (node (lf 1432179870104240182) (lf 9150566962934502342742) (lf 1432179870104240182) (lf 1432179870104240182)) (lf 1957999) (lf 774704901707366428)) (node (node (lf 14295408787) (lf 8855301946572114755638) (lf 14295408787) (lf 14295408787)) (node (lf 981897982156300426) (lf 16442884116) (lf 981897982156300426) (lf 981897982156300426)) (lf 206716307161176) (lf 7822338307344378200092)) (node (node (lf 15235063971) (lf 1117009263874179130) (lf 15235063971) (lf 15235063971)) (node (lf 999917878962176150) (lf 1130534361910591562) (lf 999917878962176150) (lf 999917878962176150)) (lf 3359063) (lf 963875879145439272)) (node (node (lf 16040452267) (lf 1026926276613275712) (lf 16040452267) (lf 16040452267)) (node (lf 1004422578034032798) (lf 999900283352629284) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 9060171828) (lf 1008922876306948140))) (node (node (node (lf 10000343173) (lf 1026938369496236084) (lf 10000343173) (lf 10000343173)) (node (lf 14161584323) (lf 8855473103149164445786) (lf 14161584323) (lf 14161584323)) (lf 16175194289) (lf 981870486713958428)) (node (node (lf 10134659209) (lf 963870384271835190) (lf 10134659209) (lf 10134659209)) (node (lf 16040845519) (lf 1130496975293464602) (lf 16040845519) (lf 16040845519)) (lf 3227907) (lf 8486484144393913319452)) (node (node (lf 125355869642914) (lf 15033253946) (lf 125355869642914) (lf 125355869642914)) (node (lf 15101272279) (lf 14899282014) (lf 15101272279) (lf 15101272279)) (lf 3539303) (lf 131948912394280)) (node (node (lf 12282388643) (lf 123158724952136) (lf 12282388643) (lf 12282388643)) (lf 1876069) (lf 1035927978913873974) (lf 918834384642424884))) (node (node (node (lf 1663115) (lf 131956428636212) (lf 1663115) (lf 1663115)) (node (lf 125908377182403) (lf 1117024657037197418) (lf 125908377182403) (lf 125908377182403)) (lf 2023651) (lf 864776894657544220)) (node (node (lf 1270046982634954770) (lf 918839882200645690) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 14430134419) (lf 16845979722) (lf 14430134419) (lf 14430134419)) (lf 3277083) (lf 864785690750451752)) (node (node (lf 162730472685604) (lf 7822320312737077985344) (lf 162730472685604) (lf 162730472685604)) (node (lf 52232909905995) (lf 118759604944984) (lf 52232909905995) (lf 52232909905995)) (lf 3506547) (lf 1116987273641361452)) (node (node (lf 135801968320663) (lf 1008926176989364300) (lf 135801968320663) (lf 135801968320663)) (lf 13208400238163494748198) (lf 1026930675263766600) (lf 126450682773556))) (node (node (node (lf 1433759) (lf 864791188308705334) (lf 1433759) (lf 1433759)) (node (lf 1468220762355195970) (lf 138001461084222) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 8121147447) (lf 8043645193033766928412)) (node (node (lf 990878240020267148) (lf 1026930672914726970) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 121510330671253) (lf 1130525563669954602) (lf 121510330671253) (lf 121510330671253)) (lf 3211583) (lf 7113965608)) (node (node (lf 95119232770189) (lf 8486457142587358347328) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101304989) (lf 101165002440724) (lf 15101304989) (lf 15101304989)) (lf 3539327) (lf 7527136367765052981292)) (node (node (lf 11584834533905444192282) (lf 1026943874570682452) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 131956832239816) (lf 136348770959466) (lf 105561572507700)))) (node (node (node (node (lf 1335431) (lf 112158642372660) (lf 1335431) (lf 1335431)) (node (lf 105565935550622) (lf 123159664640086) (lf 105565935550622) (lf 105565935550622)) (lf 69826438324327) (lf 7822194192156302082076)) (node (node (lf 14295408773) (lf 8486403093894271664182) (lf 14295408773) (lf 14295408773)) (node (lf 5167996997) (lf 16442900502) (lf 5167996997) (lf 5167996997)) (lf 1121531563521802424) (lf 8486421093999130017820)) (node (node (lf 12013887651) (lf 1035945568885194810) (lf 12013887651) (lf 12013887651)) (node (lf 1108007568553951382) (lf 675621317093015572) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3318163) (lf 109958276907048)) (node (node (lf 106114751783085) (lf 1080969472141819968) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101313240) (lf 7453250308979743342630) (lf 15101313240) (lf 15101313240)) (lf 15033491508) (lf 981879283881033772))) (node (node (node (lf 13221601413) (lf 1117010363385823284) (lf 13221601413) (lf 13221601413)) (node (lf 1017928978064244931) (lf 1080983765792981082) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 974931) (lf 85769020932124)) (node (node (lf 14564139159) (lf 9150566945342316298294) (lf 14564139159) (lf 14564139159)) (node (lf 925769) (lf 137999044624410) (lf 925769) (lf 925769)) (lf 3482023) (lf 1035951070067343388)) (node (node (lf 30239321546787) (lf 125351439925306) (lf 30239321546787) (lf 30239321546787)) (node (lf 123709622493385) (lf 972867688593031204) (lf 123709622493385) (lf 123709622493385)) (lf 3506539) (lf 94561892728876)) (node (node (lf 3557072917) (lf 9150611991234194735176) (lf 3557072917) (lf 3557072917)) (lf 1603336999258325028) (lf 105562176487482) (lf 1035927976698888244))) (node (node (node (lf 112711552966797) (lf 1080989262411497524) (lf 112711552966797) (lf 112711552966797)) (node (lf 125907571875973) (lf 137998642511892) (lf 125907571875973) (lf 125907571875973)) (lf 2056371) (lf 963856087936090140)) (node (node (lf 8043492070650799079562) (lf 123158187737146) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1744981) (lf 138001058660388) (lf 1744981) (lf 1744981)) (lf 3195179) (lf 123156845396008)) (node (node (lf 58827831877675) (lf 8855337980866691924032) (lf 58827831877675) (lf 58827831877675)) (node (lf 1558297154224209946) (lf 972885280779075652) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3424633) (lf 864785690750566444)) (node (node (lf 9076653868811560468630) (lf 981896877409255500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1108016365720846502) (lf 123159530496084) (lf 8456192052))) (node (node (node (lf 1543675923) (lf 963870381587251254) (lf 1543675923) (lf 1543675923)) (node (lf 48933166964805) (lf 134704671031384) (lf 48933166964805) (lf 48933166964805)) (lf 7986798679) (lf 864776897476165660)) (node (node (lf 14966579355) (lf 1117002666804314170) (lf 14966579355) (lf 14966579355)) (node (lf 9003002017000365523092) (lf 138001864130628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195205) (lf 981884780365135912)) (node (node (lf 130303739076749) (lf 8412679173491640680512) (lf 130303739076749) (lf 130303739076749)) (node (lf 1826911) (lf 12349259798) (lf 1826911) (lf 1826911)) (lf 123155772399644) (lf 8412580083304722071596)) (node (node (lf 483357) (lf 123159530422356) (lf 483357) (lf 483357)) (lf 58830516477995) (lf 864776894657396764) (lf 981894675969933364)))) (node (node (node (node (lf 1597579) (lf 1026937269984591924) (lf 1597579) (lf 1597579)) (node (lf 106115691389105) (lf 1117010363788755030) (lf 106115691389105) (lf 106115691389105)) (lf 131957436235950) (lf 774704906270769180)) (node (node (lf 152835740327954) (lf 8412634131997808754742) (lf 152835740327954) (lf 152835740327954)) (node (lf 112713566560397) (lf 1130511268676403222) (lf 112713566560397) (lf 112713566560397)) (lf 2007277) (lf 7896161312436369653788)) (node (node (lf 55528088969251) (lf 1026940568519524410) (lf 55528088969251) (lf 55528088969251)) (node (lf 66526426882121) (lf 81372987834388) (lf 66526426882121) (lf 66526426882121)) (lf 3424613) (lf 123159530078248)) (node (node (lf 105564995961004) (lf 1008922878185996360) (lf 105564995961004) (lf 105564995961004)) (node (lf 7181475939) (lf 972885283463430212) (lf 7181475939) (lf 7181475939)) (lf 9329000500) (lf 123156846067756))) (node (node (node (lf 1122439) (lf 1035947767908483124) (lf 1122439) (lf 1122439)) (node (lf 46734412161093) (lf 126458870612070) (lf 46734412161093) (lf 46734412161093)) (lf 679987) (lf 819740897981153308)) (node (node (lf 14564139145) (lf 1117015865104990262) (lf 14564139145) (lf 14564139145)) (node (lf 6107619411) (lf 16845717546) (lf 6107619411) (lf 6107619411)) (lf 3227925) (lf 1026906485403975708)) (node (node (lf 127005875298467) (lf 1117019159478976570) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564368585) (lf 972870987127914538) (lf 14564368585) (lf 14564368585)) (lf 3309935) (lf 954857684640104492)) (node (node (lf 34638307581975) (lf 1080973869248757832) (lf 34638307581975) (lf 34638307581975)) (lf 15369789605) (lf 9060565050) (lf 105557411708980))) (node (node (node (lf 918828892453707914) (lf 1080990361923141684) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 125908377182341) (lf 2056328) (lf 125908377182341) (lf 125908377182341)) (lf 9224480056518695862450) (lf 1035913683047759900)) (node (node (lf 1286173) (lf 1080969471201902650) (lf 1286173) (lf 1286173)) (node (lf 1531272257522516036) (lf 1130511269750145062) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3391797) (lf 105557411659816)) (node (node (lf 1342130966965346338) (lf 1008918479602548800) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 9224371956933029675162) (lf 909808497985142804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3539321) (lf 981879282807029804)) (node (node (lf 16711688377) (lf 1026932873683042380) (lf 16711688377) (lf 16711688377)) (lf 16712081639) (lf 1080981567373705302) (lf 963875879145439284))) (node (node (node (lf 12013707411) (lf 1035927976698921014) (lf 12013707411) (lf 12013707411)) (node (lf 14564270277) (lf 137998776762390) (lf 14564270277) (lf 14564270277)) (lf 16712130775) (lf 7527172387765978988572)) (node (node (lf 999903581552459926) (lf 112157300195386) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 52232641372183) (lf 138004682702958) (lf 52232641372183) (lf 52232641372183)) (lf 3457353) (lf 119852807700520)) (node (node (lf 1062944631225090188) (lf 8855419045659984740416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123710025195679) (lf 972878684917268506) (lf 123710025195679) (lf 123710025195679)) (lf 9060122664) (lf 9150449846254446313516)) (node (node (lf 434221) (lf 9150621005030519259220) (lf 434221) (lf 434221)) (lf 1630361895557480490) (lf 963856087935942684) (lf 1080973869248479284))))) (node (node (node (node (node (lf 1161964990027153412) (lf 981896874993221684) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 69823350956091) (lf 8486484176279750525014) (lf 69823350956091) (lf 69823350956091)) (lf 15906676941) (lf 85770363011100)) (node (node (lf 46732801187861) (lf 1008911881861595190) (lf 46732801187861) (lf 46732801187861)) (node (lf 1663051) (lf 138004682342510) (lf 1663051) (lf 1663051)) (lf 2039929) (lf 900805694495195164)) (node (node (lf 11208532131) (lf 1035944469373550650) (lf 11208532131) (lf 11208532131)) (node (lf 122609976631447) (lf 138003608223814) (lf 122609976631447) (lf 122609976631447)) (lf 3424597) (lf 900825483422728232)) (node (node (lf 16040468655) (lf 1080987068757049408) (lf 16040468655) (lf 16040468655)) (node (lf 1008928926708973726) (lf 7969741127546529169444) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 136348770959400) (lf 7822338316140471222316))) (node (node (node (lf 4630683653) (lf 116556688949300) (lf 4630683653) (lf 4630683653)) (node (lf 12953518256) (lf 123159933075546) (lf 12953518256) (lf 12953518256)) (lf 24696987758) (lf 918820090991247388)) (node (node (lf 14429905047) (lf 9150539923744552026166) (lf 14429905047) (lf 14429905047)) (node (lf 1062970472097415308) (lf 16845586458) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1720444884563640414) (lf 954848891365916700)) (node (node (lf 125905692565667) (lf 119855223881786) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564384981) (lf 1507464) (lf 14564384981) (lf 14564384981)) (lf 3408231) (lf 15033253928)) (node (node (lf 3959873587) (lf 981894677043822664) (lf 3959873587) (lf 3959873587)) (node (lf 15369789603) (lf 122058139484230) (lf 15369789603) (lf 15369789603)) (lf 963870384875814966) (lf 100059450884148))) (node (node (node (lf 1155211) (lf 125359358771252) (lf 1155211) (lf 1155211)) (node (lf 112713432342723) (lf 1117019159479009382) (lf 112713432342723) (lf 112713432342723)) (lf 2007251) (lf 1008906382558543900)) (node (node (lf 118759605043336) (lf 100064014712886) (lf 118759605043336) (lf 118759605043336)) (node (lf 14295916691) (lf 16443277380) (lf 14295916691) (lf 14295916691)) (lf 3293463) (lf 1116978477951549468)) (node (node (lf 1035927981531652230) (lf 131949851967546) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16711885001) (lf 107764488667204) (lf 16711885001) (lf 16711885001)) (lf 3359091) (lf 1035922479140732972)) (node (node (lf 105015777091735) (lf 8855392030659290234956) (lf 105015777091735) (lf 105015777091735)) (lf 61029808136231) (lf 981890281211904064) (lf 119852807700532))) (node (node (node (lf 1302663) (lf 8456585268) (lf 1302663) (lf 1302663)) (node (lf 8412670172895966150788) (lf 16845766792) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8523817079) (lf 7379562406379015110684)) (node (node (lf 86321998758028) (lf 963880277192015930) (lf 86321998758028) (lf 86321998758028)) (node (lf 121510330785989) (lf 1130507971483648042) (lf 121510330785989) (lf 121510330785989)) (lf 3408183) (lf 15032811560)) (node (node (lf 1417261) (lf 7896161332227578953792) (lf 1417261) (lf 1417261)) (node (lf 14832853149) (lf 111063023583306) (lf 14832853149) (lf 14832853149)) (lf 3408255) (lf 1080958476085575724)) (node (node (lf 3959775259) (lf 9150548947436481200212) (lf 3959775259) (lf 3959775259)) (lf 16711983305) (lf 131956428824688) (lf 105560230330420)))) (node (node (node (node (lf 1335429) (lf 112157300195380) (lf 1335429) (lf 1335429)) (node (lf 106115691372719) (lf 981902374967394390) (lf 106115691372719) (lf 106115691372719)) (lf 62129856929895) (lf 7084324429206577840156)) (node (node (lf 117108525670547) (lf 7527172402059630149686) (lf 117108525670547) (lf 117108525670547)) (node (lf 981896882577490058) (lf 16845537300) (lf 981896882577490058) (lf 981896882577490058)) (lf 25233924184) (lf 7896125283639350624284)) (node (node (lf 11476983971) (lf 116556688949306) (lf 11476983971) (lf 11476983971)) (node (lf 9076798002144061571222) (lf 1130534363252768862) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3408215) (lf 1026926274868150312)) (node (node (lf 12819226791) (lf 8855473088855513284672) (lf 12819226791) (lf 12819226791)) (node (lf 123710025212121) (lf 7969849213937586257956) (lf 123710025212121) (lf 123710025212121)) (lf 9328607284) (lf 8486457131592242069548))) (node (node (node (lf 11074084997) (lf 1035945568885194804) (lf 11074084997) (lf 11074084997)) (node (lf 15235326147) (lf 1035947769519194202) (lf 15235326147) (lf 15235326147)) (lf 16175177905) (lf 123155771719708)) (node (node (lf 12416376981) (lf 1008926175512969270) (lf 12416376981) (lf 12416376981)) (node (lf 130856783569098) (lf 138000521707546) (lf 130856783569098) (lf 130856783569098)) (lf 3260675) (lf 9150566931048665137180)) (node (node (lf 125355399856260) (lf 131956428636218) (lf 125355399856260) (lf 125355399856260)) (node (lf 136903762043081) (lf 747687707224096804) (lf 136903762043081) (lf 136903762043081)) (lf 3391851) (lf 8456585256)) (node (node (lf 12282388627) (lf 1080987069293920328) (lf 12282388627) (lf 12282388627)) (lf 55531981545509) (lf 100064618692662) (lf 954863182198259764))) (node (node (node (lf 95118293049477) (lf 136354475212852) (lf 95118293049477) (lf 95118293049477)) (node (lf 125907840344261) (lf 136347898544234) (lf 125907840344261) (lf 125907840344261)) (lf 2023635) (lf 900805692213379100)) (node (node (lf 87421711769747) (lf 954868679756480570) (lf 87421711769747) (lf 87421711769747)) (node (lf 14698569923) (lf 16443441240) (lf 14698569923) (lf 14698569923)) (lf 3227943) (lf 918828887084204072)) (node (node (lf 19864559654) (lf 7896107289032050409536) (lf 19864559654) (lf 19864559654)) (node (lf 52232909840411) (lf 122058139828318) (lf 52232909840411) (lf 52232909840411)) (lf 3252619) (lf 94566456131628)) (node (node (lf 9076653869361651925158) (lf 981896876067078220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15504007335) (lf 109960491941960) (lf 7114014772))) (node (node (node (lf 1695903) (lf 900819985864540214) (lf 1695903) (lf 1695903)) (node (lf 1468229558448218178) (lf 138001863737412) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 8523800679) (lf 1008911880116764700)) (node (node (lf 120956816359564) (lf 1035937872303685690) (lf 120956816359564) (lf 120956816359564)) (node (lf 9003002018649834406084) (lf 1130534359763107882) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277119) (lf 131948911951912)) (node (node (lf 97318390243469) (lf 8855392024062220468288) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832804045) (lf 7453367392674450538516) (lf 14832804045) (lf 14832804045)) (lf 85771235524636) (lf 7822284272944942678060)) (node (node (lf 532539) (lf 123159530258516) (lf 532539) (lf 532539)) (lf 136355549855944) (lf 774704900767809564) (lf 918844280247222324)))) (node (node (node (node (lf 1597575) (lf 963886874261880884) (lf 1597575) (lf 1597575)) (node (lf 105565935485086) (lf 1035945569153761366) (lf 105565935485086) (lf 105565935485086)) (lf 1648379043718709350) (lf 8043555121041219354652)) (node (node (lf 117108525670533) (lf 900819988146356278) (lf 117108525670533) (lf 117108525670533)) (node (lf 182524098199620) (lf 1130496975025029142) (lf 182524098199620) (lf 182524098199620)) (lf 2056411) (lf 918820093004709916)) (node (node (lf 15235113123) (lf 117654858416186) (lf 15235113123) (lf 15235113123)) (node (lf 1777753) (lf 9933226004) (lf 1777753) (lf 1777753)) (lf 3514795) (lf 1117002666804314152)) (node (node (lf 132503030849709) (lf 1008918480139419720) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101296856) (lf 999900283486847014) (lf 15101296856) (lf 15101296856)) (lf 15033524276) (lf 981879285223211052))) (node (node (node (lf 11074183301) (lf 117656200593460) (lf 11074183301) (lf 11074183301)) (node (lf 1613893) (lf 1117012562812010586) (lf 1613893) (lf 1613893)) (lf 974899) (lf 1080949679992504348)) (node (node (lf 12416360585) (lf 981884782781349942) (lf 12416360585) (lf 12416360585)) (node (lf 1728595) (lf 1130525562596212762) (lf 1728595) (lf 1728595)) (lf 3514795) (lf 123155772162076)) (node (node (lf 56628540153895) (lf 1117018059967332410) (lf 56628540153895) (lf 56628540153895)) (node (lf 136904298930389) (lf 96768164429862) (lf 136904298930389) (lf 136904298930389)) (lf 3211631) (lf 864785690750517292)) (node (node (lf 1387137825643986964) (lf 1035937872572366920) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1603336999258325028) (lf 109960223064122) (lf 100062672109620))) (node (node (node (lf 774704907278172292) (lf 1117018059967332404) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 125908377247941) (lf 137998776729622) (lf 125908377247941) (lf 125908377247941)) (lf 1859795) (lf 981870486714007580)) (node (node (lf 981871590655615114) (lf 1026926274868150330) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 48933972369429) (lf 1130496976098770982) (lf 48933972369429) (lf 48933972369429)) (lf 3244331) (lf 1026915279751708712)) (node (node (lf 1342104577746755618) (lf 900825487046672448) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1558295504352788506) (lf 118756383326278) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3449251) (lf 900814488306401324)) (node (node (lf 12953526455) (lf 1026943874033811532) (lf 12953526455) (lf 12953526455)) (lf 16175128805) (lf 1117009265149542484) (lf 900825483422728244))) (node (node (node (lf 1812111379) (lf 981884780365168694) (lf 1812111379) (lf 1812111379)) (node (lf 5973286983) (lf 138003205914712) (lf 5973286983) (lf 5973286983)) (lf 7986798647) (lf 8855301932278463594524)) (node (node (lf 12819095703) (lf 109959619084346) (lf 12819095703) (lf 12819095703)) (node (lf 9003002018649834291348) (lf 138002266783818) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211591) (lf 105557411708968)) (node (node (lf 792728653582860428) (lf 8855401031261475225664) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 69825364451415) (lf 7453250300183650320406) (lf 69825364451415) (lf 69825364451415)) (lf 1116978478555529244) (lf 8486367059599694495788)) (node (node (lf 532533) (lf 9150611997831264501844) (lf 532533) (lf 532533)) (lf 1630363545429098570) (lf 900805692213231644) (lf 123158724673588)))) (node (node (node (node (lf 1335443) (lf 1035944469373550644) (lf 1335443) (lf 1335443)) (node (lf 106115624272048) (lf 1035951074228093018) (lf 106115624272048) (lf 106115624272048)) (lf 131957436039342) (lf 819740897712701468)) (node (node (lf 152837888065559) (lf 8486421108292781178934) (lf 152837888065559) (lf 152837888065559)) (node (lf 121509793800333) (lf 137998776188950) (lf 121509793800333) (lf 121509793800333)) (lf 2007261) (lf 8043735265026314502172)) (node (node (lf 29140078370853) (lf 1035947767908483130) (lf 29140078370853) (lf 29140078370853)) (node (lf 66526426865737) (lf 10067443734) (lf 66526426865737) (lf 66526426865737)) (lf 3457381) (lf 1117009263874179112)) (node (node (lf 131953275027628) (lf 954873079279550536) (lf 131953275027628) (lf 131953275027628)) (node (lf 6778806339) (lf 1071964475265761348) (lf 6778806339) (lf 6778806339)) (lf 136348502523956) (lf 1026915281496997932))) (node (node (node (lf 1237127) (lf 119853881704500) (lf 1237127) (lf 1237127)) (node (lf 55530505183301) (lf 131956428636266) (lf 55530505183301) (lf 55530505183301)) (lf 1666396739890462770) (lf 7379517370382741323804)) (node (node (lf 101165137297544) (lf 123157517156406) (lf 101165137297544) (lf 101165137297544)) (node (lf 6107586579) (lf 2056368) (lf 6107586579) (lf 6107586579)) (lf 3277077) (lf 1035913683316555804)) (node (node (lf 127005875364007) (lf 126452293746746) (lf 127005875364007) (lf 127005875364007)) (node (lf 16711885013) (lf 12349472904) (lf 16711885013) (lf 16711885013)) (lf 3408241) (lf 963864884029063212)) (node (node (lf 11437512784544503578662) (lf 1117002666804592712) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15906676933) (lf 9329000506) (lf 109955995090996))) (node (node (node (lf 7527046286980775231620) (lf 1117019159478976564) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8412670172896167502018) (lf 134701181370404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2040053) (lf 85769020981276)) (node (node (lf 1946378261) (lf 1116998268757737530) (lf 1946378261) (lf 1946378261)) (node (lf 1531272257522515988) (lf 1130514568285077542) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3473717) (lf 109955995041832)) (node (node (lf 96218878664867) (lf 8412634137495366893632) (lf 96218878664867) (lf 96218878664867)) (node (lf 9224362949183415074970) (lf 1071941383105658906) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3219847) (lf 123156845510700)) (node (node (lf 136352328261814) (lf 9150621000632472748108) (lf 136352328261814) (lf 136352328261814)) (lf 16175128777) (lf 123159933149274) (lf 981890277923356724))) (node (node (node (lf 10403111059) (lf 100062672142390) (lf 10403111059) (lf 10403111059)) (node (lf 119310502109321) (lf 2056332) (lf 119310502109321) (lf 119310502109321)) (lf 16712130743) (lf 7822320292945868685340)) (node (node (lf 1335331) (lf 1117004865827602490) (lf 1335331) (lf 1335331)) (node (lf 103367511432038939215151174) (lf 138001460543550) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3391821) (lf 15032860712)) (node (node (lf 1062946280693858444) (lf 981890280339488832) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123710025162959) (lf 93469494558756) (lf 123710025162959) (lf 123710025162959)) (lf 9060171816) (lf 864785694911365164)) (node (node (lf 434205) (lf 1035944470984310868) (lf 434205) (lf 434205)) (lf 13355938164155175485482) (lf 981870486713860124) (lf 1117002666804314164))))) (node (node (node (node (node (lf 1106053) (lf 123158993141812) (lf 1106053) (lf 1106053)) (node (lf 69823350956087) (lf 981902373625217110) (lf 69823350956087) (lf 69823350956087)) (lf 15906676909) (lf 774704901304713244)) (node (node (lf 10182836931262867980292) (lf 8486367065097252634678) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 58829979623499) (lf 1130485979774369812) (lf 58829979623499) (lf 58829979623499)) (lf 206716307161176) (lf 9150485866255372320796)) (node (node (lf 11476967587) (lf 116555346772026) (lf 11476967587) (lf 11476967587)) (node (lf 135804653068439) (lf 1130522267282505802) (lf 135804653068439) (lf 135804653068439)) (lf 3473749) (lf 918839882200645672)) (node (node (lf 11745452199) (lf 1117015865776078912) (lf 11745452199) (lf 11745452199)) (node (lf 1008928926708908190) (lf 7969759141945038684196) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1116987274916986924) (lf 1008918478260371500))) (node (node (node (lf 4630814725) (lf 981902372551442484) (lf 4630814725) (lf 4630814725)) (node (lf 4765294659) (lf 8486529214475047567450) (lf 4765294659) (lf 4765294659)) (lf 16175194349) (lf 954848888547082268)) (node (node (lf 118209782145171) (lf 8043744286519220420662) (lf 118209782145171) (lf 118209782145171)) (node (lf 14966972619) (lf 1130493676758532122) (lf 14966972619) (lf 14966972619)) (lf 1720444884563640382) (lf 8412679153700431380508)) (node (node (lf 125905692565637) (lf 125359358771258) (lf 125905692565637) (lf 125905692565637)) (node (lf 123709622509769) (lf 13154451524) (lf 123709622509769) (lf 123709622509769)) (lf 3424615) (lf 136354475212840)) (node (node (lf 3691405347) (lf 9150566955237920948296) (lf 3691405347) (lf 3691405347)) (node (lf 15504007363) (lf 1071975470918910040) (lf 15504007363) (lf 15504007363)) (lf 123157517230134) (lf 864791188308672564))) (node (node (node (lf 1269899) (lf 126458870415412) (lf 1269899) (lf 1269899)) (node (lf 125907571876035) (lf 9150666050922397696102) (lf 125907571876035) (lf 125907571876035)) (lf 2007219) (lf 8486322014807327686684)) (node (node (lf 1269787) (lf 1116992771602710582) (lf 1269787) (lf 1269787)) (node (lf 14698602707) (lf 2007110) (lf 14698602707) (lf 14698602707)) (lf 3195163) (lf 94561490010152)) (node (node (lf 162730472685604) (lf 136347898544186) (lf 162730472685604) (lf 162730472685604)) (node (lf 9150593986187843240136) (lf 12349145158) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3391859) (lf 94565113954348)) (node (node (lf 100617327796375) (lf 9150539935839179931724) (lf 100617327796375) (lf 100617327796375)) (lf 13208400242012121219142) (lf 1035933476472012864) (lf 15032860724))) (node (node (node (lf 1433735) (lf 131949851967540) (lf 1433735) (lf 1433735)) (node (lf 8412670172896167501956) (lf 16443179144) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 8121147495) (lf 7527136358968959959068)) (node (node (lf 120956816408724) (lf 981894675969933370) (lf 120956816408724) (lf 120956816408724)) (node (lf 121510599237829) (lf 138000118366250) (lf 121510599237829) (lf 121510599237829)) (lf 3522871) (lf 125351036878888)) (node (node (lf 3020251173) (lf 1008922877649125440) (lf 3020251173) (lf 3020251173)) (node (lf 15101305045) (lf 7969732111551181389844) (lf 15101305045) (lf 15101305045)) (lf 3441023) (lf 1116987273641410604)) (node (node (lf 34638576115755) (lf 981901274113589332) (lf 34638576115755) (lf 34638576115755)) (lf 16712081609) (lf 136354475335800) (lf 1080969471201902644)))) (node (node (node (node (lf 1597573) (lf 1080976068271767604) (lf 1597573) (lf 1597573)) (node (lf 106115691372703) (lf 1080987070233444438) (lf 106115691372703) (lf 106115691372703)) (lf 69826572574827) (lf 7379472334386467536924)) (node (node (lf 10537312389) (lf 8043681236124437119030) (lf 10537312389) (lf 10537312389)) (node (lf 981897982089117834) (lf 1130494775867523092) (lf 981897982089117834) (lf 981897982089117834)) (lf 16712130777) (lf 8043699236229295472668)) (node (node (lf 12013854883) (lf 981902372551442490) (lf 12013854883) (lf 12013854883)) (node (lf 1108004270019068054) (lf 81373256810516) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3391835) (lf 105560230330408)) (node (node (lf 16040452263) (lf 1080969471202246720) (lf 16040452263) (lf 16040452263)) (node (lf 123709958095064) (lf 7969903257133114802212) (lf 123709958095064) (lf 123709958095064)) (lf 105562176487476) (lf 954857687458938924))) (node (node (node (lf 13221568645) (lf 117654858416180) (lf 13221568645) (lf 13221568645)) (node (lf 14161633475) (lf 1080983764853407834) (lf 14161633475) (lf 14161633475)) (lf 132507124990128) (lf 1026906483658752028)) (node (node (lf 12416376969) (lf 8412697182392592056374) (lf 12416376969) (lf 12416376969)) (node (lf 7583932489) (lf 138001058578458) (lf 7583932489) (lf 7583932489)) (lf 3326211) (lf 981870489130188828)) (node (node (lf 125355869642884) (lf 136354475212858) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564384969) (lf 765702105733611556) (lf 14564384969) (lf 14564384969)) (lf 3441003) (lf 131949851967528)) (node (node (lf 100067571941522) (lf 1117015866312949832) (lf 100067571941522) (lf 100067571941522)) (lf 195719848542276) (lf 1080963975187660854) (lf 981884780365135924))) (node (node (node (lf 112710479093893) (lf 15033417780) (lf 112710479093893) (lf 112710479093893)) (node (lf 125908377215173) (lf 1117024657439916144) (lf 125908377215173) (lf 125908377215173)) (lf 2056419) (lf 918820090991296540)) (node (node (lf 120407060603027) (lf 963875879145439290) (lf 120407060603027) (lf 120407060603027)) (node (lf 14698569875) (lf 16846143582) (lf 14698569875) (lf 14698569875)) (lf 3375401) (lf 954857684640038952)) (node (node (lf 19864559652) (lf 1008916280579260480) (lf 19864559652) (lf 19864559652)) (node (lf 1558297154224275530) (lf 972881982244192318) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375481) (lf 819749694074175532)) (node (node (lf 9076653869361651925142) (lf 8855419052257054507084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16577847527) (lf 1080976069815566412) (lf 131948912001076))) (node (node (node (lf 1695919) (lf 918834384642457654) (lf 1695919) (lf 1695919)) (node (lf 1646665) (lf 16845439046) (lf 1646665) (lf 1646665)) (lf 8523800663) (lf 8412580074508629049372)) (node (node (lf 10671579287) (lf 109958276907066) (lf 10671579287) (lf 10671579287)) (node (lf 9003002018649834406036) (lf 138001461411902) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3350935) (lf 8456142888)) (node (node (lf 130304007577765) (lf 954868682575216704) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832803997) (lf 8781623037976501747732) (lf 14832803997) (lf 14832803997)) (lf 85770967138332) (lf 7896071249239915102252)) (node (node (lf 483381) (lf 1080987070099226708) (lf 483381) (lf 483381)) (lf 136355549839560) (lf 85765396955164) (lf 954873077803057204)))) (node (node (node (node (lf 1204363) (lf 981901273039798324) (lf 1204363) (lf 1204363)) (node (lf 105015575691422) (lf 1035945570495938646) (lf 105015575691422) (lf 105015575691422)) (lf 1648386740367253610) (lf 1008900885000323100)) (node (node (lf 954848892909928580) (lf 9150485880549023481910) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 121509793849541) (lf 138001058545686) (lf 121509793849541) (lf 121509793849541)) (lf 2056429) (lf 9150503880653881835548)) (node (node (lf 8338730055520019054755) (lf 1117010363385823290) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48934106603593) (lf 101165002981396) (lf 48934106603593) (lf 48934106603593)) (lf 3375461) (lf 109959619084328)) (node (node (lf 132504104607919) (lf 9150503904843137646664) (lf 132504104607919) (lf 132504104607919)) (node (lf 1859683) (lf 7453340383171314171946) (lf 1859683) (lf 1859683)) (lf 126452897726516) (lf 1026943871886327852))) (node (node (node (lf 13221666949) (lf 123159932780596) (lf 13221666949) (lf 13221666949)) (node (lf 55530505150531) (lf 1080990369439416422) (lf 55530505150531) (lf 55530505150531)) (lf 811091) (lf 1116978477548339228)) (node (node (lf 14563844233) (lf 1026943872557416502) (lf 14563844233) (lf 14563844233)) (node (lf 5839167571) (lf 16443015204) (lf 5839167571) (lf 5839167571)) (lf 3547567) (lf 1080987066341130268)) (node (node (lf 1324114369164140578) (lf 125352782102586) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 15101272277) (lf 91268592484390) (lf 15101272277) (lf 15101272277)) (lf 3244399) (lf 900814488306352172)) (node (node (lf 1499191) (lf 8855473093253559795784) (lf 1499191) (lf 1499191)) (lf 195719848296484) (lf 15033491514) (lf 1080963973643681844))) (node (node (node (lf 918820095354028164) (lf 125352782102580) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 117111747289221) (lf 137999045165082) (lf 117111747289221) (lf 117111747289221)) (lf 1859763) (lf 123155771768860)) (node (node (lf 981870491076804746) (lf 1035933474257109050) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 46734814781461) (lf 138001058676774) (lf 46734814781461) (lf 46734814781461)) (lf 3260715) (lf 94566456066088)) (node (node (lf 1342130966025822242) (lf 7822338327135587500096) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 122610245066907) (lf 999917873659625560) (lf 122610245066907) (lf 122610245066907)) (lf 3473785) (lf 918828887084318764)) (node (node (lf 136902151184567) (lf 1117015866581385292) (lf 136902151184567) (lf 136902151184567)) (lf 16711999717) (lf 123159664713814) (lf 918839882200645684))) (node (node (node (lf 1812127763) (lf 123157516599350) (lf 1812127763) (lf 1812127763)) (node (lf 5973286981) (lf 138003608567902) (lf 5973286981) (lf 5973286981)) (lf 7986667575) (lf 9150449837458353291292)) (node (node (lf 14966579351) (lf 981896874993221690) (lf 14966579351) (lf 14966579351)) (node (lf 52232775720983) (lf 138003206307928) (lf 52232775720983) (lf 52232775720983)) (lf 3260743) (lf 109955995090984)) (node (node (lf 1062946280693907620) (lf 1008926176184057920) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123710025195735) (lf 999900282413105174) (lf 123710025195735) (lf 123710025195735)) (lf 1116978478823964700) (lf 864785693569187884)) (node (node (lf 532525) (lf 1035944469642133588) (lf 532525) (lf 532525)) (lf 1630363545429098538) (lf 918820090991149084) (lf 1026930672914726964)))) (node (node (node (node (lf 1597587) (lf 116555346772020) (lf 1597587) (lf 1597587)) (node (lf 106115624272048) (lf 123159932911706) (lf 106115624272048) (lf 106115624272048)) (lf 1080995317645164718) (lf 85765799706652)) (node (node (lf 12282159251) (lf 9150503894947532996662) (lf 12282159251) (lf 12282159251)) (node (lf 1062970472097464516) (lf 1130514567211335702) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1941725) (lf 8486457122796149047324)) (node (node (lf 55528357437477) (lf 119853881704506) (lf 55528357437477) (lf 55528357437477)) (node (lf 123709622509781) (lf 82472499462166) (lf 123709622509781) (lf 123709622509781)) (lf 3506533) (lf 123159664312360)) (node (node (lf 131954281685166) (lf 9150539933640156676168) (lf 131954281685166) (lf 131954281685166)) (node (lf 7181492323) (lf 118759067680838) (lf 7181492323) (lf 7181492323)) (lf 136348770959412) (lf 1035922480751755308))) (node (node (node (lf 1368199) (lf 1080983764853276724) (lf 1368199) (lf 1368199)) (node (lf 55531042054213) (lf 136354475212906) (lf 55531042054213) (lf 55531042054213)) (lf 2023669) (lf 7527091322972686172188)) (node (node (lf 118757323341960) (lf 1035927976967716918) (lf 118757323341960) (lf 118757323341960)) (node (lf 14430150867) (lf 2007224) (lf 14430150867) (lf 14430150867)) (lf 3211543) (lf 1035913684658733084)) (node (node (lf 819750800901554310) (lf 131948912394298) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 136904298930377) (lf 107763951796292) (lf 136904298930377) (lf 136904298930377)) (lf 3441009) (lf 981879282806980652)) (node (node (lf 11437512784544503578646) (lf 109959619362888) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15369543845) (lf 136348502523962) (lf 112155286782004))) (node (node (node (lf 1302667) (lf 126452293746740) (lf 1302667) (lf 1302667)) (node (lf 7822338331541218279556) (lf 137999716253732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2007269) (lf 1080949679992553500)) (node (node (lf 86322065875085) (lf 105561572507706) (lf 86322065875085) (lf 86322065875085)) (node (lf 12544182333624451366932) (lf 1130522264866586662) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3506485) (lf 112155286732840)) (node (node (lf 95669055742090) (lf 918839884214009920) (lf 95669055742090) (lf 95669055742090)) (node (lf 15101305051) (lf 909817294078165028) (lf 15101305051) (lf 15101305051)) (lf 3416479) (lf 1026915279751823404)) (node (node (lf 4228341811) (lf 1117004865827848268) (lf 4228341811) (lf 4228341811)) (lf 16711999689) (lf 1117012563684425818) (lf 123158187737140))) (node (node (node (lf 14161240211) (lf 7379562420672666271798) (lf 14161240211) (lf 14161240211)) (node (lf 13490495625) (lf 137999850504230) (lf 13490495625) (lf 13490495625)) (lf 16577781975) (lf 8043681221830785957916)) (node (node (lf 2885984291) (lf 112158642372666) (lf 2885984291) (lf 2885984291)) (node (lf 103367511432038939215151126) (lf 1130514569895690302) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490125) (lf 126450682773544)) (node (node (lf 11879702699) (lf 1026943873228505152) (lf 11879702699) (lf 11879702699)) (node (lf 123710025162911) (lf 12349390886) (lf 123710025162911) (lf 123710025162911)) (lf 105562176487464) (lf 7527172396562072010796)) (node (node (lf 368669) (lf 1080980466318524500) (lf 368669) (lf 368669)) (lf 16175177957) (lf 123155771621404) (lf 109959619084340))))) (node (node (node (node (node (lf 1138821) (lf 1026932871938015284) (lf 1138821) (lf 1138821)) (node (lf 69823216705591) (lf 8855419057754612645974) (lf 69823216705591) (lf 69823216705591)) (lf 15906480301) (lf 6715389547731715719196)) (node (node (lf 10537312403) (lf 864791191127326774) (lf 10537312403) (lf 10537312403)) (node (lf 927853687049044106) (lf 1130488178797658132) (lf 927853687049044106) (lf 927853687049044106)) (lf 25233924214) (lf 900805695837372444)) (node (node (lf 12013838499) (lf 1080980466318344250) (lf 12013838499) (lf 12013838499)) (node (lf 1108007568621101266) (lf 1130525565817438282) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3490133) (lf 954868679756480552)) (node (node (lf 12819226795) (lf 123158188245056) (lf 12819226795) (lf 12819226795)) (node (lf 1008928926440472734) (lf 882806693040783396) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 100064618266676) (lf 918828890439909420))) (node (node (node (lf 9463472261) (lf 123159664312372) (lf 9463472261) (lf 9463472261)) (node (lf 13624713411) (lf 1035947768177016922) (lf 13624713411) (lf 13624713411)) (lf 132507192107185) (lf 963856087936040988)) (node (node (lf 7896026205551422750854) (lf 1008923976489680950) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040714443) (lf 1130494776270176282) (lf 16040714443) (lf 16040714443)) (lf 1720444884563509310) (lf 9150548916650155622428)) (node (node (lf 94569074278532) (lf 126458870415418) (lf 94569074278532) (lf 94569074278532)) (node (lf 136904298930391) (lf 1114182) (lf 136904298930391) (lf 136904298930391)) (lf 3457383) (lf 1080990361923141672)) (node (node (lf 3691405331) (lf 1035951073020133448) (lf 3691405331) (lf 3691405331)) (node (lf 15504007331) (lf 7969903274725300846660) (lf 15504007331) (lf 15504007331)) (lf 1026920779659116598) (lf 900819985864507444))) (node (node (node (lf 1400971) (lf 15033253940) (lf 1400971) (lf 1400971)) (node (lf 125907840311491) (lf 1117019159881777254) (lf 125907840311491) (lf 125907840311491)) (lf 2056439) (lf 819740901202378780)) (node (node (lf 50031738724379) (lf 900825483422728250) (lf 50031738724379) (lf 50031738724379)) (node (lf 14430134467) (lf 2056262) (lf 14430134467) (lf 14430134467)) (lf 3244315) (lf 94561892663336)) (node (node (lf 162730472685604) (lf 7527172407557188288576) (lf 162730472685604) (lf 162730472685604)) (node (lf 1794139) (lf 111063023550538) (lf 1794139) (lf 1794139)) (lf 3424627) (lf 1080958476085526572)) (node (node (lf 105015642742935) (lf 9150548943038434689100) (lf 105015642742935) (lf 105015642742935)) (lf 13208400242012121219110) (lf 123158725189704) (lf 125351036928052))) (node (node (node (lf 1695879) (lf 136347898544180) (lf 1695879) (lf 1695879)) (node (lf 56630687899719) (lf 16845832328) (lf 56630687899719) (lf 56630687899719)) (lf 8121147479) (lf 7822284264148849655836)) (node (node (lf 120956816408716) (lf 123158724673594) (lf 120956816408716) (lf 120956816408716)) (node (lf 119311307415701) (lf 1130514568553513002) (lf 119311307415701) (lf 119311307415701)) (lf 3391803) (lf 126450682724392)) (node (node (lf 97318390292621) (lf 8412670166292385923136) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101305037) (lf 972874286468104212) (lf 15101305037) (lf 15101305037)) (lf 3473791) (lf 94566456180780)) (node (node (lf 34638576050203) (lf 9150566961834990714964) (lf 34638576050203) (lf 34638576050203)) (lf 136355549855972) (lf 1035953267681312868) (lf 1116998268757737524)))) (node (node (node (node (lf 1204359) (lf 1117004865827602484) (lf 1204359) (lf 1204359)) (node (lf 105565935550638) (lf 1117015867252473942) (lf 105565935550638) (lf 105565935550638)) (lf 69826572574823) (lf 7527046286976412385308)) (node (node (lf 14295474325) (lf 1008916279908171830) (lf 14295474325) (lf 14295474325)) (node (lf 1679437) (lf 1130488178931875862) (lf 1679437) (lf 1679437)) (lf 16711884985) (lf 1008918477186629660)) (node (node (lf 15235080355) (lf 123159664312378) (lf 15235080355) (lf 15235080355)) (node (lf 1108007568621101206) (lf 1147016) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3473755) (lf 105561572507688)) (node (node (lf 16040583343) (lf 105561572851776) (lf 16040583343) (lf 16040583343)) (node (lf 15101313244) (lf 8781623046772594769956) (lf 15101313244) (lf 15101313244)) (lf 109960223064116) (lf 1008926174841880620))) (node (node (node (lf 11074117765) (lf 1080981565829988404) (lf 11074117765) (lf 11074117765)) (node (lf 15235375299) (lf 1117012562409242714) (lf 15235375299) (lf 15235375299)) (lf 974947) (lf 1035913683047710748)) (node (node (lf 14563860617) (lf 8486484158687564480566) (lf 14563860617) (lf 14563860617)) (node (lf 925773) (lf 1130507970409906202) (lf 925773) (lf 925773)) (lf 3449251) (lf 1026943870812586012)) (node (node (lf 1368103) (lf 15033417786) (lf 1368103) (lf 1368103)) (node (lf 16711885015) (lf 855774098281185316) (lf 16711885015) (lf 16711885015)) (lf 3457387) (lf 819749693805723692)) (node (node (lf 3557187621) (lf 123158725115976) (lf 3557187621) (lf 3557187621)) (lf 195719848542244) (lf 1116992772206690358) (lf 123157516566580))) (node (node (node (lf 112711552835717) (lf 125351439925300) (lf 112711552835717) (lf 112711552835717)) (node (lf 117111478853765) (lf 16845471880) (lf 117111478853765) (lf 117111478853765)) (lf 2056403) (lf 954848888547131420)) (node (node (lf 711654513434574986) (lf 981890277923356730) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8043744303020015894674) (lf 16846274670) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3457321) (lf 981879282806915112)) (node (node (lf 1400875) (lf 8412616123096857378880) (lf 1400875) (lf 1400875)) (node (lf 1558297154224275482) (lf 107761266901060) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408249) (lf 819749698637578284)) (node (node (lf 9076626847213796245654) (lf 9150566957436944203852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16040911015) (lf 1117004867103031372) (lf 136347495383092))) (node (node (node (lf 927837191354269830) (lf 954863182198292534) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 4899528773) (lf 138002266390602) (lf 4899528773) (lf 4899528773)) (lf 8523800631) (lf 8486367050803601473564)) (node (node (lf 12819095707) (lf 1080973869248479290) (lf 12819095707) (lf 12819095707)) (node (lf 9002984002601856041108) (lf 138001461477438) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3547567) (lf 918834384642424872)) (node (node (lf 130304007577741) (lf 1008923977160769600) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738461) (lf 11812388886) (lf 14832738461) (lf 14832738461)) (lf 85771235573788) (lf 1008911881190506540)) (node (node (lf 483373) (lf 1117015867118256212) (lf 483373) (lf 483373)) (lf 61030076604459) (lf 85765799608348) (lf 963880277192015924)))) (node (node (node (node (lf 1335435) (lf 123159530078260) (lf 1335435) (lf 1335435)) (node (lf 1581121) (lf 1117010363385987158) (lf 1581121) (lf 1581121)) (lf 131957436235982) (lf 8412490002516081475612)) (node (node (lf 1237015) (lf 900819989488533558) (lf 1237015) (lf 1237015)) (node (lf 130305886871749) (lf 1130507970141470742) (lf 130305886871749) (lf 130305886871749)) (lf 2056413) (lf 918820094346887196)) (node (node (lf 1351717) (lf 123159932780602) (lf 1351717) (lf 1351717)) (node (lf 66526426882133) (lf 882786899952435220) (lf 66526426882133) (lf 66526426882133)) (lf 3391845) (lf 1117004865827602472)) (node (node (lf 132504104607917) (lf 918844283602698312) (lf 132504104607917) (lf 132504104607917)) (node (lf 6913040483) (lf 118759605272664) (lf 6913040483) (lf 6913040483)) (lf 9060565044) (lf 1117015864433901612))) (node (node (node (lf 7231862348606289805445) (lf 1026940568519524404) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55531042021443) (lf 1117019166458445926) (lf 55531042021443) (lf 55531042021443)) (lf 811059) (lf 85770363109404)) (node (node (lf 14564139157) (lf 123157516992566) (lf 14564139157) (lf 14564139157)) (node (lf 6107603027) (lf 16845684774) (lf 6107603027) (lf 6107603027)) (lf 3383707) (lf 1117015863360159772)) (node (node (lf 100617059360931) (lf 126450951569466) (lf 100617059360931) (lf 100617059360931)) (node (lf 136903762026697) (lf 972868788104658982) (lf 136903762026697) (lf 136903762026697)) (lf 3285391) (lf 918828887084269612)) (node (node (lf 30239992635415) (lf 1035937873914544200) (lf 30239992635415) (lf 30239992635415)) (lf 15369789637) (lf 15033524282) (lf 100064014286900))) (node (node (node (lf 918828891447050372) (lf 126450951569460) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 125907840311429) (lf 2007176) (lf 125907840311429) (lf 125907840311429)) (lf 1728691) (lf 1026906483658801180)) (node (node (lf 981871590588432522) (lf 105560230330426) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933972254741) (lf 1130507971215212582) (lf 48933972254741) (lf 48933972254741)) (lf 3309867) (lf 3892740136)) (node (node (lf 1342130966965354539) (lf 7896125303430559924288) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 9224371956933029675210) (lf 882786900220870676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3506553) (lf 954857684640153644)) (node (node (lf 16711622839) (lf 9150611993433217990732) (lf 16711622839) (lf 16711622839)) (lf 15504023753) (lf 1035945571099918422) (lf 954868679756480564))) (node (node (node (lf 10403094675) (lf 1026920777309962294) (lf 10403094675) (lf 10403094675)) (node (lf 1477229061188665412) (lf 138004682309742) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 16712130791) (lf 864776898818342940)) (node (node (lf 14966841503) (lf 123158993141818) (lf 14966841503) (lf 14966841503)) (node (lf 48934106488855) (lf 138003608961118) (lf 48934106488855) (lf 48934106488855)) (lf 3342663) (lf 112155286781992)) (node (node (lf 1062946280693907596) (lf 8412697187890150195264) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123710025195727) (lf 7969732114849716273178) (lf 123710025195727) (lf 123710025195727)) (lf 85770967695388) (lf 8855301941074556616748)) (node (node (lf 532509) (lf 8855473099850629562452) (lf 532509) (lf 532509)) (lf 1630363545428901930) (lf 954848888546983964) (lf 109958276907060)))) (node (node (node (node (lf 1597603) (lf 1080980466318344244) (lf 1597603) (lf 1597603)) (node (lf 12953567416) (lf 1080987070501879898) (lf 12953567416) (lf 12953567416)) (lf 131407076245678) (lf 864776894657495068)) (node (node (lf 12282224791) (lf 918834387998048310) (lf 12282224791) (lf 12282224791)) (node (lf 1062970472097464460) (lf 1130522263792844822) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 137455329968348) (lf 954848890023739420)) (node (node (lf 55528894308389) (lf 1080983764853276730) (lf 55528894308389) (lf 55528894308389)) (node (lf 119311441764553) (lf 972859992011636758) (lf 119311441764553) (lf 119311441764553)) (lf 3539301) (lf 1026940568519524392)) (node (node (lf 3691421747) (lf 1008923977697640520) (lf 3691421747) (lf 3691421747)) (node (lf 15504023779) (lf 130853695766598) (lf 15504023779) (lf 15504023779)) (lf 9060728884) (lf 94566456573996))) (node (node (node (lf 13490004101) (lf 1117012562409111604) (lf 13490004101) (lf 13490004101)) (node (lf 55531042086981) (lf 131956428750960) (lf 55531042086981) (lf 55531042086981)) (lf 2056437) (lf 7822239228152575868956)) (node (node (lf 118759605059732) (lf 8855473083357955145782) (lf 118759605059732) (lf 118759605059732)) (node (lf 14698586323) (lf 2056376) (lf 14698586323) (lf 14698586323)) (lf 3227927) (lf 1080949679992946716)) (node (node (lf 1035923583015338118) (lf 136347495776314) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101272265) (lf 11812274246) (lf 15101272265) (lf 15101272265)) (lf 3457393) (lf 123156845461548)) (node (node (lf 11437512780695877238806) (lf 1080973870188331080) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 9003074083391570215076) (lf 9060728890) (lf 116553870164020))) (node (node (node (lf 1433739) (lf 131948912394292) (lf 1433739) (lf 1433739)) (node (lf 8412634141899923931268) (lf 137999850471462) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2007253) (lf 1116978477548388380)) (node (node (lf 121506572230797) (lf 918844280247222330) (lf 121506572230797) (lf 121506572230797)) (node (lf 1531270608053633044) (lf 1130525563401519142) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3522869) (lf 116553870114856)) (node (node (lf 94569476931722) (lf 8855355995265201438784) (lf 94569476931722) (lf 94569476931722)) (node (lf 14832853205) (lf 1071950179198681130) (lf 14832853205) (lf 14832853205)) (lf 3359103) (lf 1035922479140782124)) (node (node (lf 4228341803) (lf 1117004866230616140) (lf 4228341803) (lf 4228341803)) (lf 16712081637) (lf 125359359058020) (lf 1026926274868150324))) (node (node (node (lf 7748434236364146507923) (lf 7527136373262611120182) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14564270217) (lf 138001461116990) (lf 14564270217) (lf 14564270217)) (lf 16577781943) (lf 1008916278163341340)) (node (node (lf 2886000675) (lf 981901273039798330) (lf 2886000675) (lf 2886000675)) (node (lf 103367511405016791359471638) (lf 1130525565012131902) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3375445) (lf 7114014760)) (node (node (lf 11879702695) (lf 1035951072483262528) (lf 11879702695) (lf 11879702695)) (node (lf 122610245099727) (lf 15973351534) (lf 122610245099727) (lf 122610245099727)) (lf 117656804573224) (lf 7822320301741961707564)) (node (node (lf 1564735) (lf 116556689129556) (lf 1564735) (lf 1564735)) (lf 16175177933) (lf 1026906483658653724) (lf 954875276826345524))))))
set_option maxRecDepth 524288 in
private def p19973 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x319e2498c67040208144914881892622044bd8207119d31b60f3820898d702dc1c94c6988522b3a633c4931166080c43944eb8a6e13aa632c1811899230e46188d698c710a420c41c383862bb227bc10502ed13b627684f698c310a40ce4c5f8086059c0ae4c5d8306316e214841a98b307b4325450d808e1432616c1031859315e3fe81ed11e5315649181ed1081139e01e84e698a703bc628c181042530de15b82d8983b07cc0f587ca981f13942aa493d90be07b449e44cf8aaa05162a084cf028930360bf8198955b301403b80ea955707bc3e54aa583da1d82543c49502f605e44c7c17d02c1244e0f681f311ad1bfe0f5898e8cb714dc26a45b9892e124c2dc45bb82d606622dcc393070115a60f6865a8abf010c0b58c368a1b042c0c281608a0305fc09e44e58a82133a0f4c009004e03ac06a40d381a6139406981e9040e315a187c0b3043d034e0f488c318a207fc069830f151e1404055821e8a030c3c5438929092e10fc2278501120a0cd41764501892e039432d80830f950c3e09680d3092e314c187831315550c3e54f80b914a5034e43d894108de124c48e81e9118631440ff844f012e06e4280821f03b21f2c49f86ff01a60c3c48282b70abe12242a7855d0a1a15a41a7430f9282124c48e8497087e113c1768be10626244c24482b906e6153c270834e81a716e42dd8493123a2504227865b01a6035403480f1003604f45468adf01060dcc482891306460c3a37fc1e9118631440ff85010b7621ec11087cb037216e437f8497087e113c5538a8701ca05fc273865b027a2a9453d80830016047c482893100aa094c178450183d2230c62881ff0a0224fc54bc1d9043d140643d894108de14042afc313092e2aaa280c08109262474244854f0aba14042af8bdd1209157e04787cb03f6196a259c4b30a0d139e0bf8c0c83d307a42738a97092e157c555c3931251157e577809712520d042af81da89cf139c0f487cb041e2aac556812d0abf124c48e8941089e07642af893e955b125c21f844f150e039432d8083120a0bb419a89289557311c5568aab15db0864107455f842215342b0855f17ee15a61b8837312260c3c194892883d307a4272c1ed0f6507a60f584e503d22bbc273cc1d01de2ab20f4c1e904322aea0f4c1e918ae124c223844f152e2abc04b8aed01ae03c457f81ed10760dcc4168c0f108d035e022849301ae034c24b801b001201dc093816b01d513960f687e289c3157428641e983da315c62c886103d2124c41d846f092e13942778569094e0dc41b9882d108e0c9c1c641e9834613842b08515092620ec23786ff092a06f40dd80970266215c1ea83dd109e1fdc62a8be90ac61574273850d03d207bc0f8814f069e1d143188179086a01441d6823b10153156249883b088e113c62a44e1892620ec2378447089e13842af81bd094e025c62ac37106e620b462a884698b311bc24b81ed090e15342b0855f17ee0dc41c7884698af07b44314c55864e0c2a2a8c5530aa12a5e557812d152d314e54a812d1559313e2ae85008dff1bfc0f686e89187085c4618c4f1281314646b88c391860804103898e9187230c1018886989f081443d4c4d81de0852096c0ed0259312e022849300ee037406a4c498ac2157c5fb438387062952623c077183131160f68608988707c43b34c4183b2075c1074c3f842a074c1094c3d8ec207b43a24c3b83da1d2a265c54b099530e6035821496032b6c1e18b00982f10ec60b8514986f00bc0294c358086009c0294c33881a1af2618c497185f02a4072412d808a04b225fc54b097d30b60c5803d038204f2615c1c1041d30a61eb812a984f074c1114c258ab61312611c49502ee05ec0238187020a0582610c493183f01140694c1d841e306e10a8181044530462288447007600f40e78c10983303bc6024c178ac2150a609c5630a571574295412d8926304a094c129001604b260ac045182701ec06b4c1180c6019410a4c0f86520c2a606c1030279302e2b3853f884612c6258853e98130dc41c744af8aa212bc29e8422980f118c5f984a4980b124c601c04501ad2ebe2318bae8423118c243420f842201a410744b78abe12dc2a684869803063c20f806b042512d625a84e4821f117c1908490821b0434087845897ff141c24484b38966155a5fecbe917e72fcc2af4bfb8146073a5fcc46509092fde23184a697eb153c26cc55d09b12fce25b854d09112fc6238826705f52fbe23d845b03aa12425f6c75d03da1d025f5c46309110426084802097d311bc2534be78ac213825f2c08f01c92f8e15c834e97c3117c15e832306da023c1764bdf83e61d025eec2b705b52f6e30b81fb0e81151e2a3843a8a07154c2814bd986d2039a5ebc2fb17ab13fc284c5610a112f4e0ca806e97a311342208bb8979f0c545e6c2b505b113d6004801d04b9130627a853709812f2e030806700410426083810908b12f26154806e978f0d9c14f4bc586ce0a8a5e1c3ed07d211dc2484bc1807201025dfc039177b09f4020430f888e0c2c4894309861e112c184438394de0d2c53a4381870601ac1c04bbb889e110c5dcc36f093d2ede0c4815c87ef0a141fb4bb5890e0ebc5d9c54f0a2f157428b4bb1850a0d4a5d7c487094a15345d6c5610abd28364f6831714192eae33981f111b12ea616082c30041) (ReplayFast.packedGroup 6 0xe3c1878a9d160a2c1c17a88a7121e081c508430f8a1a0f3c18743f182fa14345378a61079e0fbc53b41e983d22b22187cab907de2b3a0f4c17d02fe296400081e9007a074c0ce8421181a058c05980b9008206d4286812d092e124c2238495089e0e4c1f8886d04fa04fc186829d09d203ec1c0830f0a22135c29c843f02aa2bac57484a1082910fe55c83ef18d10fc61e7817d95822504000812d08a2111c0e88a5902fa0fc410f843f089a114408a803903d201040968045089a113c13f827d017e08c403b802083d300a40f4443f94b20314069812d092e12540158bbf053a10fc57941e9808a125c24981e887e3296401c812d018a034c24b849501ae29ec013804107e209f414e8ac9087f22046418285159e13441f781b915a50fc601c80270082011424b849503b20fc40cb827d053a015a1f8c0270072010421f844d088e125413e83d1077e0f9a06bca5900562f0406b806914f605ac0cd83e102510c3e261809900e22a2a0bec183000204b4228844703a2296406280d3008a125c249849507e205f40b0829f00360354075830f016622045798285152a1aec26843f1830600040968451088e07441f8821f18c11aee0dc8ad489a3134443f43f1830631845648a5903062ae406280d307e229ec35d842903351aee01c80270082076405c80b303060314069812d032e106c20c806b184209f41eb805109d21bbc14286bb03720a4456c46bb892622c437888b30f5a1aec45646ef892e0e4c21f844f05da1bbc0dc8a8d15ba2b6416b89c08ddf1ea4377889d1132227c35dc4630a67047c5da44e9892e0e4c21f844f05da2a1454f8a9905ae0a444e0400180022a8a1e7c17f079e318a0e5c1030255055e04e807e80032aec5608ac9115e22940e58a59117e05fc01e84970926111c22788bd08422b3c1f780010ab613a4299815708261aec1e0813f0016010413f83930702230e051830c917f143455c415783ce05fc01e8217032e31b40ab81b510da002c28048bd82fe125c2498447089e067410f80ad01720e4c1868380915f22940e5817f0552316a452cac1039614344528ae703ce29bc58384970926111c227838f18f2245c1b9890f060e02bc18848a58396125c1c7850d15722b340f38c7e9137011c5db48738312107a438c03900560102268c4d10406227a35dc1e70d7521b61ed80408397072c55d472d86520e4a0e5c1cb15451aee1f788c28b730cfc1c944d1892621ec439828510d9072e2dc806b18ba072c57e8acf09a20fbc39644d1888e2b5c0358c5d159e2bec1e18a69089a0f4424b8c25126e031c35d8aef016603920e5c4470b7201ac62e844d07a201a402e845103962b6c5848b0109a2074454e81b910f222f446081e704061034573888514fe22fa268c49701ea0e3c58384a11471072e2dc806b18ba111c22683d108a2072c0e8887102fa2b3c2688ab703722a6c0f38a9289a322940f384d090e3111c22683d1150629f424a8497053e22bc515889a839716e40358c5d08a2111c07a8871015a072c10f8adf110122be0dc8a789137124c44d88ae94570f0c540489b917a0a1444d45b98b7225060be8a7a90e3111c22683d10926297c53b8a6d070628ac53a45b9951e21c45518447158e113c4a08a6915fa2b3c1f78c2506962bfc57780b9061a16e24a0c44710e211341e88a8f1546114456381d103ce250456d8a9d16122c040dc887892832a3c4388aa308a2111c56381d112822a9c2498447089e321254dc1b915362a846418c5e954f079c2498aa7123a21cc1f78aaf15c12a9e0f38aa715522adc557c1b915362a8464183c318e52aa60338497092a21ec142886d053e0a740138bbc954f297c5298c7b14ed2a3e4388aa308a2111c56381d115c62b4c54981b9114b11342238ae507a2319c0f0887890e311442238ac703a222945578aa9154e2a3c0dc8447089e2c0c558831115660be40ef8870914b2b1c4528ac11606322256fc34b15992296228844703a22b8c5738ad3152606e45498493088e113c5818ae506222ba417c834b11492b1e5638aa29283079c58583ef1282128456f4b0b892e2c2c1a5838f18e92b1e55c8c8b191a2b1c0568af2958f111c645844d157232341e88ac715ae2bec56783c307de309449b80c718621aea563c1e7088e11341e88acf07de24dc55b83c3158d31d62498c74991b11342238a5f14d229bc53b81e707de0f4462f8a6c99172a8c62e8ab905522b04644cac9159a079c24b838f18ff0d2c63f4c8786962bda29bc18318c112ee29b84ba98cb314c6328219039d320e6418aa0990b0e241c283290619320e1f78a9298cf2bac1e18ad2984b2b5c5678493089a111c1e88afb0786289a279cc2509e522066338880990315142914a2b89420f0c5154c7f8926245a63ec49709260e3c5118a1d0822286a53fc19702b90a2602482888e5b29fc0be8ae2838f071c10a4325864a0e4a394c493051b012414647278e4e1ca4208872c98f706e4268c3ef10f5131601e817f00dd000626284d103ce0002581c2a918b92b7e56f8b0b089a111c58183d118bf0f0c49b417d82fa317a63bcc77051931e624b838f125d31de009806e82af050c0cc81b5042e0822000c3ef02b2055c00081fd019131d60f3891698e7113422383d1126d31c6226844707a131be035806918b515162ae85450875)) (q (ReplayFast.packedGroup 6 0x10c0038047002e04ac0bc44d58086011426a4ad988d2121a56bc47d06192b561428b5c95a7081c5d74acd8092010c14f4ac9823a2b1e1cc83ae95830a141f94ab9809201141af8ab8957f05441428b9516e606e45c84ab9857e0bc22c9c1d9156515be00380170255156624384b50ab115ae2c9856f03e207b42b545b78092011416282f08b2715bc2c581ed0b25162e021804517b115be2c5856f0086011407383690b6d2ade021804501c52ace23c817c956311e4197817c8b1707ec2c54aaf830a042c09f4aa982fe2a9a089c03100ad0446088811308b12a9e081813e954731242a64aa187322ed254fc3b5153b2ecc2434a9b80760c2254cc29116ad2a560c081989527062c09e405b85d6100c202805a950301b409f800b1781029e076807b014d29fe1038bfc94570dbc02880ea894f11ec2538a7f03d607c40f681ef15022a54549862b14561cfa54ac1ed03e207ac23d847908ee118422587e10fb2187c3d287dd06d2081c0d18341071a0bb41b887d717d20ad43f18563073a1512540c7e90e9628ac31b4a7f950211ec2538a7f0f8a2a4e0ec8341017e087c11180f3150b060410a4a8194fe129c23d81fb150228ac5424a8183f207ec5468a7d0c1129fe53f81f30f8a29fc0f981f714fa187253fc8d115261ee2253ca7f1502129c0f988d114fe2a0425381f3152707ec53e8648894f2a5453f8a811526129c040847b08f2118421e84470f821e8c3e687b9040a103c0fa81f7094a1cc430e8563011e313c3df82b50f8a0b7c1b4849f080e10143de823f0f8d2a5653f8a81087a111c54a87b903ea07dc398861d0802127c1b487c4952b29fc540843d088e07ec0fc81f30c921d44200849f06d22342549c8dd03e61f42547c7d103f21d9a546c7c5151707e43ad4a819516076410f847b0446060410a80f7122203cc0ff808d14fe129c230848d01822f041f2892f150224aa545ca7f151607ec542c65503b211ec5424a8b83b229fc23d87c5150b087c1118181042a03dc246839095070d941c94a7f94fe07640f681f108f62a0c3158341043e088c0c0821501ee0e42541c4a714fe07640f781ed08f6118410f822303fe060410a80f712221cfc0cb884d10922a062078c0b094929fe0f681f103d6187c3ee8a7d868229e253dc397075d263e1cb8517075d129e23d8477094e07b40f881eb0fc218bc0ec821f0446060410a80f7108a24461a084ff86d20e32253c4770f9207ec0f9865911aa076453d847708f2244449d808108c2023c10f890303fe0ad416d84ff175a263c2534a7b88ee0c4c3e4892703f6196453cc369072528ae0ec821f0446060410a80ef01e6038c05f80bb00960d0c5e0498f88f2244449d837106e6246c493835d071d25061b281e6926f0b1417948bf881a129245ec447093d22ce15f81e6916307640be44d7875a135c29642658926127a12dc25b001a0992457c0310532089c12e48a786be0afc17648a58a9e2faa44fcc4f0a2e0eb421a82d891330ad462782d89103117424f431181461204188486d89020732378c2bd03d11bbe12682428d770dc4251465b857a0bb22ddc25305d5061e0c382128ac3153c244407f88ba01fa2aec0930385156e1d183a10041154e0c9806e8a97023c1764549832e08822a3c0b701c9150e0cb842c8a830e641fc4539856e0d4a297c1871899149e64083c68a4b00c402a452186d203aa28dc02700a9033e076807b019d146620382a08a270cfc1c84511805a2efa283c2c506ba0dd4177427f805609fc5e0450186d613f622f849e89f70db424f44f986ce0a72278c0f709e11076154841c89e3063c5e444bb88b6127a20ec18f08390d6e25d835a89d70dac24f426b844a09aa115c22b0452116226ac36d01cd12fe15b823905b101d626984bf00e9082626a84eb041113be019812689d3154c2a344df8aa6149226bc5530a3113462ae84fa86b3152c1ac44b98a9612e2264c4ef09bd130e2898506895b144c27e44ab8a8214ba254c5410a4d12462a084f8887f150428d43bf8ac20efa21dc5610a4110562ad84f087e3152421d43bf8a8610ea001c4ad00050d6e255800286b312a40014357830e058203ac07501310c3e01e8500821f11e4087405b8086016a02bc04300ad04f601e813c850f0124143428b80920a2a0a0c03d028104fe01e813e828700f40a14161808e05820aec04702b9057e023815e85db117c17642f389260d62178c49306b50bbe2498356814f00ec053405580860152029c04300a50166021805885d711741df424388be0bca0f4c45f05dd079e22f82ea8387117c178417d88b61242068c04501a1033e02280ce81ab011406a4041850601020acc047131d01fe201849e80bb079c06481590cb61322020c00108a2111c020812d18c90106020805d0002060410a80f700fe2b3c6388c7c80bb2a8c00081810082017203fc001030231bc10a405d842a03dc5768c868083250403f805d14f600042238451039e304424b8041185e30d2020c043004e125c228844d089e05ac0548041022a039404e802100aa090c118407f94ce01764a0800103020864109806300ba070c24b8451089a12542278a5914f6009c2dd804101660454072807f00420154121829c80032aec5608abf000205f401e81e90a02006c60280f1088e04b422780c501a60fc405c830b092e) (q (ReplayFast.packedGroup 6 0x119c17f45a186de16820e3c1d915cd03ce07981c6879708145f440d58926035400e8c1f00d60a34077800080fb03c403e429b87960a6a499c0271781214e0ec8ab08bff0a2414382bf044e070a2f1c08f0385177e19883928bb714b42ecc551090d175608f83ae863f0c7c0f345cd865a0c222e3c17f0285164e00d80090255160608181408afb115c0e744b385520e1607b8384891f00cc04a42ff862e0ad417f446d88e2119c2368a46884b0d544db840b13790d56207840d136501f603e83548833183c30b823f0c21105e1d380208697214c0f6893280c7118c03142f985f20d2c302811f0c2d0d2e08d811d0c590be62f585ff024217b217ac36914c90b9e20b806d08310a6e2248441089a114c086829782fe04fa14ac03100a5098623283971616121a0a2c145090d004601d803900222c6a033c36f01d501960338065084a106a031cbf30945004613682610022018c19a857d05ea123c1308295096609b41a54063891e004413082950966018c191826d0afa173401c8b0f0536127a031c2e70072019c03185d505f20e1c594429580260a540338286852b098400980670e520a5414b826d069609822b8c12705d512ce0328063187e0002008c01101022d5a172c44b08ae074214dc013000a0a6c172825c891f177c00843bb8902074217ac013000a0d9458b42e988a6070a173c039164d098601c8b2504de2c9a008c01100720984158c5711689098617a8011016e160203fc5550915004617a826d000a004c008825f077600e412e82e714a20b941a5401180fe0bd405b80110072294414782b1161a0a6c2e34011896601fc01c82f5091e004401d8b1105f209b4009800504c2164c172803914a2173417485e3063a1762259c4b300722c622c9c42107d912ce03f80b705e90346259848a80ff0bd401c807f05ce2c5203fc26d01a200e4533807e8697173424f40d184da0bd4008803914ce1274009800505ca09742e6836101a20a541b38b4716420d2c2ed459188ce122217ac01106e20e4417a8371072209cc1b88a9b007600e458f82f90ba90bd61b88a9b007600e45a98b1d05ea1752174c593093d00462c88011162609b401c8b2b16a609d41748b4e965700e4136827304de0ba45a84b2395460842174c393002600141748b1786ce0972532c401093d179601c85e514c51736009800508be11741304591962600e42c880b71695164658980110b2209b401c838b04de02dc19a8a6714ca17345a145e580ce00f401c80130e5217460208a6e8b23164458945bd83da16f203fc013000a098403f825c802300445898039016e2c8a2b8c26f168500462b88b2b0022179401c85d106362c5c598c26f16a12c5e00885e50ba20c6c1198b1709152cae58985710022179401c85d106362d4c2c8c0b7177d15c6589808f0ae207ec2c84b1797ea153a589c03916252ace2428145877e153207fc14509b5017607f805c8cb7114c224830c8bcf0fb41f5839f05d515ce2cd81fb0ae517861b5865a8bbf00ec01c8081017517362be849e8b8f117424f840307fa17322d2c46309451686203805105450346031800f177203422cac35f093d164e009800507fe0eec12f40118022164c2ca848f00720cbc2ea85a507b216822d2c0650072067459d45a18bc2099c5a245958b2600441a18bc88b270764008833b00220d0c2e385a107aa16540408011065e164c2e88011062616922e4c397075916ce0cb82228b4b17542f082b517e22f5416e45a180260014008834304c200e42e385d10bbe08f45a14595807600e405d4593807209bc5a2458180722c641378b168aff163c0f685b28afb004c00283bb04c100462bf8581156607640eb857d00ca00f401c800500222cdc2d2812b16622d040ce83d90bcd16062bf803916a915fe2c0803d007616545f7859303b22acc5c9817d17462dd423b82f70afd16562ca847b03ae05f22cac5a10b920f742ca45c98b42116c0328039002600142d28bc904e609d45368b4f04c2097c1b58b3f033a10ac24f45a587aa16922e2c19f181916862d0803d0072001400885c507ca0f7c2c7812b0b92047c59545c580ca00f401c819d1665168601e803904e62cd22cac5950b4207cc2e245a1826607cc2d045e78b2a047c2d381330bcd16562c381330b292ff6033806300760e1c5fe8384981b0e5c53d8473182d175e15e830c8b4b169409985e08b470f8c095457f8bae168c099857e97fb0b141864ab380ce018c559838697eb313c170457d8afa07cc2bc4bd986c6127a2dac5b503da16422d8c1ed0b612f262e081f30b1d2efe01c8b4489d70ffc275427186c603aa134c22504e209a25dec00d0026006400f8ba903d1071e0c581c686ab0d546014bb7845e11625cac1f30f992e461b3838e96e7039c29080771805143e255850e96bb074c10f4b57807600e405e4b0b8a9e145c1d64b098582097a583c43703652c1611e8b0387320eb2580c369071d2bfe11d83ac886710cc21f83af085e10dc2438bf5036510ce26d8555036610cc2434afd87e6304c2514afb959e063c20c4af3847a227a26bc40d0732135c1f94aef88160e741f94aeb880e01440bb4ae9848a094401048a7866a229a573c33b02f92b9608e83b495c704cc293432b86562aca1f8c3f115c3130c16c4adf87fa127a56ec36f053d0c2e196830a95b7) (ReplayFast.packedGroup 6 0xf1620583c49a1f0dc41c84d0d98d6088a685c1f9102134261a088b09a0f08f44ca4d0584762b92287c2b70572278a20bcbd304450d461f9850f06a10e9623e8459074a105a508c317142132de1cc8cb68913118c244407f80fe0eba65dc2330bb11b5637681f90da932ce0fc882289d3067c23784e8995b0ffc151407f887e01fa559c46915652ece2428bb3158d31de65d8834981b0cdc3f9404d809a019a3b7c76f19652ec60248c76947f30345d88a3e8243048465646cf823e1b3a3cdc79b03f22152663ccad03f2331a656ccad0e95340e1b78cd499c707cc67147778eee1f92680c1f310a933fe1cc83f48eef07e43bb4cfd873a11cc2058cfb82660f1a67cc0ab01c908b6153822d051914e629c8cf78a1e0fca64fcbe703792f7e5ef8c9f0fbd326e11e87ea8eeb1dd464d476b8ed61f5a5efc1f517bd1da63b481f90fa933d661f83b499e70a0c57745db88ca176c5774cf1854a0a22677c2c708b133b62068cdc99d70a0c119829c99d310342524cb5855a26a25d8c40b1471128e206846f094512de23184b719c10d6e1528286834b08e45e74085834e06941ad808489a703f41ac84d302a50eee05183ba96770adc5d844c78016007c12e4403898e32d216ec36f0806013459d40d181a20b72673c19f08d206ea507c46510b927be51082b713dd278642587f30636205a450c8a10636223a2e0c9330175163e2e0858e935b278450789ac93c327844f783191331283e18b831b133d17060f985c0935b26b418a8a0e9183118c23484651181339639d81f50fb1338e3a381f50fc92b7e22e8ade99c310342d245d986da023c19c82428a7b176429e4cdf86e6169266ec4af04211dbe0fc81f30edd0d4e062835299b7100c5dc4cd9844e0a2a3c8c1f90f2110ce04084328eeb07cc3ba4cd7811e090a66ac3ff0975334e090811f0da132d665a87e699a311fc1d38458999f0dcc5074ccd83fa18da665c36d0bc53326229844b199109561b5804d04aa0a8a367c1210d9d332609c83d0998f04743764cc597661212390c11b0e41330e19c82ec89bf14b426f83c6845f0ff4144828b054e150c1174cc18802150a65fc3990a661c1a64ec4630bb6325a54eca9d1605326e64e874495c308f45828ae10a39182e15a8a088ae3182c2b846c98242047c36445718ae2326a305c1f303f6182a30bc1fb0c2d1de664a8288898f07cc3bc44b98192131c25c8084996732cc3ee4cbd882211ac2514ab3833e2aca65dc1f90f1d32e611f889e996f04745da477983f21de265ac1f50e9132ce0fa873e996332c40f981f90ef532c63a581f50fd132be39c81fd0c4932b608f86d4995707f430d462d83fa18b2654c43b0a99329e1ce8844994b0e5c2328bb49947067c23983be994307cc3164c9f83f21dc264ec1f50fc5323e64787e88c1707e43054c9b8c0a07d430f4c9988ca121a5dbc409085908b61168bb6845f007c006822e992b01b464a4c97873a10441f9457183ee15c2308c1f90c211dae0fc876a8c2f07e430b477583f21dd264ac199177d15c60fe8732895b12b4149422f845e089c2b84c9385d60f8412e4c91805e0152647c4110fc132360f9862a991707ec3ee48a5913e2292644c62303ee1f52643c11f0be1321611f8bcc99070adc0a24c81831e10b263fc47d07a131f654d8c7b83f63162617c1f10c4119d633a8c2e956331ec558455d86d609542ae4c7b83e607b44634c7983da23b22e0c0110b8131d60f688d898e707ac3e24c7183d61f22637c7c503d61f72484c1ed121131b60f688d091b707b446d48dd83da2372634c1f3119f07b44674c678f8607ac3ed4c6583da2472631c19f0365092e12585a098c307cc4b345cd8146173262fc36f097512962378205094931762a9842c98b707c43144c4988fa0c1a0a2c39d08ca05121fdc39d08d60fea61fc4c30a39159628783528aa315442b24c35863626a24d5c31b135530c611982ea8ceb07ec0f98674985f18d40fb87e6984b0a9c20d4c218a9e121a608c54f09152d1e6088b46982707ec35e49fd88d6103c25149f58732175201bc03f006d19c64fa89fc8c6319c431849f5881e27d2608c1fb03e619da4dac40d082226d2606c40d082228d24fbc40d082227da42cc40d082221625ffc315104d2fd6164845897e7227c2a74be983f619b25eac1db01752f26006812a977f0a9c2164b9397fe0b825bac1ed127d2d0e5a181ed03e6232a5a1c7bf03d61f5a551c1eb0fa10fee5a183fa93f7102c4fd4489954612221e2c26707890fee1ce841107f52c362068062937308f45e745698ad22c321aac35513712dce2068c0696a318cc0fb87e4968f18dc0fb87e884af095c5a2c12505d515462a88210968713a42964b3b84ae0a8a2c7c0110b1d2cde2318bb496272c5c589427b817e09ec05d4b358fbe07dc3164667966a07ec0f98666966b18940fb87d68c6318c40fb87e296671f340f886329657249c208892e96532c84592c1fb03da1952590c7c5163f07c43154b1d9636193e0f681fb0c9d2c6e31281f10f7d2c6642c841110c915a60fd8568962f07cc0fd81ed0c9119c60f981fb0ce11ede23184690f6d2c563e381f10c592c4e5858b1183ee07ac30e4b0d8f9607c43184b0b8c3e07c43dc4ab18fa607ac3dd4a9b8c4207c43dd4a7f8bca127a528c36916e526ce2378a7e85ff)))) (q (q (ReplayFast.packedGroup 6 0x65c0bd40e1831e085202ec28507f5004e009845d07fa01741b6849f0926113407085bb045e004c22e83fd06da127c22682eb006216ec08985b300ad044e009845d07fa0db424f89330a85038622e83fd00ba0db424f8be5089e0db406e83bd0385017600983fd01b20fbc457836306d20dbc07080df00ba00c412e801f03ba044a02ec3fd07a624cc175845507420e8c0ee805d043e088c0ca829b01860d145fd80bb014208520eec19702ea06be1ab822080bb0a2c499815f00ba08642168bd9031e01ac0b2c1d3042901761ca822108520a6c0e9805d017a0c4c0b28311035e0774460cbaf11432cac0f681ef0e7d0c4618289df0f410c1646084850a9e313c49181ef062106be0d781dd8f2e1c9408d884a835f2304108854f0f2631dc15b8545035e07743e2416596f62cbc058c1df151901760e98097016201740b288db13c20c1445081f90f2d228646d88c1042222842a6819f193d0c1655388b9040e24b20b2cb39169a05940ef892e82cb0c140b281df0e610c160b281b103be0c145b6405d80ba236c4f08b2f165a2a9c3cb8a3d02a224b2553c8a1040e2a2a02ecb8517062e345b28b7700ba2e2a457c3fd1266117424f844d14ce0bac45785438002086453143ef802624cc1fe845d0a860da468e8a6718d62a9a0aac3ef02a9150e49983fd08ba150c07080dd093e299c223844f016e33e453987e9861a26b22a1c3d3002624cc553836f0fd2065c1108c5307fa16cc0e9821500d6107c2a1479f989e248c0f6879f10461ff411c88109247242c49188f3097e23f2636cd251095314e0c78cc0954f00bc1fe845d093e2a9c093819714c52a9e0728aa3803e006c2498c03183201ac511c72900011fa601780568c171fa40f98aa2845308a451145e39752178a118c36d17c9041e1b68cd68027182c1b4801306260e4a009c60b00260ff422e810705d6113468e41078c1608c41e9893307fa117401781270036041c1b48d1d14ce29cc55381da9803124c68e486d81462fec436818b027d2fd606e80c286b70d6c603840297b3063c20f4bbf88ba0a1a5aacbaf040607d43ad40cb81960392305c2310edd0d6e0f581f506090176039805c8463004c1e983fd08ba01441188b5506d23474226849305d60a2c0b58bbe85e70584178c189085903361b180cc850f124c5ec40cd859a0334143835b05e10a1e1b18d2905e60a1c0668bca8a1f143c30589e68463004c1e9893307fa11741d082eb04622d5468e8a6706d200740ed8393154f111c2a380b1183230140e88069154d2efe115842c96ab03e455fc1f318e528ce5db8bae84630ff41d0801305d605ac028845d08a208c424f8363177e0a22118c4570461288e5d781f31a69004e1e9801293bf23144a28a4b13be2afc51948d788fe099422c48cb840621aa43dc7291a391e7e4118c3710811e763eb81ed11951e4e40b81ed12010aae3e7815110c1004e499801300620aac02b8299033205fc2e8836f15bd1d7e2408bf486231d9c3d0879f0f1a1e4c3ce874f0346320a155c01305560a64089426583520992155c3fd055610b2182c75f08221d82180c1ed0eb50aae00983fd08ba0aaa115c22b093d0aae018805706de0aac036806b04260a9a155c03100ae0dbc20f818f054f000424f4013877a004a132c1ab004106360c6813e84573004000401380a20ff422e8013115e089c1b68265051508a60f58b2a81f331b43ee409f832604fc2e8849e80270ff422e88d702ea004c1b6808f093e000462980e480270ff446b8175032600c402882a71266117412e801f027e174468e849f01be03841b184970062014412e8229002624cc021822b06e20aac03780f9013d08ae1158345135a0e045aa422b8466288c1828229003e13d418883011a5e08aa182c3051a6221ec4c24305860a3502511c8db144534be0d680a3017a0c4c5118d431a5e2604208897e9a87288c6478d4183d624b2647c0631646080c59548d782ce00c402882a7110f0ff4216487b80c62c8c442820710f522164438411110921ee46b841111a921e664787e2860b0844591854d040608145d6887b197a21e2180c301060a02f2595cb2b125134fe49f8411127121ce49781ed10990a9e1fe82a7085205d2153c3fd08ba0624439816100d60a9c00f8187000213ec12e4d3d86da2ea4010808b05d91bce37981eb03e61b5a379c6f30db11fee47881ed0ff534ee1b8855091b7290446d89f0813f027c0614d399a6207cc4f0409f83b6027c05e4d3792122082699c0b501c52fee2408bfa81f30d1405080f91a66083a511ca2309162902511c54f189e288c61b89f09a6b080c3e24d3386220d12698c98512ca0c6c4a648db863626ba3f3c7e703e607ac3e747e791b61f9a56ec05115b923761b480e48fd323743f44d2f8aa22612696c369097534ae1b680ea8a330dbc28c4d2986c60bba693c1a1033e21d22bdc1ed0af534960f6892c9a471c940998a369a43119450a4a0f890e084450746f383da1bca2d2c7f3100a0ab442445518aa216924b1c1f312c5347e1028c069a3b0da424f4d1b800a004c01c8263050134664a4831912c5345e3e98d1587322bfa1fcc14f05060fe25c6cb85171a0fbc5c74d1387320fca5d8c2a71761344614289c6940f0adc15a8a0699c711a454e477799c61dda257c40d095e2faa683c23f1a0d) (ReplayFast.packedGroup 6 0x20400180bd018603d434c80fb08be07b443740fb88be028c07d469988be204c05187aa81eb0c4c21e845b08be110c07a881310420c1c2348371090e15345d6882317ee081c3df40f581ea116c22f890881eb067c1898081000602f404b8469090e15345f381bf037a07fc0da80c3017a126c21e845f088607ec0fc80f5060e029c67c869881eb116c06181b503b6088409780bd0ad600ec07a87e912c6117c2a486cd02661e2a4b1c45d08b60f9a3f4c441087a0f44154818300dd03ee0e989628007000c16b8313093610f422d845f08862af456180ad04fa0e4c3f44003955a27a4556831308ba10f422d845f08862af455a80ad00562a44095807101f62b1418689ad04fa2b0c0118269044a000a556c31307ed27a622e845f13d21c6408f88169553118c2768c20954f305c1d64a958f76188406387f0951b0e5c6514a8783e625ba353c45b0d4d1a9622e86a510511a9e418845b08be278c04186a694f7117435746a581061a92511c6e3010617f2510c2a9060d15961cb84650a650fde24d839286a30d4414283f7086a15921a8c28506a128262398cfa89f7117c27d425386d6094c0f34105820a0082452c23911490bbe1b082ee91870af424088c28b2b117c249859480af009c02b49ef8eba1cc408f86c693d7288c113800093bf2c1418d8cc4930b2f3415a8bd688370aa420d492386da070a18fc2bd063d23f624d80e4831306240b0441b831e106a466cc590c4113f61b284fc9183120c1f640d581aa2952459c1ed0ec5061632185fd02661ac2085c10b030a04f214dc29b15520baa457c40102e9228605180c09133124c1b184ba8acf103c56944ab881a2a741488d128413083410d41e58952159a0a9c2c9061904060f281010412054a0a7c399087e12ac0a783ae8f0b0c5c3c244ed8a2e313c1da81b105bd000e27680028b7f04340a0426985ee09a22dec1d3039d166e2de859a8b6316fc2cf458d913216c42c6489983e607ac2c4454b86da152a2b6c1fb0ad921ee1b6808f198515de0fd85768b7f07b42df453d8a7a108a3cfc5170a5629ec0a7ccff022e053c0ba478597d622642a742e9880a0ba41754779881e337228cc0510a31095e20382568ebf07cc58845e386be22ca277c47b03ae13ba084c02b0211163e0c8806e8a87145c1da44ef868205f2179c33507190b0e61a89ea854305ec0bc819102c1064e034806b08350496021804905410416132875e80bb02740e7401381ee084a005c01307fa002c1b6878507a60172058c2bf0586300a02ec05d0b1e02c400981050326048c00584d5024a0db42f1415d85160002082c0b10016004c1b6824907fa11741de817902f6127c557851109260a2c2e8400b87a6004c005836f07fa0a8c058801309de002e1fe80130162002c0bd8177020a0bca04fcccf1441002e0588013001605740c980b10026027a0aec15d06d201746a0898482bb004c1fe815d06de0a8c058801302ba13be1de836f07fa11740c981af8bca127a0aec0b1002606bc0ae812307fa0bcc04fc12307fa1174438809f09de01ac0d0415d83260ff40bc804708ba0edc0ae8a87093d11b61d1815c845314445a441af80ba0d8c1b481af01f20da411442f385e605da0c9c3fd02f205ec175819307460582201c48119dd055e0438156835f236c3cf8c10801702c400983fd0016007c1de81ae801702c400983fd04ba002c09281ae86b711b4690422b902e30dc41a41af82f205ec0c9816081630174201854304560c4c058801307fa11740d78d1d0bca113c4a041af845601740d7835a8ed707ac398435b95620c6c3b542a79a320c5c18d894a848f2f0405e422b87a611741fe835b00ba004c1158bc5178e091c64a887a845711741fe835b18020ff402e8779016201741fe845d04560a9c216479786ea0e323c7c1ed11f91e1612982a2854f2a54153435b86b60174201415d87fa0572250c0490f090d6e02e83d3196203e4647835b09422d523c0c1ed1199150e02e876e8333017c0cc44ef87fa117424f84930e520a2412382a2835f07cc0f581f50e61068624f8aad01cd02c61b683690162017469c40b186d201741b7836d06c632c42a1840280bb004c1fe845d00ba0da468e80e701d602c4623854880bb004c1fe845d00ba0db424f81af07fa0db4058c45d093e11342f281a105d5017600983fd08ba02c402e849f034206be0cb8c230441068607380eb154613ba02ec0b1002601741fe819702ee048c0d7405d83420172182c0ef180501761b7836307a60c1410f81ff00b90c161b7836303a61e041828a408f030dbc1b187808f1328246888a168163004c1fe845d0162127c22682eb0bcb179407380eb008a2a8c03b8c47006a00043c2c22700411e0663685438a862a322ddc8e7063624022a1cbeb0a9e313c0f787890f0a1e0425f878e87f70a2c1d0822705d502c61b7836307fa004c08983d30162087c0ff805d03430c044f0405d87f6068451e892d0f2e017442541a19142301a058c013016227841fe8113060101764f789d5146e28840a881a100b90c060fc83008163004c05883fd02260d8c1b783fb9482122c2a78c4f12460fbe0f78c3a8163074c1e980b1085208840cacbd9031e30e20aec00b003e324a058c3fd0026044c1e98c6d118222840ff80b1044206540ae8b5e862320fc0f689208227)) (q (ReplayFast.packedGroup 6 0x163c3e081f10c4d163e0fd81ed0ca115f62348463115113ae22f84ea812324540f68830811302240488020883b11ac20e447d88fa258a004c01b0011078619c81e08a97058c3d544f987fe13e2285c197115d0d6e19188c28413074c10441dd89060d6a089c401022503b60768c14821300e408440cd88020772004c009019913de0478d2a86b7118c1ad44ef86ce16e2225c1a919a109d6225857c84e709d41398b3084eb2d4c13a8b4e89cb09f42d044cb8316050a25fc3390ddd0de65f9848a86ef100427d433d88ea099c1cb81330791018e0318846864b060c11040458802065c0228112863f0db418f42fd81b215a2127c3ff0b290786048824f03d1053609c811480c7018c17e81e110c23424318406380c6217c0a6837103c22184431847705f6215a17ec1e114fa218217dc40f181627f2101c3350a950786431814d06e2165c2cc82111646153c0ff84e10f96080c3f1822103de07843a282fd0b1e0df41bc82fa85fb05341b8837b06ee0bee4168be310750bce18d84be837311dc458414d80c6217c1c7851306ce1fdc156880a82970ca418440638ad2018c5804135847e321461f83ac82330d941794063867a218427b85970b3216f4216806302321fdc09a881d062e20b41bd837d064a1d9209ac06306262a0a08cc06306260cf44308319063620b4285881c80c7018c19e88610b3615342848bad0aaa13941b886e9026a13bc1bc837d023104d63748063067a21842cd854d0a122eb42aa84e506e20dec1bb8119905a20ec431846705722fdc17d82fd0232215c1e1814a823310841e083d30826213c29a84cb029a052c08c81b9026913be27b85bd085a165c2cc84ee80c70cf4430837100c513be5e984ee8b7b10242de406380c6218a3b2cbd30c6116f6431833d1a762182285c4f706ca117c19e886106f60af443181e7042221841b8854d175a2fdc0ff89eb093d13be2a98774867b0dc419e847910c61ba41ec885707be213c277840906fa0dec27b85970b3234243f181f518ba1d12277c39709de34243d987e3141207941e5433d87b220b42de8333103a0ad419e87f706260dc442b8bf10a16313c1ef89b9109d16f61f287f70b7a0f7c42745bd905a16f4405870186ce0e4a2dec3d910ae099c1cb847115fe145421d83c90dd204cc27787b28b630c6c45244f7880213da2cdcbeb10c513de5558744896712cc5228411149112ce206840f148511165238a4d0816292a20ec39d08220f1a20dc3e10015073e18e81cd86ea0e42086c1cd039e062c086441781560c320b2c1ed0ec90116094812b080213da01ec2a9031e12cc07b80e7150e00f420d804502ca105a1e6c1ed0e010e1e43281ed1285019647781ed0ff100f60c780f70966039c0758c4703fe0aa4544803d070e08542408bfd062610242d88c070b3500f62598a8701d600f420e84291a1900f60c780f7150e00f401d83cd00ca11142de821480cb12cc0328a7e951312cc03284ba950f063c0094a7b85522f62259c36306d212ca213c427093d089e152822694b71fac52bc23f0fd9288e2068cfe94430804103895293d310042ca4963865a0c3204fc09f14810ebe28b84d9160e0eba48ec36b19a9133e2678486921308fc1d6428d880e05ea113c227051923f622584570399137e64b839d09bd232e0cb821c84a70af412948bd880a0baa12fc2ad11ed00c612f803101d522d618b8c8491072a74440c2330b4110f621e88bc904307bc3e247e9880e2b7214cc29919b1038e07780e289cf042c2738178821b043409f426b84de09aa260c1a919923342134c4c104d11eae39081ef03ea1ee23cac883040e23423c5c1ed0ea91d4615c84d68e4307cc0fc81ed0ea11bf61488b588007295c37e8abd017202b45448acb1522000c17b8ac48dfb02cc55e41cb88ba072a373c6e703da1bf2102c203040a21d2385c20511951ae636c86c90e1500b60168bc0864b0da419246b786d216e2353c40115b51a960ff8ce68d33017c0218047033a05da2fcc2b5062e0b6a2b5c36506621bba26bc28519ee0d32262c407177103fe07f81b28937100425d4499998a2c0a221c2a3053e08cc14184d687ef023c515437f8926247216bc40511010b4e20282591689015602a817884c708fc58140f5904208fc407407b8d72047c30140038626126c1c9807b0626020400180bd01ea028c41340f581ea01ec16b82630f5e11a422e8843153a211a131c45b00f6212a050c6e31086047439f407b81ea0b5c18980810006126c16980a101d60fdc03d837f1456012c561845d08be098c00f812b14b50dfe22e812914b501ee18980bd11fa029c076807b0ad6116c06181db00761174220843d08861264110830706fe2f4c03784c50306156663f83e686ff0dfc6014499822e116c0ed84990432156429781748ab3117407dccd30e421e52050c2d301f60c4c00180f50bf202841fb808314f6047c51140a181060c4c2ac80a107ee17f22acc45b07ee1ada050c313010202f4050819f08b6030c0ed856b010600ec04b845d088210f422184690ab206f40df81ff025e04cc11083f714b61ac40948c7f1442163a2fcc2d301f603d404182d70bf21a9c3528469023e2a7a169c0810626000c06181d3017a028c24d831307262a1a07dc0f50626126c1c982d305ae117422d88b511722aa445d40f58626) (q (ReplayFast.packedGroup 6 0x7bc3e6471d8326085238ccc3710791c3e4b3831b129d1b960f681f90eb91b4e36981f90dc902de05b821e827f2abc09f4033805e00cc075414b8146052a385c74303de1f22375c80d00c60a1441e43cd83f222ca0bfc3cd0dd504fe0bf813e8ddb2fac2a78c4f0f0a30dc50146db849a17620bfc17f02e91b1e3c087d88cc725bc18b89648cbb32440bb465b8646094a328c1eb03e61f1a325c35d093d18b619a8a828c2f185c0f681f90d8d185e36b81ef0d89177e0f686ec8b8b1b3c37045bd88be124c15f84588b6b174453145af9226018a2d6c6ed03e61c3a2d5c1750eea05da2d3c1ed124906ae0f6893480bb06ac02e44ff83ee07ec3ef4489841a01ba219c08112450b0611f8a9c855f2f9c673429780721fea136c31d0ca100e601c88cd03e200e414b40e98446087c54280f7160100e6074843318ae23a4476839908c600e2074c07d156203a41608c57055e081c134826d0626003a136c46913660dc45c8826d03da0f143f542af891207fc2a482ae8913169c244837116010eae4d08373133d0a7e028836f01cd03a63fd8c7d058203a4166829f03da1ff43fc83ab0626023c01843ab840e13fa14fc29f01d100c601880511a550a7e03e88e681d31fec074829f03da1ff43fc87a7040e0eac27fcb7300c50eae189800f13c103a616688e911c223bc43587bb11e611bc0fd819f0422192c2a7854d01d223941d58313062e16ec471837509fd0eae29583c5113e237c1198519050623b42068d1281d3138415b83bf09da0eac119823f075e03a446f45a9881a14fa074c08101d1169e18985bb11e6003e0078b2281d30dbc07445a38b4621f42d18a21118d168e3a282010e16225a01cc0390f750b063d381ed10d50a4615c8a8c82a305442a0424396c60a445b0403186da0bb412182c10061167e182822085ef0bdc37a458d833a05d22c4c0ef01c901f61b68203011e0cd41c6807d01c9161e0fd867e85970b2c0fd81fd0e690b2e31081f90c19001600282ca820b00140824089800a02221d2c005074915fe00288d68ab700142ad44a1800a12822bec0051a79099600282648af700145744553800a154a278c00509e115e60028bd280df00140374021800a00822bbc005175115ce1428ba68adb148c50445618a56148a267c4bd0cc607ec3e944bd83e607dc3104467928e22d44a5443383da1fca20ac4351211100e20384ba878b32e42b04353823e1712074c0510a3203a41418352859b0b3415742f783da1b6a166c1ef03da1cd2157c75303f21eea14fc1ed185d0a5e32581fb0f750a36203805102f109fe0f6806284db07b43f6426983da1fd20e2c99d1a0e26c201dc23f129100e629986f4800b163400281d9000a00ec2da4011873a0f12002c0050af200142bd400f86e213fa002c0110b6a07142c6800503a600e2002c0050b5e09a42d385af0b0e003c08f843284d316b42d5824107ae16a2007c33f16ad001619f800f06e213fc08c8004801f0cfc5ab800f011e15cc56c854d175a09a42bb859e84d32fdc103856d0b1100e619f803880770d0401cc03b00720302007c33f14f200160078005012a2d5a0e5c40509f507160e281ca84831194205853c839713bc0e5422580a20a320e5c33f07c2346a008c0110afd07161b285de831b185c316874082930db4121414788160fca097c4a91411040e1428c9c81f70ca41c840a181f6028204dc74b106902664d589ec805721c404c809b028e00ac081812f02920b342c0813f0b4602cc04b865d0056045c09583e10389052601581031852040c14b818d16fd026e05a809984fe02640a482cd0056040c09583e307c2045c09781c48133026408182cd031a16040da8297028e09f45cf82f7013609a45cd414982060b342c0802b027e017c0a38097039600e4082409982060b3409f805f0b02051c04b802b039600e404c810589020c3432d844f08ae041204cc103059a1604015812b075206d414b814704fa09b408b812f07c60f84112829f013207740a48c0f090908960c68ba081332e745b38b9900e2008c1128099055e12f420a82408293052439343b988ce15f21c3c33106ca090a165cba90385072610388d8820b100c08241c5853e07740e281c9070e104449e41c9899e103c205872a838b133c3734089811207a20a3c103059a04fc036806900be160414b827f04fa00ac0e58117025e00e43d5812b07c60ee43d980ad0392071404e80a3059600845de83890a262e5c0a384cd8e321c7418b8724828f051c2668bad0f96027c2de47cb83ba133a3d9c2cd02060a5c5b747ab815202cc5b842cd80561eaa165c49308b20b3416580208f57040c61444918a0a09de24882768f43075c23d8ae68eeb00bc09545b9991207cc2dc476583e207b431a43b1872e047c1d8474b909a0dcc41343f385220fca332c1fb03f23112259c11d023e1d2a222c7a103fa1b0a14fc4b308890a7607882a5180a00743944295853e0a5414e447d872e2bfa164c0f1183d01e619680a3017e199400d82c900f211f443647458e1623ca377c11711791ba60ed80be8427084c0c08c808d7f1a8c18d86868cbb120432e4665814602fc45080290129197618688fd031609d2328c2bd128105ce0ce8172821b115408645bd946e28f465e8a408b7307ec332459b83f61afa2cccb330b2f07b40fd865c8b1f) (ReplayFast.packedGroup 6 0x5140fb8667062e189a0a2c0d10be20c5c18d86b70fdd03462f280d10fe61b6c44f40d18632209a064c0f90ebe032404280f9090608a40688777101632c2068c0f9010a1b640648145097e120c11481a51456020413582b511020342135c82f101620ca125c469090e15345d6877504821fda0d2c81f1016208a0a2c6d9010a03e412584bf0c660f841358469090e153c62781a507a605120d2c1f70c4e0694310426b83ee1892125c0f9010a1b6406484bf046e11a4243854d175a153c62784830862092c135880b10661ff40d2882284d720bc399881e84970cfc0ed83d70eea0b9c3fb840b174908de24182298d6e002a064c0f9019212fc11b40c981921b64042854b0906076c125834501b1051e1de85a081b308a42d040c981f2227c336870909061b641a280d908d203e4243854d0a12153c62784bf03d6205c4138bcd0bf202040a383c103b602fc04b80a705fe2de413580730191051e2348817090e153c6278827179a05140a38733834a1fe2384c66d0db2021407c81f307ae11a440b84870a9e313c4138bcd03d61f3423484870aaa12a43848147994e051a384c80919fa1b720a3c4870a9e14ac0a388448cdb1ccc042846901f2121c2aa84a9097e1c241e981f70cda1882399c7050109051623484870a9a14242aa84a90ffe20043f5814510111c261f080848e0b120c20d463383ee18ca36cc0f9010a1b64374c2470ebd1b6625f8c7301f119b6313862f10f217b211bc1f70c55052636d800a810b03e40a4823703e6021441483171031021623484870a9e14ac28b8399153a2ed41198025022e19b418b8909100202141468ce48cdb11a41cc8bb5153a009404285f190260c643f686b70bcb19b440b4237829203e411b84bf166a11a41cc849917660094042c469090e153c627854d03ee199c0428626846f17943284085856a08dc2fc8085077d17960a4846901f2121c2a781f31766045c24c82330a560e640f5854b051a1cca25fc1f301f10a9e2ec88c08293152c07c82a70ebe0c4c234808f00fa05241198a9d10550a9e07c82a700fa1d7a153c0f90ebe20ac23484870a9e14ac28b85e5093208cc0f985d90e09080e15381fb04061f9220ec5f1083a19ba07cc0f910d9119e267883109fd0a9e2f8867319fa19ba101c6d919fa1f820fac36901d6012c5158203066a2c240a440f981f211a4243854f189e07d41238467097e0a9c374836901ca120c0058247054e152c053846909061014515876d0e12252c4b982ad12ad1c2662782b5179a1c24618476d90e22f52384c3950f721512374c469090e153c62780810bf22e4c4a587d9046608e40fc89570b421db225fc36909060cfc3e980810bf21b1a233c79d048f0da40478335097e03940a480a704b2091a0fac469090e153c270851701f2229c384881d0dd207d4515854a83eb0a9c62781f508cd1ba607c836908d2121c2a7851709c2229c384881d01ca029c241833f0dd1207623484870a9e14ac6278517010220742fc839916062b1c11f8957036e22a2384c0f908d2121c2a7851709c2229c4b38469090e153c28b8ac7189e1c243eb48a786d2080c0478335114e0acc0728149018a08cc58189771a1e0d3a383c3e112d61c1c1eb8cfd12d1119e4b38971129e06944ad41f5989e145c46181f508cd230e4aa8d15129122be1198081029122a63ec81f90ed9229613682331606218a44fc1f7191919ae645866a8f73067c3dc487d83f2018a33bc24b00151076099841d0ced21e61ce813304ce0f22436cb171615022e049808b0ab5218e0f98b348e671efc1e287bc8e0b1fcc68a88048e0707ec643431f960608cc1cc84690e060c7c38285330fb91c1638383c50e091c0e1cc87030a66345c3ea47038e0a345438146c98d921ae408e87328e13047c0d887070bf21c22430c6d910f2282242fc931078a23e23bac775094a219242bc7b30fc11ee60d187b8906334542dc477b97d21f7a0a2c2b508d205121fcc83103e60fe43f645e597660e6424c81b7822e08cc1464145873a051413383c9036e0bfa07dc37d01f5002600e80088a33125c2f2417b82f605640bc4027892e009c01480ea89bf104426f401188e200421fcc39916062b1c68a89df0466045c14687fe8073120c01c428d851a0fe428c46338c3e18cc405863689e72a840314431901a1f543d4880b102107d64ef843115c1013e0fa867703fa1dea01ac04f006a0a8a064c4f30191213e206853b0845211e40f81ed120d20ee0f781f90f990cc61988a789063318440c482d905a31d43f2482d83d62e52415c1f31085194632888d303da1f7a40ec9710bf2259a405c40d1a3d1fde03187e119d221723f1c18103351f4e37480a701c91f2e07b8a848eeb2c64031461d8eea187430247c790360c5c4154743862e284a30ec1ef0c3918460fd86108cdb0c5c413460783f61d0c30342d9940e0b6227fc4ff194219b23ddcc710fc11ece0f681f311a91eae50889f08cbb100432e850a8f0b07e40f787c68bd707ec0fc85ea8f031e042f581f90bd91e060fd81fd0d89033e49b80cf06110fbe1f78a8e8ed71dac0f781ed0e5d1dae3a681f90f451d0637287218f8e07bc3a0454b8e42152c3b5873283eb07dc0fa86188eeb07f43aec1f10e611d2e19c85e28e8b08fc4b0474383f232aa395c65d02e91c9e1e687258e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x121c2a68be719ce07ec0c2456b83f6190a2b0c5410ac218b40fd868e8ac3150431685870c5a150415681fb0d6915063168b208a1307b42f7450783f617f226fc46f0c1d133e26f84cf0eba181226fc1f90c39134e15687f2899f18b40fd8614897f0ab440244bd82362b5225cc6650c39128e24183ea89331844657446f83fa07ec39b4467986e1ab2218c5fb186e17da09bcaaf026e1632181c481022a056c1c8830300260742212ca3f1439107618d8c3682e7011c021805f02e501560238054882b0c8c37843f9924e0f2e1d28928878f240c4828907074a21ba1a8c0c706a1068e0d18ae2878b17dc34e8cfd0c7d0eb642f890487572bbc2b08cfc874b2b646548cfc871b0e643cf856c871315ac1f542c193c627e4133899c838b0b040e24375986e270a1aac397078d08164808317121d080610082050f290d1665e84110f3e158a18fc9bb132a0a144d242a985520e2218ccd3f12890bfe17f89f70ce108064978987040222ea17fca0113f627fa160c2c113e608e411e89d6858308ec11e89c48577124c325402980522f02137c46f0266137a135c23b047a1e0a125c37d06f615e2123c47302660a1426f41f58dfa2a645b541cd83ea0732120c18f0e3908d61d589ae841f2cf41378b3e83eb10940fa420394d609bc53641f7881a102c50a41f5936a26fa0f4c40b186501b60368c3883b708f467a89b8839b0d544de41b7844606963f1821e828b145c2958b0319d6344a06cc08f03e903465f08246804b009406887a503da21a2068c1f303d61e8a064c339049a0bac22981e8810b145c62783ad00e710d416f4025804a16ba01dc41509d900962a5802501a211a401d84870a9a2eb406440258076009404280730cb6034406c8abf0652073206cc469090e153c0f9854d175a313c515824b01020f5c06c882319d2207a06cc0d919d21ff40d2884081b320f40d287f881a303642b8870501a10366012803b01a2120c33b875e81a3152c039c02500761d7c23488830ca100ee2a5886d010a01cc01d832908d206dc243403b804a0dbc01d80d109260b5a068c0d1010a0094039803b0906196c0a283d71a62076c06c40d188d20214012803b03ee121c18980d1145507de32d879c836f20b415d860a835b0e6454e81b7158d051623484870a9a0514120897e80e7152c01d8483083621b201dc085004a00ec04280250cd611a401d84870a9e25f428b8881160500ee1948700804b0214012807300760ca42348cb10eee0aec243403b80e615c40128073010a0ca42348369071a0dc401d84870a9a2eb41e58cb08077120c35b800b17c211a43b4803b17bd033e1ce8411141103260f98b5119d22d1a039c20300e611a4243854d175a182c674882c80e7032420284690406121c2a784e1189e02140128329090608a406781ad0cce07dc0f981eb0b7218a403983e1063612f20d6c1ad04d9069618d8bdc81930214012820308d2121c2a78235034a03240f98469090e15345d6820f102233a4406420f88d2121c2a68bad0a9e145c131820f19d2214211ac51717c222920d2c203004a02140d282350cce16e423484870a9e145c1318862846b11a4243854d175a153c295851706520da435b838d06e20f2c1fc820f13b22c144cb420f88d2121c2a7851704c634020d2c401040600940428be104da06940d6ccd90359033e1ae8375019d04be64c839d082204bc2aa4203846a083c0428025065211a433385b904d61dec10184cf063608e4242854f189e30dc16082ad17550b0623484850aaa12a424181db15ea0f4c56f841d06ba07ec3ed420387ae0f8423484870aaa12a4101426b8cce11a41604235804a083c0428469090608d435b800b090e0ca42a78c4f0a5609ac17f82bb12c225b44bd82f312a50bfe4b5895112be0bcc4bc42bb8a9a2eb468784a2828b05144b5426b86ea0b14624826a828b1f944bc8145131509ae283882d19e6215a11ac025041e11a411a895b12aa277c35b8946846b00941b4820f010a0ca423486b704b600ec4b3870f129e08e41c6837519e215cc4bb403b953a08ec01d420f804a0214136823317c2338c3bd84050492073c14581ad89fa069e1078000804b1dbc012889f0cd6009655f8024819307ac0f987be804b00940428be1090634c423481a7090e03e41eb8be1090634c42a681ad0fba03244bf41ad8aaa12a45f08706834f11a44be84870732153c28b81a7121225620d3ccbf0fad069619184690bc608cc0f98a9d166901ce5ee8c371676008c03984b8828b0e7415b8ca2804b2afc2a580250cd503261ce8ca3056e25d2012c469090a153c627854d004a021406487b901f2048c15b8c37077e0e7442b83d7156208e43ea81ed1191048e46787da81f310145df40d18aaa12a42a78c4f09b211740408087011a0b8416d8bdd04660acc21a80d109260d8c2db855b117a045c09181ad074a318c43087e081a31f6c2e18c630ab61bba064cbe10f3900962a5808508d20094064877b0cce0f142dc40c98ca211a4242854f0a2e0c7a012c163010a2f8423485b9090a13fc2a784990a2e08cc233874b08d2126411a8bb3004a12142a7852b0732153406881fb03e21f6c14280c90576069c1df40d188d2126411a8bb3004a12142a7852b0732187c33481ed15660a1415d80c989a61502042c4bf0192021407c80d10dd2) (ReplayFast.packedGroup 6 0x13dc02b80c2801302fc02a8483001601d408884050bce00b400480ec80431634010814d07d5030620285e7005a03041f540ed83a6023c11880ed0175002620285e70492096422e849300122ae415f858d0afe0faa049c36d012603aa079c0010432299a03ac483017e002c1158055036a117408884050bce00b411984c709ea01d414380f310e503f60f6892e81e72fac2a784d1189e0a4c257837480eb10140b1845d1a3a0aec52e851902b20a64530800114de174407e8c19079e03cc52a8a7714a601d40aa4111890602fc005872707de12bc066c0cd00c502fe115805503520e7c25c88bd0a4a00b405f80c1880a05e4023839f117a11fc22e82d304920994150850d0b7a0fec2e88149022102fe25c840503520e7c45e822b0a4a05e40c884c702c100a605180bf065200a406041a98456120c25c819707d5062623f84c70a1a06241e8414d835205320afc15f1136130205fc329017d08ae613805482930b8c24f412f862626b4068c1d3114102fe05180be811308ac0f685b680ab022402a87af03da21d202ac05508ba0da4174876b011301542418089072a03440a4812e86eb018c65a81ed11f104be1ba817e81a300940688395011204bc1bac3c707ae0f12097c12f02fd0a4e04c8375052628ec1428a1e878f0f1c0f686e2878f1bdc15686f4878b1b9c37d85670bbd0d36180834c8457153c627822a872b01541b4845d01a20ba6202849f089a22f4170c51114b1034630b808980aa022417080d10ae60c0420283fb0b72072a045c36d117a022c17440d180aa0344170c08900aa117423684050ae60fec17083950b7234740f683f8872b0f142b982e106260154044819f14f202641eb839503da10921caca3b143e320c51a42e188da0f1404482e1117a0e7c1ca81ed078d0e5623484850a9e02240cf846d05c222f41ca8545073e1174202857307f601542dc85bb1a3a0adc50e83a5143510961eb83c685c316ec2b9805508da101422e808907f611a42dc8d1d078a0b8421283d713820ab44cc442585fe14f2170c233090a153c6278c3705c2272c25789d085c308cc242854f189e30dc1708483036210941eb82ad134110961f582e704f210945c745bb80aa11b4202845d011215cc1fd85b91a3a0f1423484850a9e067c2dd8233117a0e541cf854508d212142aa84a90b860adc4f645c3946228b40678a2886eb0dd44e645bb88d212142a78c4f13da30dc50f45b9889a000445e851114ce2bb453145b78a9e313c48b8c3712010fe62dd83d707f1163620283a30ab6012c15045738ae611b22c3c1ed040915ce07c80548ad707b43ac446d811207e4044846d03da0fbc676876088db0f144598088878b1c1402a40cd83f22a92044c469019a015423683c500c616941eb80888a831c6440f43c5880a018c22e8d1d057611341fd83c5117a0004243851103fe15345378bad0dd60a1445f881088db033423645078e6e07bc3de44cf8e7a07bc3e1446d80c60fbc6768724878b20f46768840819b01542418149004a11b406683d3078910c640b88050fe608e411543c580c6283c2aa83ef0e1612a406743a1862629e21a6c8210e7d04be23680cc80ab0d3402a812f08da2c4c0668498825f01541a6846d162603341d0812f0c0d0e86097834d00aa11b458980cd0a8104be5898055069a11b409780cd0c3904be592834d07a60154589812f07422c4c02a834d07c211a4242854f03f615345f38c4f07a60ff422e82bb078a065c089893308622d0419484cf02661a942a444cf8d221a0411c86ec886317d42f9823908610f160fc860d099e08e430743a188d212140fd854d17ce180c35e813303f2339c30c81ff0a9104be1e9831b03f60f8434085f30d0604bc35f434d8b320d341d083c503f61ea403181fb0ae6117420282bb0f5a0a1428385db0f61141e1eb82ad0f4d0f16323861b0c7a181c22e84050576190414283c50bb619121e2c3d7055a18ea1d0c3a1069a07ec3d743a18c860d361d081fb00aa0d3423484870aaa12a434f8689078a0f5c156867a869b0e8423484870a9e07ec28385550952313c22e834d0bea1a4c0fc8cfd0c1e1a44202839f07ae0aec45e86790d1a08cc20e434d874207ec2848569074211a424381fb0aaa12a467e81ed0cb20e7c1eb83a108d207b40fc81fb0a0e182445e8233090e153c2708c4f08ba101415d82ad0cfa0adc61b82850626343c1a64507874207ec3478507074211a424381fb0aaa12a43598cfd0d620f5c156867e87430e8431580630742141c1d281f10b1a134c40243a180c60e842b583a50b6e07c42c681fd03e2120c2f384050e610e862c3806308d215ac1d283a10b6f188c31782ad07ae18821d0c23303e20e842c6c3d70f910e86243805503fa153c627845d0b1a1cdc3f5840506360aec1d0458d890e07f42a781f100c61384627845d0e62101415d82ad0fe20adc59d80db05bd161e02a80630dbe1ffc1d2881b07ae0ab43f6457383fa1cba267c49903f607e415d84ce8adb07ec0f686388ad717b40f886d6899f30dc30943a18ffe30dc40141e185960c6c24c41858e7a07f43144055830a09342678405117a114c1d083a300a9022642483a5108901560f08055011115860fd86008a8332ac397408986720222283c5070dc506162678b130c5a15042b083d3032e08840ff856b08d2)) (q (ReplayFast.packedGroup 6 0x3c06fc1fb03da198206cc099001e004c0d54099801e004c04c85a70422153c28b81ed0df627d449440cb8662036204cc0cb0131036e0f688f48133026459440c3958e23e201dc5170075026600780130c5a029404c81ed03f6193204cc2110a9e145c0fd81ed0c9e17bc2ea823f013102960f681fb0cad003e007884d014a003c009881110aa01f441180c1847e0e841bc40a5801e015e31b81f10fa1003e007803700ae030c06d8063014a2014108854f0a2e2c0c119852b0732345406085d90ff10296108854f0a2e029440240db806e003c02b80cb8186004c044c4830111030e01b8197080208840ff8a3280af08442a7805700c6032c402851700c62c0c1cc80c2819708442aa84010193065c5db814e814b098c40b405780ae029403140c38a561664060c40d07e50296676859880af10040cb81130a36015c53184fc80af065c613801300ae022e31181f10f79015e58d85b1047e00e413083db0f6233043e4840915a5003e01b800f0026210c02b801309060214044c6b707d902160cb8c26801f004c4218013100e00dc0098057001e29e419f8851055a1fd2007c3690a1615242d981ff0a5e151c007405780262c5201bc03707dd01560fc81ed0ecd00de0658055010a00dc0fc878b011207e436884b903f208442a7851703da047c1da823b00ae1d4a044c07d03f2137c2f581f90422153c28b811f075e0ed40fd8081046608ec1c3860c806f02140658089006e1b8c108854f0a2e2b240314037806e0212044c0370e7d015e19c8056810b0154108854f0196004c04281f9018207e4108854f0a2e07b408f83b50eae08fc3aa40858422153c28b8089010a022c36e80c90dbd022e108854f03de145c57287bf047e141a042c089010a08442a780c3023a1adc0524089810a08442a785170e6e1ce4362808b0d6e0322042c2110a9e145c3c0808503f207ec04440858422153c06d85170109036e108854f189e145c39b8739116a022c00d873a8197004c5f680130f09015630b83ef00261d04231805503f232dc031405580aa0c0439f40c9847e02841da405580aa004c01b86d5018708442a787810da603040fc86df0dba0e8465c40c18a2e1b2c36286cd007708fc01d4099886a13b202ac05501820cd453c809903f2333204cc33514f20262060c05500261e6c25980c301822b94659823f1a15030e3a787870f1a11a411f8a9e818310fc2aa80bf890e07e43db40a58a2e07e405283b48133310c30c4055806e004c108854f0a2e015404c878503f22b9435b80a5814a326c3ff40a59a0a295a04cc05517da08442a786b70131027611f83b48133145c04c808b0efa0c6c57940998e721dfc08f826b0769022e11f85b1076a047c39a405580aa08442a78517031a07e4042cae503fa126411f862280ab08442a78c4f0a2e2f6c02a8499067e02240fd846f010a22d41ae87970e75022617c841907690216108854f09c207ec2378185047e0adc04280db069e0dc428940558422153c0f0849915e60b2a01bc07d097100b60a1818b043900860c7822080270154010801301820e7c45e840501120b4c124845d006e0fec0168511039600045338a6f18560104531408980260e7c06088bd080a0f5c1e9802100aa11fc0c48175033a14dc09d83d0806f124c55c82bf0afd004e01680bf0182004c12684d50115004e01680c1080a02fc0108055019200dc06084050192008402a8111017e05cc0448313013202740528251048a09942bd855b022a056c00940a5890202940a9409d941a198c3d581f301850226064802d0182101405f802100aa022401bc8bd02e6044422682d7117a0e8c224845508a6101401b855b013a055c0e880df06ae05e2044c0c1005a026411980888027028c18480130775022607c8089091503261f080be813300b424180c90132023c1c44099805a0304076805501920434010809906260e441b881dd090e15345d6882d0196182a04cc58b080a0da40828098819715444fe8ce10e860bfa04cc111117a0e8c2248455080a00dc2ad8087013a032c04c40378096023401b4111826e04fa086c021019203b419f839106e220b43058b0d0b5d0416051848104a209142c58265067e101422e83b7061a041409b830281db128c064c23700590306010854a817f00b4241841b07d502660e8835718a205d2016cb13004300241eb800900421b6c016402180aa00b400486b7013202fc202802103fe08ac07c80ed021a08cc06481dd090a153c2aa854d189e12c45d680c0821b10140e982eb053611241d1805d0542010c2c640c183ba030461b8bcd05b2282c45f8a0481db074c22e832d0902028c068807900e9032650687ab040a07b4061c7790f8d030617f8423108d02fe01680090d6e0d3204cc3e1001100b600483d7001200b402a81d30132101425c40998672093422e80c905d6112403c80a9050101e6229844d021901d613e82ea805b0154004802d07c2006c0ee85990a7a15a417f831703ed00b625c800907ae08ac0cb802d08c61194609885c805b12142aa85690b3212c46768423081607a40f8893a80432d7402a401b83a601e2004c00906260154241822b017e002c53c8075080a179c016812f04b20924060804302ce15f400d802080eb002418980bf0906002c53c805500ae120c04c82c319da236a02bc1d3011e) (q (ReplayFast.packedGroup 6 0xc5c2c8854f189e063c4dc87f8831f059c417815f103e0c5c42885910a9e313c64284ef1019059e4288849105a008c00dc1d30035057e3168848829f2a74031414782662df20a0c36706d2043200fc465003d046e121871702662272074c5e5109503560288442817f117466d4077800216d46168a6680b7125c202805b00ee0ef40b482a280ef016c228844d088e113c01c8511149e059c531405b889a095c024840500ee05e4170805a80ef125c20283bd054601242af8aba8093051c024836f08ba01442028a2b053e01dc026855b035e0baa024c0490fd101ae035893880e70ecc2618072812b0da40898033008901ae0f6885a80731174175849508b1007e239846b118900764f389cf0472269200ac007002a15d42e7859d0ba6025404181f4801b02fc01c800d1782007400f80d500d6174206ac00d1782298a05fc039001a2f0400e801f15260004035c4a1040500e60068bc1003e00e4035830f14c501ae249806b0482064c534800117620c942d1406b889a111c53b83d1039900e601c800d178201ac14b83d9017e224c44b8891082229dc2148a62817f00345e0801f0282297c05f8493003a03544db820714d20d5c1828a6103c6295206ac0bf02661c4438a8411040e2b3c0ca8a68817f21ac37a813311d501ae24983df134a002c342810700d500e62498483007202fc005806b152a00e4241800b18f501ae226806b01a902fe0328c5719da02c663c80628127045c007408d8fde07b4471406b87c20ff4438851105d500c607486b90fbe046c3b84005804a11fc0468025031e0ea400280bf001d0016046808f031e0ea401883130916153c28b800500d608cc0af406b86da070c05880e4800b02340478025031e024c1d480310626122c2a785170aaa1a9c1b6806b0b1217fc000814f02be08cc0e18cc90009053e200836d08be1024213814f0b5d00c61ed8030831f0ea4094800f0a95057e1da8b03022e018c007810583e6047c386408d849e0234082855d004a13ac0af83db00022f045338a63038217420afcccb053213da082c3ff06da117c1d4844f08ae095456680250aee04e4082822d07a104161ff825506da2b342bb844f08be1fa40af8129020906365f085e10a49061e1a185c082ef061c628817680f3112403c418b880e01441b781a083130cdc5f7418589260d84201401b865229e400d4173907e18d43a4880f0f9e018c155835082cb0e7426b401b8c5a006a0b0c11f03b5056e1338491137104762e286cf023a1cf20abc33317dd0526106821e828b08f43ff4143856a0c54570413f8eca1f3c0fd865e827704ec3a481ef0f9d04ee0fc816482430ad423883f0820f031c47840f1938e099c4ed40e987521b22066c85900c502fe22f84f70462012c0b5812b15460824058844a8127012c049406980d201ac20f402580460092055c7b30f75022620688bf028a158a043c36f00ce039c0438304807b306c10f40238182008c01e83f7011101fe08e8616807b03040118089007a110422684c4807b0304011808900a20dbc073803d01de14bc5428aea807b0304011808900a2101c05f803d09060ea4066831300fe02ac10d819109ce156461287e881570dbc515840701562eec21e830c819b0fb427280cd14e629c426240cd84f2168205fc05106de039c0cb85490a5e2baa046c3ff17a1022601e80cd0112153c10880bf0f3102261d4851701422b1a026c08d009901fe2c385e4807b00f40a18022807b0304011870117220c4c1b8803d00fe122c2a7851703f202245638aa481130ea409089ef1366052201ec0510a9200f4660407f8182008c38083130f6e12142a7851717220ffc2c5836f00c603a40a28b030a8e102411980f1085a04fc27c4023801e045c0608023062601fc044810701822ed45f083b8820f10bc243854f075e22bc2a1408980fe02240f688f700fe003c08b808903da041c21784870a9e00ec4804107966e04ea03fc0230626003c08b80c10f6e121c2a78517076a08cc083800f022e1edc243854f0a2e0ed40118313018229e4402823f102d008e00781170046122c2a78517076a01fc11980c107520a9a03fc00f022e0ea4245854f02ae01fc21781ed0a2e2b1c1d64159803e2f220abc00f022e122c2a7851702632b1c031408981820ea4011808880e303c458040238842055c0cb800f0442045c0ff815910e6118c1088baf0a9e153428b84d917ce2b1c3918063116e067c6738c63194a2ed41da81bd0262008c038839b08260d6429a415982ae065c060822107521a9c66084f11601055e1d48129001d03060608b1280f707ec03d415581be015a060c1550182037a0aac057018312e410885550ad216a42cc80c1029b101c06441438752050a0a4c1ed0e99050e27788c0827f0a942bc413b976a11a445d4137847a1072097c1ff055d030606081fb0182043408b81f109e611a43d140c1825e043408b80c0825f186c234810d022e13ca08ac3730ea1044611f82de821b003c58940298d5e07ec421401b803600a2082c3a7029903f60cb865c81b3036407340ed94a205bc68e40d981d601dc18240c18182121c2a7851701972b1c2b440c188d215b2052c0a5162902660f885ec806f07ec284400f806e026407e800e806f03b40608013019600da060c0ed01b20264007878f03da030448540ed8132) (ReplayFast.packedGroup 6 0xe4023401980721f1400c83e507b6007449340398f8a006401c83e5125a0f6c1f089270df61594492403980f200b6495892919da24ba00cc019005a24ac3e281fb0caa0d340248060805f01bc37d402d80be00643e281fb0016195200ec01d0df5006649287c5003200444968b29005a02045158a8a805b24bc108854f00720eba008c02d005e116c00881d91785010e06a8b28805f2494021847b005d006637d87c5010601dc49688e7124a23dc15680191255020e03b8079925a1f1423d81f3005e234203bc92511ce23dc11d87c5125e08442a7851700720ed2037c483003a249c0fc875b07ae239c0fd86550092097a030c8f7055a239a00ec01d00de0184495406f925a21d4099834d1932065c2a6812f0441018649683cb10e9017e01684a7005d01662e485170a76103c21140478f8a008c00e40438f8a1bec012892d003300641ec89268073047c37d402f802222c2016c7c5003b07cc468401990ea11cc0998d27023e3294496801d09c600640dd401d823e263a00cc1ff04020d340ec88ca8023214c487831306860cec4738793003a0064493850504ce12a4016892507be24ac0088928805b08f413b401986261e4c15a82db0102006200ec7c511ce1e4c01686fa80331bec0ec88530032007448783430676239c3c987c5005a249c01788750996051a017c853121e00641a188e70df6076419d87930f8a00b4493826708e20c4c0178371130a2da41198239047a020c15888f7124a195416e8bc0805f0074497820b10a6243c00c834311ce1bec0ec833b0f261f14016892704ce116c0178c2717460dcc48b828704e205bc215819a805f243c473892704ce19540418b68803b214c48780190686239c37d833b0f261f140168b5d003900b61ea81611249007637d887503b2249c0998b7d0b8e086a00cc1d90df62fbc0dc8875124e04cc5be80178b8e00b200ac093158d004e4dc8c3f08f900266768062800f11741fe82bb002e15a400b802f002a00641e98009000e004c0f881fb003a1f242a78c98803b313c58e8a9b01161f0c11c8038802f0f7c20d4013802a00641e983df005e106c00986890d3a1a6c08186a280270f7c20d802f002a004c00c83d30012001c00b84c30aae084435e86bf17f1005e00b801d04721a1c33e81030d01007634b86790bea1a4418d826717f21a2c2aa84a9019e052c31e4017803a005c35f8466803b1a0420e86a8802f0e7420880390cfa0c6c5fc8c070a9e14ac1fa81df0ca5005600c83d307be0024003802f00d6010c20d80170d821a5434286a10d56005411c8c970a5a140c01c401780120f7c021802f07a60064035804700b20bf400b89e70e36091c4514017802e007411c82850e2609bc44a4017802e0a1464b84ad0a6101661ef83d300260064004800700b2052c160405980120f7c1e9806b008600bc0298411073a01644d2831f020e14e202cc3df07a6004c035800704ce052c048405396ea018a027c411019e07942524047803200bc1ef89c5139e0adc1e9806b00862774208839d0e2e11ac4078047113a04cc0cf8526808f0f7c017801307a600244ca80f1000e052a021c3df08361b0c0fd8866807330dc18983908027004c5934019800e046200bc1fb107d005636086ab050a1a52009c00910e21444003838f072202e4057802f092e0f4c1ef801300d60ff41fd8009126611741758453089201e42df811b16f900262898007805e33c400480f70002001c1c58ade800f00241e9806907fa10b41ef800907a601a400383e100be00bc1b8819300d60e4c01c83650a1e005c1338b808013001c154800919820ff40ca8014802f01ac4dd899502ca269200ac2a9085900261ef800907a601ac02f802f000e106c02c801706e20b240b98015073a07b448a89210ea223ea00bc00705520f4c03440098012005c1b4805f06e215440274017805e33c400983e110e201dc56f400987c200bc009887102ce063a003c00707a6002412583fd044229ec2164015945e24fc36080c716b50026003806107be0dec1be8553045200bc1fe806f05e21caa003c05f005e33c41b883fd08ba011c003801900860f7c1f08bc1001600240bc8077093e13f41c5825d002a154413985ca801300bc67883df07c200241fe819907a6014c21640098016011c07e8043000e005c09380090bba173c2f485830b3a12f42c2405f80be057c0cac19307be0f84005867480bf0f7c0af819307fa0f4c035845d032a34740cb805f0631065620483e1005e33c41fe800101ee0f7c10983d300d6002c18c8cc100bd064e1f0802f19e2004c0c9887100ed064e22e818f032e0bd4589418f805e004c22e83fd1a3a21c41de8adf071609cc165415f8812221a02fc445082207c4360403980be285a017c3df04522e441b383fd08ba00bc15d849f087a113c226845100b600e4113815e805f0d9c1fe845d093e016c0174167892608bc03b406187be106c2b8405f873a017c50c878908222bf202fc46b08e22862029c05f00c2107a017c3bd195a00bc029415f87fe0a5206ac36f080e0352066c725019a2194108854d175a1f340c7883d0aa22b4c66f83710f6a21240a5882e819b2194108854f189e059c0af881f031e03341eb87f90636150411c880d009216620c7c16708ba212441d82bb080a1d1a0b3c84910a2059c417815f103e)))) (q (q (ReplayFast.packedGroup 6 0xc44046812f825e008a004c009026904be00d854f0a2e04745638791026100260048311011a008c00d854f0a2e27d46324113907207b448d408d820604bc089800903da0232004c31100123152046c31118aa044c202805b011a000c68e8ced06fd023602d804913920c4462a81130ef20ab40468a1a826b1b840f686f8822700fc0934103923207b441b40f7855a00ba06ac23d005d02c648c83df123d02361eb802e80cb214c412405b80b607b462d405b8ca607ec3e1404f8e3608fc38b404187a20572017c02f01ee03f4558402f811a03dc22d800b03f600bc143867e805f002c07b802f156207641ea805b05ee051c08f885308ee116c11a838115ee2e242b7859302b20b3c0848b4a805f269c63e8041005e0b3402785b31561013e0eb80f6808300bc1e082cd05ce073407b808d008234b41f4804902a501060eb8af8805f0f0402082e7039a00bc0138a76805f023407b8c5f01ee0234696804f0082019427d89930782073462b89a913420e74017800b0f2614b415b84e880cb023444c80f6809f0f0402081cd011a03dc4498065009e34b4447404f95f6017a020c0f7009e01041b88911111d010607b808d059a2264027888d18ae02c420883c107be016c1cb809708d62bf41a282850082340c445404f98ae02c420880f707820b3417b83df00b6023404b8133071a013c04481971a5a2532058c0f707820b3417b83df00b6023404b88991126268c099808906ee266c15b835300c501960328c57059a012406a805a811b2ac417b82cd080a016c07b8495093a126c203815301ee020c1898327066602340588399022627d40f6851d11c2040c46f411381ee020c18987eb026a1fb207bc0f7028a31f207bc7fb0226009400d854f0a2e1ff44de80f7158d05160af81130ff6009400d854f0a2e02c4581823308c614ac16681ad0fd6051425580651996113c1bb415f82261fec058839908c614cc17b411398fa044c166805b00922ac401f8153805a04e60f685a48227016c09c811300c504e602d81ed11da044e00380650ff633b462b40f7823e0bda02cc31b0f2500763288059003903c607880f6822305ac00740e18b26003a010c1830041034601180a480f3299c576805e807f065c613803e80d324cc089403f880a065c21683d300d203842a4401b80f20d6c08880a303a6006c2458313090e119423082110906236c51c8ad70b9a054c16282c711fa09d41c28139179600fc06841118422182a039c23f023e01cc21b8439076630fc08840978b02025a0aec3e702160fa20adc1c91321052e4c4874512d9051652d823b0289051e19d808282873194031412f822a133a093c83d03da247a08dcc6918cd04664568a25028e1c7a08ac1f90ad5042e1a1808280e30da4073807114a1041e02885208207130c642407980f2122a07ec341010503de3ea81eb0f7903c60f681f31191033e0b1834c818f082c24440af86ca02bc1ad831d04a609b40e78cd9034e0b5a057c35b17c202ba060c9e9032e167a05cc18d082902be33a80c109fd029e5e08a668143020c589409b81b6200a04bc10b0b8e05d2041c1d9010502464848435022101ce08f823f0366136c26e843f00e5022e0cf847317ce328c0df82b3012e0c32044ca5f004f009c5e04083894e05f203cc0430c5a01e42c78079062e2c7203cc3a1008501de0ea8a6680df0da416b406786de0394033893317ea061c19780a680c307cc381405f892600340ae405b84d223a202cc1ed0015011e69188b88087002c01cc1ed005900be1ce8ac0801700e44258c6f005e212400580470046020a005c039109631bc017884900160f84021400b8072212c0238c6f0046210c5948039005e002c4244047869a31bc01780851091010e0238842807331bc01788490dc600e43f98043108a214c41383df108601e403b81c7100a111c48e4043805e0f644244039805e0f94424402f80c62134206853f18de00bc02c884b03aa2fbc1898039108614140218805055a1fcc0c4832b0f2632144134043869a213401c804310850166676884c807300e42108061069900e61a6840508ba00bc2108c6f108a102c01c884b03aa2fbc1f18313109a0b9c57c884f189e2ca402484fb050e10c201cc8450842119402f402f8dc600e4425802f10861ebc1d2884507ae1fcc25f834d005e01bc4214039805e210c01c880507c6134a01cc0390f2600bc42187af069a061441a86e3056e0f54422839d081611cc0d1802c80730d340178843080a00e4402805b0a0100e61a6802f108610142ca8835050a00bc42187af07aa21141d586e2805f1ebc63780231096022c413802f109a11d404488050732103415681150fe620d41ee803900b22112044c34d080e0dac426802d040e0222017c8270f2600bc0a188050fe60d340c283dd108a213404d82fa805f1e4c1cc8c6f04c604d428a8313087606e401786e2811731bc01188531095020e1e9884280f31e4c11e882717fe056a03bc39715fe145421d8013067a1e4c3d087ae80df01245904061805a2c7c024880510920f5c269405f90922114426840f0a79011e422802d163e329424180470466017c2d083a90141017e0318399109621340498b36808f09844254039846608ec60685e2805f33f44224019803224ac01c802f0f8900b6016805f125900b600c802c803b) (q (ReplayFast.packedGroup 6 0x5401d804b012222d404e81b100261f02025c03b008300a4078403b8056006c2a78c4f0a2e00ec048823f1212027421781b1029d00ee014800f0052006c2a78517002a045c06140358052003a00ac02b003a006c2a68bad0a9e14ac0148015006a118c01d804103d6257c45f81df144501060f5895c8077006c2a7823f0076053a01ac0150dfe0054014801b0a9e145c1d48b0303d6052a00ac27f0036153c28b8029002900ae58e8021168600243c9401d8036153c28b801d022e2b1c01585ae803b00ac00d854f189e00740178035000a04dc5a14035804200a402d810c803b00a408686b700560ea400e403384fe23e2015c085004100a60158033005600d401480250036153c28b8040806700cc01ac029004a006c2aa8021029a15a2015c025005200ac00d854f0a2e00d402589f50ad1012e014802b004a006c2a78517075215845638ced00f501065638630806b00a401580250036153c28b817f023e2b1c2cd4033805201840154029804228ac010802b004a006c2a7805101020ebc08b8029008900ae012801b0aaa00842038063005603240128063019a33b400d80630042153c28b8b03046604c408b852b07320a3402b402b804a006c2a785170262045c295806300420e645818233051a2c4a010c0350a96008c00d854f0a2e2b1c08b8b03046600ac295800f0066033c0fc8ac9004213e2019c54b0046006c2a78517158e0ea44f781f105f2010c015854b0046006c2a78517158e045c00783ff160608cc1b7812500ee2c0427c8a79054a0a7406380b711b900ae2a58023003615345d6854f0a56145c0da8217005600cc01a8399158e045c0078cc708c6103425b8a23117e344c1b8810105060efc159834905de001201ac02b187900ce015876303da0332015c54b0046006c2a781f90a2e01fc09840218506054436b4013803a152c07d8483015e028c19484810e5a127424b814106d21a642c98159091e02f401580350a3605dc1724001801212542498497000a0084000822502ea309c110822300da14bc1c2828901ca02cc1c1400194b200840148051092a11344998075092e000407280b3021602d411880a901020024223844f02222bd4186834b1a6e2754266807301d10006010802900a2065c0c8844d092a113c0048c4b025a004c499810b10f601d400081d315a209ec0278af080032a8c2268447027a31340008c250081004e0968c4b0926111c2278013017629d40e981d9022201e4185809e8053125c24a817b1546039a010c4970052296424b8493044203640b48009184e088c0198495178202cc07280c51546313406985ab004200fc1eb8a3f159d00a60b580d701cd004e2498cf101e500261b48a7d00fa1adc025801300e20714004800f03a6309c0a4811102da00a2038c04b0d6e01f4009825b14fa02341f6404b8d6e00bc03e836905ae012407c8071009624cc049800d04ba080a049c1d3014d013e08b800f069603d408f804e811b016404a893314d5021e18a802e80ef0ffc00b405b8802016a033c34114fa0282001c00314c9016e001828680b3000c17a40458006131201ac003021100a600181a0802f000c24f40118102318a004c0250ca2004400480230dc900460088017004600a200bc009004606ac0178011002e0384241804500b200d2022c23101820fb201ac003005e00445f5854f189e005c01188c108020a1c4e9879305e6001200bc48300a2013402283ec80230344008801306d2005c0408521022208840ff8c091645005e06880110422153c26c80130012008c0f688770126318a009c00306d2101c08384c500a20a7c01a8aa3025605ea008c009004606aa004c0030046230400580d100c61c8417a8095092600344998051000a0a2c5378285100d001608d805b000a00240a387928013004400481348023016c00888aa8013004c004802f04720b44147800500220764111806704b601dc0cb83d90252005c08c811d170d01de02d8013001200bc1568a1e80cf004c0028011001200bc1ef83d5002e2df409982ad1451016e0028a7d00b5004e009809b000a016c008800903b22a5c0338087036e037414f4065856200ba009c009000a0f7c041805b0022076454b85b307b2132c0948119023a004c0338d03016a2972009c1151005004602d80050012046c0138011017e004c06d80050012004400983a9005e0ab40f680b08027016c00280090236009c00880bf07be00bc41e82ad1005004600883c100b60014004811b004e00bc1f48d03002620dc401823b08fa14742618077102a2f3c0324077800a046c0ab80428027001402d80090236009c00883c107d2340c0f6891911ea004c47f83770229004e002811b00220024017801310a62432008c00500220f640894011824e001400883d502250046081800300b60014004811b011a048c210802703aa052411180ed02720042013c02700ed048e00181d50292062a046c0050842046c0ea81b68013001402d8a7d00120014085897480230ea4008800580120014091400983d607cc3e14005862231540028779024e0c440468023010a04ba002c15300120c4404680230036153c28b805b0286003c08b8ac7145a289c4e58005007627920a1c14506220234011801b0a9e14ac28b8c5508c6016c0d6814282a705140048311011a008c042883c828b) (ReplayFast.packedGroup 5 0xee0048772806f00244c1403580121922019c00910d100be00488d28057002446c40298686004a013c3e3002500960eb8012804300242d6401780122c4a006cb430013004c0ec801300ce0084592800d001200e4010400d84460694009802b002e0dbc6818027152e01340068222802f004c111842b07be020c24680250056096c1ec802f004e052400b8033006e0174014803500c900de5408064806b24cc699403380262a5c0158083018e019405a8ab6805f004c1118a9703020f7c012802b04b6020c10a8065126602d40714021802603f4005400d8026076424a800d17820082016c01300ce002a015c10b002500960a380128043004c25d806d0f96008400f87290705008e1ea8012804303bc01e401d87ba004a00ac36d0142004e0108015003a00840f68013004500665f0801d004a043c23c83210bae02b400c8b0e804b0af423c8321082e043a00bc005002d003e007802505d900a61a38c02800b0d8c002402586be001200fc4930009006619180b8802b00740118009001500061f2802300020082003c00707b20082003c00707b20002003c3d9004500060cb801d000e00fc00a8001008a096c00c820f005d00664388068800f006466083db0a9229ec28981970446074c01f800708121004012879f0a46007c0148354802b005400e4007800e0d2a014c007008d0096003806a8047001c3f34021800e04ea00ec007027d00660038052801f0afc0024007800e003c00581ed0031001e00e800702aa001c004860a803b0fbc003c00f003a001c0108ced0ad100862cb80cc803b003c003801d001220b40048ced0b5d007600e802119da21f2010cced187900760078007079a0332007c01d001e029200ec00f0ca2003c02180090e81006e379801b0016185c36b80090131006e37981ed0c2e00dc009c0090059003e012801b0a9e145c014800f00460432007c0250036153c28b801300420db4007801d02620ebc040802b02e203aa00ec117006a16bc012801b0a9e145c00e80131a2a2c0c65d802e801f003c22784fb002500ae00980250036153c28b801d158e0ed4098823304760ebc0f9802f01020e1c01a8980801f00940148033021a004c047802b002600a4019810d001e006c2a78517124608cc581810500c500ce007801b0a9e145c0098117076a08cc6658b128057006c2a78517076a08cc0098ac7001e04c41d784330c61003e00d854f0a2e004c014800f022e0ed4119802b124604c404083ae8057006c2a785170052003c011c1170195007602080230036153c28b8029001e045c5638032802b00041bb4013804a00a41d4801b0a9e145c627801d0056))) (q (ReplayFast.packedGroup 4 0x4cc08f819f05aa03fa001c02d002203541e083a907d2001400c800308e6067c1cb8563094a014c553806b00860acc35d8306800b00841a982b700aa001406f4011805a067c00840198a2e1722002c01f0009005602780f7006d002e316800b0c5a00e2007c1f30065000e2088003004a0f0460e806c8007000c2088062800707cc015800306a6006a001c04300560ea420782b3008e003400c801500a6079c15c8233003e17240078073000600c2023c06b008600ac1cb8411081e0ad402980470786022c28a804b0b91011e15a805300d6010c1cb819f08d601f404583c90a2a14a425a81bb00f601a41d8804680fb04cc023404b809601a600c800101aa0032008c0d5072e021c090400f8a2a147c14884c90022003a015c40f03e601d400981ed005500f6034803c80cf02cc01e4025804a00f601e804380ce010a002c005000500f6035803c806707b401940098012215a009c3df002501ee004815a80f30024055407780121eca03ac0090ca101ce004882c80e300242a54031801200c2036c009110901ae253801280d3310400940678682004a032c47900250186004897e80bb0024337405b8012232202bc00910fd014e00486c6809f00244ac404d801219ca025c0091319011e004870c808300244c5403f8012222201ec17d0025) (q (ReplayFast.packedGroup 3 0xb40f6805a8003000407b8003005a007403b400180060014000801d008100060008005805a003c002804303f629e40264005800600b40038005002201640fc803a8023000c01681fb00b9003e00a8003000e0182002c0250031000e002800f000600b40f6802e801f01c400b800500360f040098027080a01240088025012e00fc099800e802300940084019807a017a008c01b004e001403880170092004407b80568023004c0248405004e0f040da8133012e003e044806f002900160f9802c8007002c006802d000600940074003805a000c014801b072e0d4c09982b5000a0ec428a81f300a60194045400586a6) (ReplayFast.packedGroup 1 0x4011800300f1000601681f3001601d400680030002035400e8008800300040388005008a0144515851900ce29aa002c02d03f607b401a40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19973 : (runProg 6 (evenMask 217) (s19973,get4 s19973 0) p19973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  intro h8 h28 h30 h40 h48 h64 h76 h80 h84 h90 h93 h99 h104 h116 h117 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u6 := (R u40 (R u8 (R u7 Z338 7) 8) 40)
  have u4 := (R u40 (R u8 (R u7 Z341 7) 8) 40)
  have u16 := (R u40 (R u8 (R u7 Z343 7) 8) 40)
  have u24 := (R u40 (R u8 (R u7 Z344 7) 8) 40)
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s19973 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5364 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1554,(R Z5787 u127 127),Z1554,Z1554⟩,(R u126 Z2813 126),(R (R Z4917 u84 84) u117 117)⟩,⟨⟨Z440,Z5435,Z440,Z440⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z6076 u6 6) u99 99),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,(R u121 Z3060 121),Z4997⟩,⟨⟨(R u1 Z828 1),(R (R Z5544 u48 48) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2221,(R Z6632 u99 99),Z2221,Z2221⟩,Z3708,(R (R Z5112 u84 84) u93 93)⟩,⟨⟨(R u71 Z1163 71),(R (R Z5634 u48 48) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2448 u127 127),(R (R (R Z7473 u16 16) u80 80) u99 99),(R Z2448 u127 127),(R Z2448 u127 127)⟩,(R (R Z4162 u48 48) u84 84),(R Z5251 u48 48)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5380 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5821 u48 48),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,Z2878,(R Z4940 u90 90)⟩,⟨⟨(R u76 Z526 76),(R Z5466 u48 48),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1975,Z6232,Z1975,Z1975⟩,Z3231,Z5019⟩,⟨⟨Z882,(R Z5564 u93 93),Z882,Z882⟩,⟨Z2271,(R (R Z6769 u4 4) u28 28),Z2271,Z2271⟩,Z3784,(R (R Z5172 u48 48) u84 84)⟩,⟨⟨(R u57 Z1242 57),(R Z5680 u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2541 121),(R Z7729 u24 24),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4318,(R Z5312 u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5396 u90 90) u127 127),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1735,(R (R Z5852 u48 48) u127 127),Z1735,Z1735⟩,(R u121 Z2951 121),Z4958⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5502 u127 127),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u121 Z2117 121),(R (R Z6316 u16 16) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3427,(R Z5052 u117 117)⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u76 Z2287 76),(R (R Z6835 u4 4) u24 24),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3830,(R Z5202 u90 90)⟩,⟨⟨Z1372,(R Z5710 u48 48),Z1372,Z1372⟩,Z2613,Z4422,(R (R Z5331 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5413 u90 90) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1762,(R Z5984 u4 4),Z1762,Z1762⟩,Z3018,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨Z696,(R Z5522 u93 93),Z696,Z696⟩,⟨(R (R Z2162 u46 46) u58 58),Z6448,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3572,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5607 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u126 Z2382 126),(R (R Z6993 u6 6) u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3881,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u30 Z1450 30),(R Z5754 u48 48),(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R u116 Z2704 116),(R Z4654 u48 48),(R Z5347 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5368 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1574 u15 15) u23 23),Z5794,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,Z2825,(R Z4923 u93 93)⟩,⟨⟨(R u76 Z470 76),Z5440,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1921 u117 117),(R (R Z6110 u16 16) u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z5002⟩,⟨⟨(R u65 Z847 65),(R Z5549 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2237 u99 99),Z6672,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3716,(R Z5118 u84 84)⟩,⟨⟨(R u71 Z1171 71),(R Z5642 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2453 u127 127),(R Z7528 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,(R (R Z4258 u90 90) u93 93),(R Z5270 u48 48)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5384 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z1694 65),Z5829,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2911 116),(R Z4944 u90 90)⟩,⟨⟨(R u76 Z574 76),(R Z5480 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u71 Z2023 71),Z6248,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3321,Z5031⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5568 u48 48) u93 93) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u76 Z2275 76),(R (R (R Z6790 u4 4) u16 16) u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3792,(R (R Z5187 u84 84) u117 117)⟩,⟨⟨(R u121 Z1276 121),(R (R Z5689 u48 48) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2560,Z4350,(R Z5316 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5400 u48 48) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1746,(R Z5869 u117 117),Z1746,Z1746⟩,(R u121 Z2955 121),(R Z4966 u93 93)⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5510 u93 93),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u121 Z2125 121),(R (R Z6328 u16 16) u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3446,(R Z5060 u84 84)⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),Z5588,(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨Z2306,(R (R Z6844 u4 4) u28 28),Z2306,Z2306⟩,Z3840,(R Z5206 u90 90)⟩,⟨⟨Z1387,(R Z5725 u48 48),Z1387,Z1387⟩,(R Z2637 u52 52),Z4490,(R (R Z5335 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5418 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5996 u4 4),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R u57 Z3022 57),Z4983⟩,⟨⟨(R Z703 u94 94),(R Z5526 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z2180,Z6484,Z2180,Z2180⟩,Z3608,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩,⟨⟨Z1108,Z5612,Z1108,Z1108⟩,⟨(R u126 Z2390 126),(R (R Z7130 u28 28) u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3886,Z5236⟩,⟨⟨(R Z1473 u61 61),(R Z5768 u48 48),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u116 (R Z2715 u84 84) 116),(R Z4716 u117 117),(R (R Z5351 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5372 u90 90) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5801 u48 48) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2836,Z4927⟩,⟨⟨(R u76 Z481 76),Z5449,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u40 Z1925 40),(R (R Z6174 u16 16) u80 80),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R Z3120 u128 128),Z5007⟩,⟨⟨(R u65 Z854 65),(R Z5554 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2241 u99 99),(R Z6731 u4 4),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3756,(R (R Z5134 u84 84) u117 117)⟩,⟨⟨Z1210,(R Z5651 u127 127),Z1210,Z1210⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7572,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,(R (R Z4286 u48 48) u90 90),(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5388 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1706 u99 99),(R Z5836 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u57 Z2940 57),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R u76 Z582 76),Z5486,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u40 (R u8 Z2049 8) 40),(R Z6268 u99 99),(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,Z3335,(R Z5037 u48 48)⟩,⟨⟨Z919,(R (R Z5573 u93 93) u117 117),Z919,Z919⟩,⟨Z2279,(R Z6802 u4 4),Z2279,Z2279⟩,Z3808,(R (R Z5194 u90 90) u93 93)⟩,⟨⟨(R u30 Z1305 30),Z5696,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R (R Z2584 u52 52) u58 58),(R Z4370 u93 93),(R Z5322 u90 90)⟩⟩,⟨⟨⟨Z293,(R Z5405 u90 90),Z293,Z293⟩,⟨Z1754,(R Z5960 u4 4),Z1754,Z1754⟩,(R u121 Z2960 121),(R Z4970 u93 93)⟩,⟨⟨Z647,(R (R Z5514 u48 48) u93 93),Z647,Z647⟩,⟨Z2136,(R Z6364 u28 28),Z2136,Z2136⟩,Z3519,(R (R Z5066 u48 48) u84 84)⟩,⟨⟨Z1032,Z5595,Z1032,Z1032⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6859 u4 4),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3860,(R Z5222 u93 93)⟩,⟨⟨Z1393,(R Z5731 u127 127),Z1393,Z1393⟩,(R Z2665 u99 99),(R Z4562 u48 48),(R (R (R Z5339 u90 90) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5422 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1820,(R Z6014 u4 4),Z1820,Z1820⟩,(R u57 Z3032 57),(R Z4987 u117 117)⟩,⟨⟨(R u71 Z746 71),(R Z5530 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2187,(R Z6540 u28 28),Z2187,Z2187⟩,Z3633,(R Z5094 u84 84)⟩,⟨⟨Z1121,Z5619,Z1121,Z1121⟩,⟨Z2401,(R (R (R Z7192 u16 16) u28 28) u80 80),Z2401,Z2401⟩,(R Z4094 u48 48),Z5241⟩,⟨⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5773 u48 48) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2738,(R Z4908 u84 84),(R Z5355 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5376 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1637,(R Z5816 u127 127),Z1637,Z1637⟩,(R (R Z2873 u117 117) u127 127),(R Z4936 u127 127)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z5458,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1957,Z6204,Z1957,Z1957⟩,(R u126 Z3204 126),Z5012⟩,⟨⟨Z868,(R Z5560 u93 93),Z868,Z868⟩,⟨Z2250,(R (R Z6741 u4 4) u99 99),Z2250,Z2250⟩,Z3778,(R (R Z5150 u48 48) u84 84)⟩,⟨⟨(R (R Z1229 u72 72) u84 84),(R Z5665 u48 48),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u57 Z2512 57),(R Z7708 u24 24),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4300 u90 90) u117 117),(R (R Z5297 u48 48) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5392 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1723,(R (R Z5846 u48 48) u127 127),Z1723,Z1723⟩,(R u57 Z2947 57),(R Z4952 u93 93)⟩,⟨⟨(R u76 Z592 76),(R Z5492 u48 48),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u57 Z2095 57),(R (R Z6304 u16 16) u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3415,(R Z5046 u127 127)⟩,⟨⟨Z958,(R Z5579 u93 93),Z958,Z958⟩,⟨(R u76 Z2283 76),(R Z6825 u4 4),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3824,(R Z5198 u90 90)⟩,⟨⟨Z1358,(R Z5702 u117 117),Z1358,Z1358⟩,(R u116 Z2590 116),(R (R Z4406 u93 93) u117 117),(R (R Z5327 u90 90) u93 93)⟩⟩,⟨⟨⟨(R Z297 u72 72),(R Z5409 u90 90),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1758,(R (R (R Z5972 u4 4) u16 16) u80 80),Z1758,Z1758⟩,(R u121 Z2964 121),(R Z4974 u93 93)⟩,⟨⟨Z652,(R Z5518 u93 93),Z652,Z652⟩,⟨(R (R Z2157 u46 46) u58 58),Z6420,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3564,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5601 u48 48),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2344,(R Z6895 u6 6),Z2344,Z2344⟩,Z3864,(R Z5227 u93 93)⟩,⟨⟨(R u76 Z1439 76),(R Z5742 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u116 Z2697 116),Z4610,(R Z5343 u90 90)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5426 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u116 Z1858 116),(R Z6036 u6 6),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u121 Z3047 121),Z4991⟩,⟨⟨(R Z754 u80 80),(R (R Z5538 u93 93) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z2207,(R Z6568 u28 28),Z2207,Z2207⟩,Z3656,(R (R Z5107 u84 84) u93 93)⟩,⟨⟨(R Z1127 u94 94),Z5629,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2431,(R Z7358 u28 28),Z2431,Z2431⟩,(R (R Z4126 u84 84) u90 90),Z5245⟩,⟨⟨(R u62 (R u30 Z1518 30) 62),Z5781,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R Z2744 u54 54) u61 61),(R Z4912 u84 84),(R Z5360 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5365 u90 90),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1557,Z5791,Z1557,Z1557⟩,(R u126 Z2815 126),(R (R Z4920 u84 84) u127 127)⟩,⟨⟨Z459,(R Z5436 u48 48),Z459,Z459⟩,⟨Z1871,(R Z6100 u6 6),Z1871,Z1871⟩,Z3071,(R Z4998 u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z5546 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2228,(R Z6644 u99 99),Z2228,Z2228⟩,Z3710,(R Z5115 u84 84)⟩,⟨⟨(R u71 Z1165 71),(R Z5635 u48 48),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2450 u127 127),Z7497,(R Z2450 u127 127),(R Z2450 u127 127)⟩,(R Z4184 u84 84),Z5258⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5381 u90 90) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5822 u48 48) u127 127),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R Z4941 u90 90)⟩,⟨⟨(R u76 Z529 76),Z5471,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1976 u104 104),(R (R Z6236 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R Z3232 u61 61) u64 64),(R Z5020 u127 127)⟩,⟨⟨Z897,(R (R Z5565 u93 93) u127 127),Z897,Z897⟩,⟨(R u76 Z2272 76),(R (R (R (R Z6783 u4 4) u16 16) u28 28) u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3786,(R (R (R Z5174 u48 48) u84 84) u117 117)⟩,⟨⟨(R u57 Z1248 57),(R Z5683 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2542 121),(R (R Z7751 u28 28) u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4334,(R (R Z5313 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5397 u48 48) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1739,(R Z5864 u117 117),Z1739,Z1739⟩,(R u121 Z2952 121),(R Z4959 u48 48)⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5505 u117 117) u127 127),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u121 Z2119 121),(R (R Z6318 u16 16) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3428,(R Z5056 u127 127)⟩,⟨⟨(R Z968 u84 84),(R (R Z5585 u93 93) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u76 Z2288 76),(R (R Z6840 u4 4) u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3833,(R Z5203 u90 90)⟩,⟨⟨Z1373,Z5714,Z1373,Z1373⟩,Z2632,Z4440,(R (R Z5332 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1763,(R (R Z5988 u4 4) u24 24),Z1763,Z1763⟩,(R u57 Z3019 57),Z4979⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5523 u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z2167,Z6460,Z2167,Z2167⟩,Z3574,(R (R (R Z5081 u48 48) u84 84) u90 90)⟩,⟨⟨Z1076,Z5608,Z1076,Z1076⟩,⟨(R u126 Z2384 126),(R (R Z6995 u6 6) u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3882,(R Z5232 u93 93)⟩,⟨⟨(R u30 Z1455 30),Z5759,(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R u116 Z2706 116),(R Z4662 u48 48),(R (R Z5348 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5369 u90 90) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1584,(R Z5795 u127 127),Z1584,Z1584⟩,Z2826,Z4924⟩,⟨⟨Z473,Z5443,Z473,Z473⟩,⟨(R Z1922 u117 117),(R (R Z6112 u16 16) u80 80),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z5003⟩,⟨⟨(R u65 Z849 65),(R (R Z5550 u93 93) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2238,Z6708,Z2238,Z2238⟩,Z3718,(R Z5121 u84 84)⟩,⟨⟨(R u71 Z1172 71),Z5644,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2481,Z7535,Z2481,Z2481⟩,(R (R Z4260 u90 90) u93 93),Z5272⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5385 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z1695 65),(R Z5831 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2917 116),(R (R Z4945 u48 48) u90 90)⟩,⟨⟨(R u76 Z575 76),(R Z5481 u48 48),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6252 u24 24),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,Z3323,Z5034⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5569 u48 48) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2276,(R Z6793 u4 4),Z2276,Z2276⟩,Z3803,(R (R (R Z5189 u84 84) u117 117) u127 127)⟩,⟨⟨(R u121 Z1277 121),(R Z5690 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2570,(R Z4354 u117 117),(R Z5317 u90 90)⟩⟩,⟨⟨⟨Z290,(R (R Z5401 u48 48) u90 90),Z290,Z290⟩,⟨Z1750,(R (R Z5871 u117 117) u127 127),Z1750,Z1750⟩,(R u121 Z2956 121),(R Z4967 u93 93)⟩,⟨⟨Z626,(R Z5511 u93 93),Z626,Z626⟩,⟨(R u121 Z2126 121),(R (R Z6334 u16 16) u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3501,(R Z5062 u84 84)⟩,⟨⟨(R (R (R (R Z995 u4 4) u24 24) u28 28) u52 52),Z5589,(R (R (R (R Z995 u4 4) u24 24) u28 28) u52 52),(R (R (R (R Z995 u4 4) u24 24) u28 28) u52 52)⟩,⟨Z2310,(R (R Z6845 u4 4) u28 28),Z2310,Z2310⟩,Z3854,(R (R Z5207 u90 90) u127 127)⟩,⟨⟨Z1389,(R Z5728 u117 117),Z1389,Z1389⟩,(R u116 Z2643 116),(R Z4512 u127 127),(R (R (R Z5336 u90 90) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5419 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z6000 u4 4),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R u57 Z3029 57),(R Z4984 u48 48)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5527 u93 93),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z2183,Z6492,Z2183,Z2183⟩,Z3610,(R (R Z5085 u84 84) u90 90)⟩,⟨⟨Z1114,Z5614,Z1114,Z1114⟩,⟨(R u126 Z2391 126),Z7146,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R Z4060 u90 90),Z5237⟩,⟨⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5770 u48 48) u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R u116 (R Z2717 u84 84) 116),(R Z4904 u84 84),(R Z5352 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5373 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5807 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R (R Z2848 u23 23) u39 39),Z4929⟩,⟨⟨Z484,(R Z5450 u117 117),Z484,Z484⟩,⟨(R (R (R Z1949 u6 6) u46 46) u54 54),Z6188,(R (R (R Z1949 u6 6) u46 46) u54 54),(R (R (R Z1949 u6 6) u46 46) u54 54)⟩,(R u126 (R u121 Z3156 121) 126),(R Z5008 u117 117)⟩,⟨⟨(R u65 Z856 65),(R (R Z5555 u93 93) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2242,(R (R (R Z6733 u4 4) u16 16) u80 80),Z2242,Z2242⟩,Z3763,(R Z5136 u84 84)⟩,⟨⟨Z1212,(R Z5656 u48 48),Z1212,Z1212⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z7594 u28 28),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,(R (R Z4288 u48 48) u90 90),(R Z5291 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5389 u90 90) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1712,(R Z5837 u127 127),Z1712,Z1712⟩,(R u57 Z2941 57),(R Z4949 u90 90)⟩,⟨⟨(R u76 Z586 76),(R Z5487 u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z2083,Z6284,Z2083,Z2083⟩,Z3337,(R (R Z5038 u48 48) u117 117)⟩,⟨⟨Z926,(R Z5575 u93 93),Z926,Z926⟩,⟨Z2280,(R (R Z6807 u4 4) u24 24),Z2280,Z2280⟩,Z3820,(R Z5195 u90 90)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R Z5698 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2585 u54 54) u58 58),(R Z4374 u93 93),(R (R Z5323 u90 90) u117 117)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z5406 u90 90),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1755,(R Z5964 u4 4),Z1755,Z1755⟩,(R u121 Z2961 121),(R Z4971 u93 93)⟩,⟨⟨(R Z649 u93 93),(R Z5515 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z2140,Z6404,Z2140,Z2140⟩,Z3521,(R Z5067 u84 84)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5597 u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6865 u4 4) u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3861,(R Z5223 u93 93)⟩,⟨⟨(R u76 Z1426 76),(R Z5732 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u116 Z2693 116),Z4584,(R Z5340 u90 90)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5423 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u40 Z1823 40),(R Z6016 u4 4),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u57 Z3033 57),Z4988⟩,⟨⟨(R u71 Z748 71),(R (R Z5531 u93 93) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2188,(R Z6548 u28 28),Z2188,Z2188⟩,Z3644,(R (R Z5102 u84 84) u93 93)⟩,⟨⟨(R Z1123 u94 94),Z5622,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2413,Z7232,Z2413,Z2413⟩,Z4114,Z5242⟩,⟨⟨(R u62 (R u30 Z1513 30) 62),Z5777,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R (R Z2740 u54 54) u61 61),(R Z4909 u84 84),(R (R Z5356 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5377 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5818 u48 48),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R (R Z2875 u117 117) u127 127),(R Z4937 u90 90)⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z5459,(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1968,(R Z6208 u99 99),Z1968,Z1968⟩,(R u126 Z3205 126),Z5013⟩,⟨⟨Z875,(R Z5561 u93 93),Z875,Z875⟩,⟨Z2256,(R (R (R Z6749 u4 4) u16 16) u80 80),Z2256,Z2256⟩,Z3780,(R Z5155 u84 84)⟩,⟨⟨(R (R Z1231 u72 72) u84 84),(R Z5668 u117 117),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u57 Z2515 57),(R Z7711 u24 24),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4306 u90 90),(R Z5302 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5393 u90 90) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1724,(R (R Z5847 u48 48) u117 117),Z1724,Z1724⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4954⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5493 u48 48) u127 127),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u57 Z2102 57),(R (R (R Z6308 u16 16) u24 24) u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3417,(R Z5047 u117 117)⟩,⟨⟨Z961,(R (R Z5580 u93 93) u127 127),Z961,Z961⟩,⟨(R u76 Z2284 76),(R (R (R Z6829 u4 4) u24 24) u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3827,(R Z5199 u90 90)⟩,⟨⟨(R Z1363 u28 28),(R Z5703 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u116 Z2598 116),(R (R Z4408 u93 93) u117 117),(R (R Z5328 u90 90) u93 93)⟩⟩,⟨⟨⟨Z298,(R Z5410 u90 90),Z298,Z298⟩,⟨Z1759,(R Z5974 u4 4),Z1759,Z1759⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u30 Z658 30),(R Z5519 u93 93),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6428,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3568,(R (R Z5076 u84 84) u90 90)⟩,⟨⟨Z1050,Z5602,Z1050,Z1050⟩,⟨Z2346,(R Z6931 u6 6),Z2346,Z2346⟩,Z3868,(R (R Z5228 u48 48) u93 93)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),Z5745,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u116 Z2698 116),(R Z4622 u48 48),(R Z5344 u90 90)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R (R Z5427 u93 93) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1859,(R (R (R Z6044 u6 6) u16 16) u80 80),Z1859,Z1859⟩,(R u121 Z3048 121),Z4992⟩,⟨⟨Z811,(R Z5540 u93 93),Z811,Z811⟩,⟨Z2210,(R Z6576 u99 99),Z2210,Z2210⟩,Z3672,(R (R (R Z5108 u48 48) u84 84) u93 93)⟩,⟨⟨(R Z1128 u94 94),(R Z5631 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2432,(R (R Z7399 u16 16) u80 80),Z2432,Z2432⟩,(R (R Z4134 u84 84) u93 93),(R Z5246 u127 127)⟩,⟨⟨(R u62 (R u30 Z1519 30) 62),(R Z5782 u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R Z2745 u61 61),(R Z4913 u84 84),(R Z5361 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5366 u48 48) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1560,(R Z5792 u117 117),Z1560,Z1560⟩,(R u126 Z2816 126),(R Z4921 u90 90)⟩,⟨⟨(R Z461 u12 12),Z5438,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1879,Z6104,Z1879,Z1879⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z5000⟩,⟨⟨(R u65 Z843 65),(R (R Z5547 u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2234,Z6660,Z2234,Z2234⟩,Z3712,(R Z5116 u84 84)⟩,⟨⟨(R u71 Z1167 71),(R Z5636 u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2451 u127 127),Z7508,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4248,(R Z5261 u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5382 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z1663 1),Z5823,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2905 116),(R Z4942 u90 90)⟩,⟨⟨Z535,Z5473,Z535,Z535⟩,⟨(R u71 Z2018 71),Z6240,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3233 u61 61) u64 64),Z5023⟩,⟨⟨Z909,(R (R Z5566 u48 48) u93 93),Z909,Z909⟩,⟨Z2273,(R (R (R Z6785 u4 4) u16 16) u80 80),Z2273,Z2273⟩,Z3787,(R (R Z5176 u48 48) u84 84)⟩,⟨⟨(R u57 Z1250 57),Z5685,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2547 121),(R Z7765 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4342 u48 48),(R Z5314 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5398 u48 48) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1741,Z5866,Z1741,Z1741⟩,(R u121 Z2953 121),Z4961⟩,⟨⟨Z599,(R Z5508 u127 127),Z599,Z599⟩,⟨(R u121 Z2121 121),(R (R (R Z6322 u16 16) u80 80) u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3443,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R (R Z5586 u93 93) u127 127),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z2289,(R (R (R Z6841 u4 4) u28 28) u99 99),Z2289,Z2289⟩,Z3835,(R (R Z5204 u90 90) u117 117)⟩,⟨⟨Z1381,Z5715,Z1381,Z1381⟩,(R Z2634 u52 52),Z4450,(R (R (R Z5333 u48 48) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5416 u90 90) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1764,(R (R Z5990 u4 4) u28 28),Z1764,Z1764⟩,(R u57 Z3020 57),Z4980⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5524 u93 93),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z2173,(R Z6468 u99 99),Z2173,Z2173⟩,Z3579,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨(R u30 Z1081 30),(R Z5610 u48 48),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u126 Z2386 126),Z7091,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3883,(R Z5233 u93 93)⟩,⟨⟨Z1458,(R Z5764 u117 117),Z1458,Z1458⟩,(R u116 Z2709 116),(R Z4666 u48 48),(R Z5349 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5370 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1585,(R Z5799 u48 48),Z1585,Z1585⟩,Z2827,Z4925⟩,⟨⟨(R u76 Z477 76),Z5446,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1923 u117 117),Z6120,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u116 Z3105 116),Z5004⟩,⟨⟨(R u65 Z851 65),(R Z5551 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2239 u99 99),(R (R Z6713 u4 4) u6 6),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3735,(R (R Z5123 u84 84) u117 117)⟩,⟨⟨(R u71 Z1174 71),(R Z5647 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7553,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,(R Z4262 u90 90),(R Z5276 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5386 u90 90) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z1703 65),(R Z5832 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2928 u104 104) u128 128),(R Z4946 u90 90)⟩,⟨⟨(R u76 Z580 76),Z5482,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u40 Z2042 40),(R Z6256 u28 28),(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z3327,(R Z5035 u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5570 u48 48) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u76 Z2277 76),(R Z6794 u4 4),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3805,(R (R Z5191 u84 84) u127 127)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z5691 u48 48),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4358,(R Z5319 u90 90)⟩⟩,⟨⟨⟨Z291,(R (R (R Z5402 u48 48) u90 90) u127 127),Z291,Z291⟩,⟨Z1752,(R Z5872 u127 127),Z1752,Z1752⟩,(R u121 Z2958 121),(R Z4968 u93 93)⟩,⟨⟨Z632,(R Z5512 u93 93),Z632,Z632⟩,⟨(R u121 Z2128 121),(R (R Z6340 u16 16) u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3508,(R Z5063 u84 84)⟩,⟨⟨(R (R (R (R Z996 u4 4) u24 24) u28 28) u52 52),(R Z5591 u48 48),(R (R (R (R Z996 u4 4) u24 24) u28 28) u52 52),(R (R (R (R Z996 u4 4) u24 24) u28 28) u52 52)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6852 u4 4),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3858,(R Z5208 u93 93)⟩,⟨⟨Z1390,Z5729,Z1390,Z1390⟩,(R u116 Z2644 116),Z4542,(R (R Z5337 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5420 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1818,(R (R Z6004 u4 4) u99 99),Z1818,Z1818⟩,(R u57 Z3030 57),Z4985⟩,⟨⟨(R u71 Z742 71),(R (R Z5528 u93 93) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2185,(R Z6500 u24 24),Z2185,Z2185⟩,Z3613,(R (R (R Z5087 u84 84) u90 90) u127 127)⟩,⟨⟨Z1115,(R Z5616 u127 127),Z1115,Z1115⟩,⟨(R u126 Z2393 126),Z7169,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R Z4066 u93 93),Z5238⟩,⟨⟨(R u62 (R u30 Z1507 30) 62),(R Z5771 u48 48),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u116 (R Z2718 u84 84) 116),(R (R Z4905 u84 84) u90 90),(R Z5353 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5374 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5810 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R (R Z2849 u23 23) u39 39),(R Z4930 u48 48)⟩,⟨⟨(R Z491 u90 90),Z5452,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1955,(R Z6196 u28 28),Z1955,Z1955⟩,(R u126 Z3197 126),Z5010⟩,⟨⟨Z859,(R Z5557 u93 93),Z859,Z859⟩,⟨Z2244,(R (R Z6738 u4 4) u28 28),Z2244,Z2244⟩,Z3775,(R (R Z5137 u84 84) u127 127)⟩,⟨⟨Z1217,Z5661,Z1217,Z1217⟩,⟨Z2507,Z7654,Z2507,Z2507⟩,(R Z4294 u90 90),(R Z5292 u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5390 u48 48) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1718,(R Z5844 u48 48),Z1718,Z1718⟩,(R u57 Z2945 57),(R Z4950 u90 90)⟩,⟨⟨(R u76 Z587 76),(R Z5488 u48 48),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u57 Z2086 57),(R (R Z6294 u16 16) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3339,(R Z5039 u48 48)⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5576 u93 93) u127 127),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u76 Z2281 76),(R (R Z6811 u4 4) u99 99),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3821,(R Z5196 u90 90)⟩,⟨⟨Z1341,Z5699,Z1341,Z1341⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4394 u48 48) u93 93),(R Z5324 u90 90)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z5407 u90 90) u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1756,(R Z5968 u4 4),Z1756,Z1756⟩,(R u121 Z2962 121),(R (R Z4972 u48 48) u93 93)⟩,⟨⟨(R Z650 u93 93),(R Z5516 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z2145,(R Z6412 u28 28),Z2145,Z2145⟩,Z3522,(R (R Z5072 u84 84) u127 127)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5598,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2334,(R Z6878 u4 4),Z2334,Z2334⟩,Z3862,(R Z5224 u93 93)⟩,⟨⟨Z1427,(R Z5736 u48 48),Z1427,Z1427⟩,(R u116 Z2694 116),(R Z4594 u48 48),(R Z5341 u90 90)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5424 u48 48) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u40 Z1829 40),(R Z6020 u4 4),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u57 Z3034 57),Z4989⟩,⟨⟨(R u71 Z749 71),(R Z5534 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2196,(R Z6556 u28 28),Z2196,Z2196⟩,Z3647,(R (R Z5103 u84 84) u93 93)⟩,⟨⟨(R Z1124 u94 94),(R Z5625 u48 48),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2428,(R Z7254 u28 28),Z2428,Z2428⟩,Z4116,(R Z5243 u117 117)⟩,⟨⟨(R u62 (R u30 Z1515 30) 62),(R Z5779 u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R (R Z2741 u54 54) u61 61),(R Z4910 u84 84),(R Z5357 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5378 u90 90) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5819 u48 48) u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R Z2876 u127 127),(R (R Z4938 u90 90) u93 93)⟩,⟨⟨(R u76 Z522 76),Z5462,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1971 u104 104),Z6212,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 Z3207 126),Z5016⟩,⟨⟨Z877,(R (R Z5562 u93 93) u117 117),Z877,Z877⟩,⟨Z2269,(R (R Z6757 u4 4) u99 99),Z2269,Z2269⟩,Z3782,(R (R Z5158 u48 48) u84 84)⟩,⟨⟨(R (R Z1233 u72 72) u84 84),Z5670,(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R u57 Z2518 57),(R (R Z7714 u24 24) u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4308 u90 90),(R Z5306 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5394 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1726,(R (R Z5848 u48 48) u117 117),Z1726,Z1726⟩,(R u121 Z2949 121),Z4955⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5499 u117 117),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u121 Z2112 121),(R (R (R Z6310 u16 16) u28 28) u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3424,(R Z5050 u127 127)⟩,⟨⟨(R Z964 u84 84),(R (R Z5581 u93 93) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2285,(R (R Z6831 u4 4) u24 24),Z2285,Z2285⟩,Z3828,(R Z5200 u90 90)⟩,⟨⟨(R Z1364 u28 28),(R (R Z5704 u117 117) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u116 Z2602 116),(R Z4414 u93 93),(R (R Z5329 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5411 u90 90) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1760,(R Z5976 u4 4),Z1760,Z1760⟩,(R u126 (R u121 Z2996 121) 126),(R Z4976 u93 93)⟩,⟨⟨Z683,(R (R Z5520 u93 93) u127 127),Z683,Z683⟩,⟨(R Z2160 u58 58),Z6436,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3569,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5604 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u126 Z2377 126),(R Z6953 u6 6),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3875,(R Z5229 u93 93)⟩,⟨⟨(R u30 Z1448 30),(R Z5748 u117 117),(R u30 Z1448 30),(R u30 Z1448 30)⟩,(R u116 Z2700 116),Z4644,(R (R Z5345 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u65 Z431 65),Z5431,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u116 Z1860 116),(R Z6052 u6 6),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z3058 121),Z4994⟩,⟨⟨(R u1 Z817 1),(R (R Z5541 u93 93) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2212,Z6580,Z2212,Z2212⟩,Z3677,(R (R Z5110 u84 84) u93 93)⟩,⟨⟨(R u71 Z1158 71),(R Z5632 u48 48),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2434,(R (R (R Z7413 u16 16) u28 28) u80 80),Z2434,Z2434⟩,(R Z4138 u84 84),Z5247⟩,⟨⟨(R u62 (R u30 Z1520 30) 62),(R Z5783 u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u126 Z2809 126),(R (R Z4914 u48 48) u84 84),(R (R Z5362 u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5367 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1566,Z5793,Z1566,Z1566⟩,(R u126 Z2818 126),Z4922⟩,⟨⟨(R u76 Z467 76),(R Z5439 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1920 u117 117),Z6108,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5001 u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5548 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2236 u99 99),Z6664,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3713,(R Z5117 u84 84)⟩,⟨⟨(R u71 Z1169 71),(R (R Z5637 u48 48) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2452 u127 127),(R Z7523 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,(R Z4254 u90 90),(R Z5267 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5383 u48 48) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z1692 65),(R Z5828 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2908,(R Z4943 u90 90)⟩,⟨⟨Z545,(R Z5474 u48 48),Z545,Z545⟩,⟨(R u71 Z2019 71),Z6244,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3234 u61 61) u64 64),Z5027⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5567 u48 48) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2274,(R (R (R (R Z6786 u4 4) u16 16) u80 80) u99 99),Z2274,Z2274⟩,Z3789,(R Z5184 u84 84)⟩,⟨⟨(R u57 Z1251 57),(R Z5688 u48 48),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2548 121),Z7804,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4346,(R Z5315 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5399 u48 48) u90 90) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1744,(R Z5868 u127 127),Z1744,Z1744⟩,(R u121 Z2954 121),(R Z4962 u117 117)⟩,⟨⟨Z609,(R Z5509 u93 93),Z609,Z609⟩,⟨(R u121 Z2123 121),(R (R (R Z6324 u16 16) u80 80) u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3445,(R (R Z5059 u84 84) u93 93)⟩,⟨⟨(R (R (R Z993 u4 4) u24 24) u52 52),Z5587,(R (R (R Z993 u4 4) u24 24) u52 52),(R (R (R Z993 u4 4) u24 24) u52 52)⟩,⟨Z2295,(R (R Z6842 u4 4) u28 28),Z2295,Z2295⟩,Z3837,(R Z5205 u90 90)⟩,⟨⟨Z1384,Z5723,Z1384,Z1384⟩,(R Z2635 u52 52),(R Z4486 u48 48),(R (R Z5334 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z5417 u90 90) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1773,(R (R Z5992 u4 4) u28 28),Z1773,Z1773⟩,(R u57 Z3021 57),Z4981⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5525 u48 48) u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z2177,Z6472,Z2177,Z2177⟩,Z3591,(R (R Z5083 u84 84) u90 90)⟩,⟨⟨Z1105,Z5611,Z1105,Z1105⟩,⟨(R u126 Z2388 126),(R Z7124 u24 24),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3884,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨Z1461,Z5766,Z1461,Z1461⟩,(R u116 (R Z2714 u84 84) 116),Z4674,(R Z5350 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5371 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5800 u48 48),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,Z2830,Z4926⟩,⟨⟨(R u76 Z479 76),(R Z5447 u48 48),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1924,Z6172,Z1924,Z1924⟩,(R u116 Z3117 116),(R Z5005 u48 48)⟩,⟨⟨(R u65 Z853 65),(R (R Z5552 u48 48) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2240 u99 99),(R (R (R (R Z6716 u4 4) u6 6) u16 16) u80 80),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3738,(R (R Z5126 u84 84) u127 127)⟩,⟨⟨(R u71 Z1175 71),(R (R Z5649 u117 117) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z7563,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,(R Z4266 u90 90),(R Z5285 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5387 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z1704 65),(R Z5833 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2939 57),(R Z4947 u90 90)⟩,⟨⟨(R u76 Z581 76),Z5483,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u40 (R u8 Z2046 8) 40),Z6260,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,Z3333,(R Z5036 u48 48)⟩,⟨⟨Z917,(R (R (R Z5571 u48 48) u93 93) u127 127),Z917,Z917⟩,⟨(R u76 Z2278 76),(R Z6797 u4 4),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3806,(R Z5193 u90 90)⟩,⟨⟨(R u30 Z1293 30),(R (R Z5692 u48 48) u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4362,(R (R Z5320 u48 48) u90 90)⟩⟩,⟨⟨⟨Z292,(R (R Z5404 u90 90) u117 117),Z292,Z292⟩,⟨Z1753,(R (R Z5956 u4 4) u6 6),Z1753,Z1753⟩,(R u121 Z2959 121),(R Z4969 u93 93)⟩,⟨⟨(R Z646 u93 93),(R Z5513 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z2131,(R (R Z6348 u16 16) u80 80),Z2131,Z2131⟩,Z3512,(R Z5065 u84 84)⟩,⟨⟨Z1023,Z5592,Z1023,Z1023⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6856 u4 4) u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3859,(R Z5221 u127 127)⟩,⟨⟨Z1391,Z5730,Z1391,Z1391⟩,(R u116 Z2646 116),Z4548,(R (R Z5338 u90 90) u93 93)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R Z5421 u93 93),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u40 Z1819 40),(R Z6008 u4 4),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u57 Z3031 57),Z4986⟩,⟨⟨(R u71 Z745 71),(R Z5529 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2186,(R Z6536 u28 28),Z2186,Z2186⟩,Z3620,(R Z5091 u84 84)⟩,⟨⟨Z1118,(R Z5618 u48 48),Z1118,Z1118⟩,⟨(R u126 Z2394 126),(R (R (R Z7191 u16 16) u24 24) u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R Z4068 u93 93),(R Z5240 u48 48)⟩,⟨⟨(R u62 (R u30 Z1509 30) 62),(R Z5772 u48 48),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2735,(R (R Z4907 u84 84) u93 93),(R Z5354 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5375 u48 48) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1606,(R Z5812 u117 117),Z1606,Z1606⟩,(R (R Z2872 u117 117) u127 127),Z4931⟩,⟨⟨Z493,(R Z5453 u127 127),Z493,Z493⟩,⟨Z1956,Z6200,Z1956,Z1956⟩,(R u126 Z3198 126),(R Z5011 u127 127)⟩,⟨⟨Z864,(R (R Z5559 u48 48) u93 93),Z864,Z864⟩,⟨Z2245,(R Z6740 u4 4),Z2245,Z2245⟩,Z3776,(R Z5146 u84 84)⟩,⟨⟨Z1223,(R Z5662 u127 127),Z1223,Z1223⟩,⟨(R u57 Z2509 57),(R (R Z7693 u24 24) u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4298 u90 90) u117 117),(R Z5296 u48 48)⟩⟩,⟨⟨⟨Z87,(R Z5391 u90 90),Z87,Z87⟩,⟨Z1720,(R Z5845 u48 48),Z1720,Z1720⟩,(R u57 Z2946 57),(R (R Z4951 u90 90) u127 127)⟩,⟨⟨(R u76 Z588 76),(R (R Z5490 u48 48) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u57 Z2089 57),(R (R Z6300 u16 16) u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3341,(R Z5040 u48 48)⟩,⟨⟨Z954,(R (R Z5577 u93 93) u117 117),Z954,Z954⟩,⟨Z2282,(R Z6814 u4 4),Z2282,Z2282⟩,Z3823,(R Z5197 u90 90)⟩,⟨⟨Z1355,(R Z5701 u127 127),Z1355,Z1355⟩,(R u116 Z2589 116),(R (R Z4396 u48 48) u93 93),(R (R Z5326 u90 90) u127 127)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z5408 u90 90) u117 117),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1757,(R (R (R Z5970 u4 4) u16 16) u80 80),Z1757,Z1757⟩,(R u121 Z2963 121),(R Z4973 u93 93)⟩,⟨⟨(R Z651 u93 93),(R (R Z5517 u93 93) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z2151,Z6416,Z2151,Z2151⟩,Z3524,(R (R (R Z5074 u84 84) u90 90) u93 93)⟩,⟨⟨(R (R Z1047 u5 5) u23 23),Z5599,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2342,(R Z6893 u6 6),Z2342,Z2342⟩,Z3863,(R Z5225 u93 93)⟩,⟨⟨(R u76 Z1430 76),Z5741,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u116 Z2695 116),Z4602,(R Z5342 u90 90)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5425 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1842 u4 4) u52 52),(R Z6028 u4 4),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,(R u121 Z3046 121),(R Z4990 u127 127)⟩,⟨⟨(R u71 Z751 71),(R (R Z5535 u48 48) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2198,(R Z6560 u28 28),Z2198,Z2198⟩,Z3651,(R (R Z5104 u84 84) u93 93)⟩,⟨⟨(R Z1126 u94 94),Z5626,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2429,Z7316,Z2429,Z2429⟩,(R Z4118 u127 127),Z5244⟩,⟨⟨(R u62 (R u30 Z1516 30) 62),Z5780,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R Z2743 u54 54) u61 61),(R Z4911 u84 84),(R (R Z5359 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5379 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5820 u48 48),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R (R Z2877 u117 117) u127 127),(R Z4939 u90 90)⟩,⟨⟨(R u76 Z525 76),(R Z5463 u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1974 u104 104),Z6220,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5017 u117 117)⟩,⟨⟨Z879,(R Z5563 u93 93),Z879,Z879⟩,⟨Z2270,(R Z6760 u4 4),Z2270,Z2270⟩,Z3783,(R Z5166 u84 84)⟩,⟨⟨(R u57 Z1239 57),(R Z5673 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2535 121),(R (R Z7717 u24 24) u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4310 u90 90) u127 127),(R (R Z5309 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5395 u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1729,(R (R Z5851 u48 48) u127 127),Z1729,Z1729⟩,(R u121 Z2950 121),Z4956⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5500,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u121 Z2115 121),(R (R (R Z6312 u16 16) u28 28) u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3425,(R Z5051 u117 117)⟩,⟨⟨(R Z966 u84 84),(R (R Z5582 u93 93) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u76 Z2286 76),(R (R (R Z6832 u4 4) u24 24) u99 99),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3829,(R (R Z5201 u48 48) u90 90)⟩,⟨⟨(R Z1365 u28 28),(R Z5706 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2611,(R (R Z4418 u93 93) u127 127),(R (R Z5330 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5412 u90 90) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1761,(R Z5980 u4 4),Z1761,Z1761⟩,(R u126 (R u121 Z2997 121) 126),(R Z4977 u93 93)⟩,⟨⟨Z687,(R Z5521 u93 93),Z687,Z687⟩,⟨(R (R Z2161 u46 46) u58 58),Z6440,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3570,(R (R Z5078 u84 84) u90 90)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5605,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u126 Z2380 126),(R Z6981 u6 6),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3880,(R Z5230 u93 93)⟩,⟨⟨(R u30 Z1449 30),(R Z5752 u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R u116 Z2703 116),(R Z4650 u48 48),(R Z5346 u90 90)⟩⟩,⟨⟨⟨Z436,Z5432,Z436,Z436⟩,⟨(R u116 Z1864 116),(R Z6068 u6 6),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u121 Z3059 121),(R Z4995 u48 48)⟩,⟨⟨(R u1 Z823 1),(R Z5543 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2213,Z6592,Z2213,Z2213⟩,Z3707,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩,⟨⟨(R u71 Z1161 71),(R Z5633 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2438,(R (R (R Z7443 u16 16) u24 24) u80 80),Z2438,Z2438⟩,(R Z4154 u84 84),Z5248⟩,⟨⟨Z1553,(R (R Z5785 u117 117) u127 127),Z1553,Z1553⟩,(R u126 Z2812 126),(R Z4915 u84 84),(R Z5363 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19973 ok19973)
