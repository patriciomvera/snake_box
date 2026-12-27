import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s37036 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 12819112095) (lf 819749698234925100) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211743) (lf 936823494653018120) (lf 35738356211743) (lf 35738356211743)) (lf 14967070879)) (node (node (lf 106507) (lf 98965107179572) (lf 106507) (lf 106507)) (node (lf 125905692565637) (lf 7822320307239519846454) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 828747003763834900) (lf 40136939708425) (lf 40136939708425)) (lf 62129454243941)) (node (node (lf 10805715085) (lf 116557561659476) (lf 10805715085) (lf 10805715085)) (node (lf 26391299309580) (lf 125351037157440) (lf 26391299309580) (lf 26391299309580)) (node (lf 13960323212) (lf 7969786161343779700768) (lf 13960323212) (lf 13960323212)) (lf 1859795)) (node (node (lf 18143619768341) (lf 109956934729752) (lf 18143619768341) (lf 18143619768341)) (node (lf 6863008549520194945170) (lf 981901275053113428) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 118761551708308) (lf 3211543))) (node (node (node (lf 1597573) (lf 98965106622488) (lf 1597573) (lf 1597573)) (node (lf 4362346525) (lf 1026915281094344748) (lf 4362346525) (lf 4362346525)) (node (lf 4362584112) (lf 828743704692031500) (lf 4362584112) (lf 4362584112)) (lf 7181459523)) (node (node (lf 95118293082253) (lf 100063611633675) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875298467) (lf 8634031089679745056822) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745161) (lf 6493974572352735019030) (lf 57730333745161) (lf 57730333745161)) (lf 58830516477995)) (node (node (lf 10134659219) (lf 119854821228551) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 918844283200045128) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 972867686445547556) (lf 13893198023) (lf 13893198023)) (lf 8121139304)) (node (node (lf 50031738707987) (lf 7516897304) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307680295) (lf 125352379449430) (lf 34638307680295) (lf 34638307680295)) (lf 66526426882133) (lf 3195173))) (node (node (node (lf 4630585349) (lf 9060679704) (lf 4630585349) (lf 4630585349)) (node (lf 6644080675) (lf 98964100087860) (lf 6644080675) (lf 6644080675)) (node (lf 46734412128323) (lf 7453160222693544607756) (lf 46734412128323) (lf 46734412128323)) (lf 57181383442500)) (node (node (lf 385035) (lf 112159514787904) (lf 385035) (lf 385035)) (node (lf 101166211170440) (lf 100063612108854) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829979639883) (lf 7969786155846221561878) (lf 58829979639883) (lf 58829979639883)) (lf 62129856929839)) (node (node (lf 46732801187861) (lf 9060679792) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 981894677446475848) (lf 16040583343) (lf 16040583343)) (node (lf 114912858317001) (lf 972870983906525226) (lf 114912858317001) (lf 114912858317001)) (lf 3195139)) (node (node (lf 8043618172539877081226) (lf 837755300651417628) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135802505322647) (lf 125352379547748) (lf 135802505322647) (lf 135802505322647)) (lf 66526426767385) (lf 3244337))) (node (node (node (lf 188423) (lf 94567060668460) (lf 188423) (lf 188423)) (node (lf 55528894275589) (lf 1053941275965440052) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217785703672605851654) (lf 828753600296828940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 65427854647335)) (node (node (lf 1433759) (lf 109960223178824) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 8412697184591615311930) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 828750302701420570) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129856716849)) (node (node (lf 954862087519248516) (lf 98964099989528) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3959857203) (lf 112158239801420) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 936857579513495620) (lf 14698586323) (lf 14698586323)) (lf 3260685)) (node (node (lf 87971467575436) (lf 85769423863836) (lf 87971467575436) (lf 87971467575436)) (node (lf 34088820228122) (lf 828750301493461000) (lf 34088820228122) (lf 34088820228122)) (lf 122610245066907) (lf 3227975)))) (node (node (node (node (lf 155655) (lf 3162479) (lf 155655) (lf 155655)) (node (lf 14966579355) (lf 900814490990870572) (lf 14966579355) (lf 14966579355)) (node (lf 11732417495893667069982) (lf 7969885227341442498568) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 6376005665)) (node (node (lf 1155211) (lf 900819985864507399) (lf 1155211) (lf 1155211)) (node (lf 56628540203047) (lf 8486403093894271664182) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745223) (lf 828750302298767380) (lf 57730333745223) (lf 57730333745223)) (lf 62129454243913)) (node (node (lf 11879456905) (lf 126450683002891) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292621) (lf 1026940568519524416) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 999900283084193824) (lf 6376005711) (lf 6376005711)) (lf 2023543)) (node (node (lf 48930482233367) (lf 112155958018072) (lf 48930482233367) (lf 48930482233367)) (node (lf 29140413874196) (lf 8634112170965712289876) (lf 29140413874196) (lf 29140413874196)) (lf 52232775720983) (lf 3326231))) (node (node (node (lf 1597575) (lf 102263641554968) (lf 1597575) (lf 1597575)) (node (lf 4362346513) (lf 7379517383576880857140) (lf 4362346513) (lf 4362346513)) (node (lf 1597507) (lf 7453151215494289850380) (lf 1597507) (lf 1597507)) (lf 15369789635)) (node (node (lf 112710479093893) (lf 954865384912748602) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416508069) (lf 1026920777310191670) (lf 12416508069) (lf 12416508069)) (node (lf 119311039013001) (lf 7969714098252183502870) (lf 119311039013001) (lf 119311039013001)) (lf 131407411962059)) (node (node (lf 10403111059) (lf 125352379449351) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 8486457146985404858440) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 855785095410728998) (lf 16040714439) (lf 16040714439)) (lf 2023647)) (node (node (lf 85232590957989897410068490) (lf 119854821228568) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 65425170161687) (lf 8053981270) (lf 65425170161687) (lf 65425170161687)) (lf 5973401625) (lf 3211559))) (node (node (node (lf 2483200005) (lf 837755301926486044) (lf 2483200005) (lf 2483200005)) (node (lf 11476967587) (lf 8486403092794760036404) (lf 11476967587) (lf 11476967587)) (node (lf 42336097181701) (lf 828747003226963980) (lf 42336097181701) (lf 42336097181701)) (lf 1876194)) (node (node (lf 81605370723245044590002182) (lf 119856096297024) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58826892337187) (lf 7822320309438543102010) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291233317385855918090) (lf 936849887629803542) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 110620845065368920025317422)) (node (node (lf 83418980840614172431630340) (lf 1026906483658555416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416605713) (lf 1026930673720262728) (lf 35737416605713) (lf 35737416605713)) (node (lf 941365585509941392) (lf 114361557975108) (lf 941365585509941392) (lf 941365585509941392)) (lf 3318163)) (node (node (lf 15944730714125) (lf 1026906483658850332) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361651925142) (lf 5460866824533992112136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1777876) (lf 3211583))) (node (node (node (lf 1237127) (lf 837768495797583924) (lf 1237127) (lf 1237127)) (node (lf 11611185315) (lf 8486529193584326639668) (lf 11611185315) (lf 11611185315)) (node (lf 113812943986883) (lf 101164465553420) (lf 113812943986883) (lf 113812943986883)) (lf 131407143526567)) (node (node (lf 1187857) (lf 109960223457352) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 1053944575440011322) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 828753601236353050) (lf 44535388921925) (lf 44535388921925)) (lf 62129789599792)) (node (node (lf 47832447000599) (lf 1026920777309929496) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405347) (lf 1026932873280389196) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 972891874627551300) (lf 14698569875) (lf 14698569875)) (lf 3211535)) (node (node (lf 2214846491) (lf 981870488727535644) (lf 2214846491) (lf 2214846491)) (node (lf 105015911211163) (lf 720650714149552136) (lf 105015911211163) (lf 105015911211163)) (lf 122060489244826) (lf 3162443)))) (node (node (node (node (lf 286739) (lf 3309935) (lf 286739) (lf 286739)) (node (lf 8191210140627843104918) (lf 8043735273822407524396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325111) (lf 972852293282758664) (lf 12819325111) (lf 12819325111)) (lf 6308888608)) (node (node (lf 1155085) (lf 954863185621057590) (lf 1155085) (lf 1155085)) (node (lf 10847144912193109417990) (lf 7822338321638029361206) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874309) (lf 8191075026037589147668) (lf 57729796874309) (lf 57729796874309)) (lf 66527500738633)) (node (node (lf 14027202705) (lf 9329049686) (lf 14027202705) (lf 14027202705)) (node (lf 792728653582860428) (lf 128650914381888) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 972865486348386336) (lf 7449731147) (lf 7449731147)) (lf 7986798679)) (node (node (lf 48929945329673) (lf 981901273039798296) (lf 48929945329673) (lf 48929945329673)) (node (lf 99517816152213) (lf 1053958869091172436) (lf 99517816152213) (lf 99517816152213)) (lf 65427317907527) (lf 3277083))) (node (node (node (lf 1335443) (lf 116557292929048) (lf 1335443) (lf 1335443)) (node (lf 10805821596) (lf 8043600170231632674868) (lf 10805821596) (lf 10805821596)) (node (lf 5570650179) (lf 666609717644263436) (lf 5570650179) (lf 5570650179)) (lf 15504007331)) (node (node (lf 7526974222789667537028) (lf 1035930178205564986) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416508041) (lf 100063611895862) (lf 12416508041) (lf 12416508041)) (node (lf 118760746303624) (lf 6493992586751244533782) (lf 118760746303624) (lf 118760746303624)) (lf 130857656139978)) (node (node (lf 14161240211) (lf 1053968765970890854) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 981894675970048072) (lf 11879702695) (lf 11879702695)) (node (lf 7583965263) (lf 936849888703545382) (lf 7583965263) (lf 7583965263)) (lf 1827007)) (node (node (lf 120407060603027) (lf 126451354222616) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107957927) (lf 1035947769116541018) (lf 101717107957927) (lf 101717107957927)) (lf 5973385289) (lf 3326247))) (node (node (node (lf 10000343173) (lf 85770967646236) (lf 10000343173) (lf 10000343173)) (node (lf 12013887651) (lf 918833288083767348) (lf 12013887651) (lf 12013887651)) (node (lf 55530505150469) (lf 6272613637970259607564) (lf 55530505150469) (lf 55530505150469)) (lf 1876132)) (node (node (lf 1433745) (lf 128652189450304) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 900822187572265018) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410282221763) (lf 1071957876451164182) (lf 120410282221763) (lf 120410282221763)) (lf 131407411994831)) (node (node (lf 99516339626117) (lf 954857684640038936) (lf 99516339626117) (lf 99516339626117)) (node (lf 11216124826914795126800) (lf 1053952271484534856) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 1071965575314260038) (lf 1728595) (lf 1728595)) (lf 3211529)) (node (node (lf 15944663597068) (lf 900805693153017884) (lf 15944663597068) (lf 15944663597068)) (node (lf 12416639157) (lf 8191020976244990836744) (lf 12416639157) (lf 12416639157)) (lf 1794139) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 954862086377865268) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148121765) (lf 1035926878395613236) (lf 12148121765) (lf 12148121765)) (node (lf 8486430125394151096454) (lf 76972793823244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407143297191)) (node (node (lf 5435957261) (lf 116557292945492) (lf 5435957261) (lf 5435957261)) (node (lf 8633913990596238000266) (lf 109956934729792) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 43985633099844) (lf 7969732118148251156512) (lf 43985633099844) (lf 43985633099844)) (lf 974899)) (node (node (lf 84023517546404981246148614) (lf 102260353220632) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550840499) (lf 112158240014412) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 7969930297422576746566) (lf 48933972254741) (lf 48933972254741)) (lf 3326223)) (node (node (lf 2080595991) (lf 1053928082765594652) (lf 2080595991) (lf 2080595991)) (node (lf 104466155389082) (lf 7969786148149640167432) (lf 104466155389082) (lf 104466155389082)) (lf 1826911) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 18143888220177) (lf 1026915279752052780) (lf 18143888220177) (lf 18143888220177)) (node (lf 12819292319) (lf 6051198665889813790732) (lf 12819292319) (lf 12819292319)) (lf 7181475939)) (node (node (lf 81000834017446539126980612) (lf 1035927978913873974) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15503515811) (lf 954863182332723254) (lf 15503515811) (lf 15503515811)) (node (lf 57729259970569) (lf 7674755343157132083220) (lf 57729259970569) (lf 57729259970569)) (lf 13282196226605860044872)) (node (node (lf 1812111379) (lf 1026940568519524359) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 8043699260418551283784) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 7969759141945038684196) (lf 14027448523) (lf 14027448523)) (lf 2023607)) (node (node (lf 396334361072533512) (lf 119852807929880) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 828761849185206420) (lf 119854821228630) (lf 828761849185206420) (lf 828761849185206420)) (lf 4353827965996922093590) (lf 3211553))) (node (node (node (lf 1089541) (lf 119855827861528) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 819754096281436212) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 6124994649384040972300) (lf 14161633475) (lf 14161633475)) (lf 1876069)) (node (node (lf 253969) (lf 102263642062906) (lf 253969) (lf 253969)) (node (lf 12416589961) (lf 8634112154473037873206) (lf 12416589961) (lf 12416589961)) (node (lf 50033081294923) (lf 747680008495218710) (lf 50033081294923) (lf 50033081294923)) (lf 1071985919098699946)) (node (node (lf 46732801122323) (lf 126453166309478) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 109959216545864) (lf 12819226795) (lf 12819226795)) (node (lf 5436448785) (lf 1071957877524906022) (lf 5436448785) (lf 5436448785)) (lf 16040845503)) (node (node (lf 6862900449933387776138) (lf 774704905868115996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 135802102669479) (lf 1035953266137808996) (lf 135802102669479) (lf 135802102669479)) (lf 66526426865689) (lf 3260715))) (node (node (node (lf 11074183301) (lf 94567328645164) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338083) (lf 954862085102796852) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926681115943860034904068) (lf 7453205258689818394636) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 57731273252903)) (node (node (lf 1695883) (lf 8053587979) (lf 1695883) (lf 1695883)) (node (lf 102816082665643) (lf 954865383637680186) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509461699) (lf 8191327228716233981974) (lf 129206509461699) (lf 129206509461699)) (lf 16040911023)) (node (node (lf 810733704834072708) (lf 98961818288152) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11879686289) (lf 8634031101774372962380) (lf 11879686289) (lf 11879686289)) (node (lf 5704933395) (lf 118759604682840) (lf 5704933395) (lf 5704933395)) (lf 3326217)) (node (node (lf 86322065875085) (lf 918820093944234012) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576050203) (lf 828744803935240200) (lf 34638576050203) (lf 34638576050203)) (lf 51683154083866) (lf 3260741))) (node (node (node (lf 9740205143287027277830) (lf 1035926879670681652) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15369412773) (lf 837769594302578742) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 7969669061156398088212) (lf 1646665) (lf 1646665)) (lf 1071983720075411622)) (node (node (lf 3288604689) (lf 116557561593940) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131661) (lf 112158239719488) (lf 26941055131661) (lf 26941055131661)) (node (lf 13960323274) (lf 747685506053357600) (lf 13960323274) (lf 13960323274)) (lf 64877763379250)) (node (node (lf 86871553228934) (lf 125351036977176) (lf 86871553228934) (lf 86871553228934)) (node (lf 12282388643) (lf 116555749441620) (lf 12282388643) (lf 12282388643)) (node (lf 48384216432660) (lf 972891875701358672) (lf 48384216432660) (lf 48384216432660)) (lf 3277077)) (node (node (lf 6375596055) (lf 7379517379178834346028) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244535) (lf 999900281473581064) (lf 35738356244535) (lf 35738356244535)) (lf 6376054815) (lf 3293521))))) (node (node (node (node (node (lf 155653) (lf 3228009) (lf 155653) (lf 155653)) (node (lf 14966595743) (lf 837764096744439852) (lf 14966595743) (lf 14966595743)) (node (lf 34638576148527) (lf 972852292208853000) (lf 34638576148527) (lf 34638576148527)) (lf 122610177917086)) (node (node (lf 221195) (lf 98964099989515) (lf 221195) (lf 221195)) (node (lf 125906229436549) (lf 900819986804178998) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852103) (lf 7010456383720266088468) (lf 48933703852103) (lf 48933703852103)) (lf 66527500755045)) (node (node (lf 11879456909) (lf 125353386082390) (lf 11879456909) (lf 11879456909)) (node (lf 24741830492172) (lf 128649974693952) (lf 24741830492172) (lf 24741830492172)) (node (lf 1695823) (lf 101165807730720) (lf 1695823) (lf 1695823)) (lf 1859763)) (node (node (lf 13745439023113) (lf 1026930672914726936) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 8486529211176512684116) (lf 1482805) (lf 1482805)) (lf 14295908500) (lf 3227927))) (node (node (node (lf 1138823) (lf 98965375057944) (lf 1138823) (lf 1138823)) (node (lf 35736342700049) (lf 1035922480349102124) (lf 35736342700049) (lf 35736342700049)) (node (lf 4362584096) (lf 7010429357724455305228) (lf 4362584096) (lf 4362584096)) (lf 7181459491)) (node (node (lf 112710479126669) (lf 100064887242806) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875364007) (lf 954863184077553718) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013063) (lf 828750302432985110) (lf 119311039013063) (lf 119311039013063)) (lf 60480320979018)) (node (node (lf 10403094675) (lf 119855828107354) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 954873077937373256) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 828755801064947750) (lf 14966972619) (lf 14966972619)) (lf 8121139288)) (node (node (lf 85231410240267290920763402) (lf 8053768216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638307680279) (lf 126451354222678) (lf 34638307680279) (lf 34638307680279)) (lf 48934106603545) (lf 3227941))) (node (node (node (lf 1409392645) (lf 8053260299) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 7822320306140008218676) (lf 2886000675) (lf 2886000675)) (node (lf 55530505150531) (lf 7969669056758351577100) (lf 55530505150531) (lf 55530505150531)) (lf 57181383442468)) (node (node (lf 385031) (lf 116557292929088) (lf 385031) (lf 385031)) (node (lf 101166882275464) (lf 102260353269818) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829979607107) (lf 101165136642070) (lf 58829979607107) (lf 58829979607107)) (lf 62129856897103)) (node (node (lf 46732801122309) (lf 9329115248) (lf 46732801122309) (lf 46732801122309)) (node (lf 8781505959783715651750) (lf 981894677983346760) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724066449) (lf 972874283515314224) (lf 114912724066449) (lf 114912724066449)) (lf 3227907)) (node (node (lf 1286173) (lf 900805692213428252) (lf 1286173) (lf 1286173)) (node (lf 135801968320663) (lf 1053968764695822438) (lf 135801968320663) (lf 135801968320663)) (lf 103972048106303450790821912) (lf 3309873))) (node (node (node (lf 319495) (lf 94566053412875) (lf 319495) (lf 319495)) (node (lf 10773132750418740527108) (lf 98963563397172) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821732469624815622) (lf 7453250294686092181516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 4353927054535982596166)) (node (node (lf 1695903) (lf 109958679560199) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 981886981401952314) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634058124478226456714) (lf 7010483408616565243930) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 62129454063665)) (node (node (lf 1237015) (lf 900819985864507416) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 981896877006602316) (lf 3557187619) (lf 3557187619)) (node (lf 14295916739) (lf 972886377069330500) (lf 14295916739) (lf 14295916739)) (lf 3293453)) (node (node (lf 86321998758028) (lf 85769960734748) (lf 86321998758028) (lf 86321998758028)) (node (lf 32438948806682) (lf 7305631303900850290696) (lf 32438948806682) (lf 32438948806682)) (lf 122610245001371) (lf 3260743)))) (node (node (node (node (lf 155659) (lf 3244399) (lf 155659) (lf 155659)) (node (lf 12819095703) (lf 900814491527741484) (lf 12819095703) (lf 12819095703)) (node (lf 11732412989545260630046) (lf 891787499989942280) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 5973352481)) (node (node (lf 1269899) (lf 900819985864507403) (lf 1269899) (lf 1269899)) (node (lf 10846928735012479320070) (lf 8633977046484216512566) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964745) (lf 7010483405318030360596) (lf 48933166964745) (lf 48933166964745)) (lf 66527500755017)) (node (node (lf 14026940553) (lf 7516897287) (lf 14026940553) (lf 14026940553)) (node (lf 95119232770189) (lf 119854821228608) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 101165808025632) (lf 7449747535) (lf 7449747535)) (lf 8121147495)) (node (node (lf 48929945346057) (lf 112157702848536) (lf 48929945346057) (lf 48929945346057)) (node (lf 3557064724) (lf 1035944470044786772) (lf 3557064724) (lf 3557064724)) (lf 48934106488855) (lf 3162395))) (node (node (node (lf 1204363) (lf 102263909990424) (lf 1204363) (lf 1204363)) (node (lf 87045020344130017658339344) (lf 7527091336166825705524) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4765294659) (lf 7674512144379207122956) (lf 4765294659) (lf 4765294659)) (lf 15369789603)) (node (node (lf 112711552835717) (lf 102263641784378) (lf 112711552835717) (lf 112711552835717)) (node (lf 11208532105) (lf 1035927976699150390) (lf 11208532105) (lf 11208532105)) (node (lf 118761216090310) (lf 8191075027137100775446) (lf 118761216090310) (lf 118761216090310)) (lf 131407411962027)) (node (node (lf 12013723795) (lf 125353386246244) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 8634031099575349706824) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 101166210383910) (lf 16040845519) (lf 16040845519)) (lf 2023615)) (node (node (lf 102815008792731) (lf 1035953265466703896) (lf 102815008792731) (lf 102815008792731)) (node (lf 531458844581576742) (lf 8486529214475047567450) (lf 531458844581576742) (lf 531458844581576742)) (lf 66526426882121) (lf 3227943))) (node (node (node (lf 4630683653) (lf 1026906486276390940) (lf 4630683653) (lf 4630683653)) (node (lf 12013838499) (lf 900818889037381684) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 7010456379322219577356) (lf 55531042054213) (lf 55531042054213)) (lf 15369781412)) (node (node (lf 1187979) (lf 125353386082368) (lf 1187979) (lf 1187979)) (node (lf 58827831877675) (lf 900822185827434554) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 972878684648833046) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13503521126143398363182)) (node (node (lf 99516339626131) (lf 1035913683047514136) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446957) (lf 1026930674257133640) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912791199888) (lf 118759604551748) (lf 114912791199888) (lf 114912791199888)) (lf 3326211)) (node (node (lf 18143888187405) (lf 1035913683047809052) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076626847213796245654) (lf 7969624018563054534664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14564360392) (lf 3244351))) (node (node (node (lf 1368199) (lf 837768496066019380) (lf 1368199) (lf 1368199)) (node (lf 12148056227) (lf 1026919678603984948) (lf 12148056227) (lf 12148056227)) (node (lf 127007083520195) (lf 909828289194442764) (lf 127007083520195) (lf 127007083520195)) (lf 127008828350631)) (node (node (lf 1140957193) (lf 109959216431115) (lf 1140957193) (lf 1140957193)) (node (lf 6862972516324592599178) (lf 102262635364410) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 765696606027989018) (lf 44535388921869) (lf 44535388921869)) (lf 62129386946608)) (node (node (lf 47832446984211) (lf 1035927976698888216) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405331) (lf 1035940071998275660) (lf 3691405331) (lf 3691405331)) (node (lf 981901281160872082) (lf 114356189265988) (lf 981901281160872082) (lf 981901281160872082)) (lf 3244303)) (node (node (lf 2214846487) (lf 1026906484464451612) (lf 2214846487) (lf 2214846487)) (node (lf 102816351084699) (lf 828752500516749320) (lf 102816351084699) (lf 102816351084699)) (lf 122060489179290) (lf 3195211)))) (node (node (node (node (lf 548883) (lf 3342703) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 8634031084182186917932) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 5534689831825006821388) (lf 12819325103) (lf 12819325103)) (lf 5906235424)) (node (node (lf 42334217805837) (lf 954863185889493046) (lf 42334217805837) (lf 42334217805837)) (node (lf 88859811120685952352403462) (lf 918834385313693750) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 720657311219318804) (lf 44535120437257) (lf 44535120437257)) (lf 66528037642313)) (node (node (lf 7674638256168252833928) (lf 8053768199) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96768634470540) (lf 8053981248) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989319) (lf 7969885240535582031904) (lf 6375989319) (lf 6375989319)) (lf 7986798647)) (node (node (lf 48930482233353) (lf 1026937269984591896) (lf 48930482233353) (lf 48930482233353)) (node (lf 101716973625493) (lf 116556286525524) (lf 101716973625493) (lf 101716973625493)) (lf 52232641372183) (lf 3293467))) (node (node (node (lf 1597587) (lf 116557561364504) (lf 1597587) (lf 1597587)) (node (lf 88521290514576) (lf 8486322028001467220020) (lf 88521290514576) (lf 88521290514576)) (node (lf 13624729795) (lf 8781316788803793485836) (lf 13624729795) (lf 13624729795)) (lf 15772442819)) (node (node (lf 7527046280383705464964) (lf 1053944576715079738) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416589989) (lf 981884781841825846) (lf 12416589989) (lf 12416589989)) (node (lf 972891882211819656) (lf 828752501456273430) (lf 972891882211819656) (lf 972891882211819656)) (lf 130857656139946)) (node (node (lf 7748434236364146507923) (lf 126451891093511) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 1026930672914841672) (lf 12819243183) (lf 12819243183)) (node (lf 5436448841) (lf 972878685722574886) (lf 5436448841) (lf 5436448841)) (lf 16577847519)) (node (node (lf 120409073885339) (lf 126451891093528) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091751) (lf 1053962167089184858) (lf 105015777091751) (lf 105015777091751)) (lf 8120901717) (lf 3162411))) (node (node (node (lf 11074084997) (lf 85769960259595) (lf 11074084997) (lf 11074084997)) (node (lf 15235113123) (lf 954862082821095476) (lf 15235113123) (lf 15235113123)) (node (lf 97926090784102505085681668) (lf 828750301761896460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1892455)) (node (node (lf 1695889) (lf 9060614208) (lf 1695889) (lf 1695889)) (node (lf 90067113590792198824411146) (lf 900822188109135930) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 82470351962134) (lf 129206375243971) (lf 129206375243971)) (lf 16040943823)) (node (node (lf 117108525670533) (lf 94563771711512) (lf 117108525670533) (lf 117108525670533)) (node (lf 91882494649641645491191824) (lf 1053952272021405768) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839167571) (lf 936859785516154954) (lf 5839167571) (lf 5839167571)) (lf 3227913)) (node (node (lf 17594132365324) (lf 8412616103305648078876) (lf 17594132365324) (lf 17594132365324)) (node (lf 12416630964) (lf 666607518621007880) (lf 12416630964) (lf 12416630964)) (lf 52232909840411) (lf 3178821))) (node (node (node (lf 79791760533807327459983364) (lf 98965106901044) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611185285) (lf 1053941276905127988) (lf 11611185285) (lf 11611185285)) (node (lf 1035937878814244998) (lf 972854492306014220) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 135805189808295)) (node (node (lf 2214731785) (lf 116557561380948) (lf 2214731785) (lf 2214731785)) (node (lf 8633913991695749628042) (lf 1026930672914726976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 43985633099788) (lf 828753601639006240) (lf 43985633099788) (lf 43985633099788)) (lf 811091)) (node (node (lf 84023517546408279781031942) (lf 102262634922008) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 1026937269984608340) (lf 12148170915) (lf 12148170915)) (node (lf 48384216547396) (lf 936857581124190278) (lf 48384216547396) (lf 48384216547396)) (lf 3178773)) (node (node (lf 4228112411) (lf 85769960947740) (lf 4228112411) (lf 4228112411)) (node (lf 102816283967642) (lf 101164197117960) (lf 102816283967642) (lf 102816283967642)) (lf 6376087639) (lf 3178833)))) (node (node (node (node (lf 1138821) (lf 85771235328007) (lf 1138821) (lf 1138821)) (node (lf 35736342732825) (lf 94565516886060) (lf 35736342732825) (lf 35736342732825)) (node (lf 860289795624386718) (lf 6124985642184786214924) (lf 860289795624386718) (lf 860289795624386718)) (lf 6778806339)) (node (node (lf 81000834017453136196747268) (lf 100063074762763) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12282355879) (lf 8043735279319965663286) (lf 12282355879) (lf 12282355879)) (node (lf 57730333810761) (lf 972858890352525332) (lf 57730333810761) (lf 57730333810761)) (lf 13282196226605860028488)) (node (node (lf 5570207763) (lf 1026940571136852058) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 8412634141893413404744) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 7969786163542802956324) (lf 14027448519) (lf 14027448519)) (lf 16577781943)) (node (node (lf 1269787) (lf 125351037157400) (lf 1269787) (lf 1269787)) (node (lf 99517749035156) (lf 1035953265466703958) (lf 99517749035156) (lf 99517749035156)) (lf 1777753) (lf 3244321))) (node (node (node (lf 872488965) (lf 125353654517784) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 837768492509249588) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 6272568601973985820684) (lf 15235375299) (lf 15235375299)) (lf 57731139264581)) (node (node (lf 385041) (lf 102262634921995) (lf 385041) (lf 385041)) (node (lf 828759099600830600) (lf 1035927977907241014) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829174317131) (lf 6494019608349008805910) (lf 58829174317131) (lf 58829174317131)) (lf 1957999)) (node (node (lf 29139004497941) (lf 128652189499498) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 8412697192288196706376) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418129) (lf 972868785957175334) (lf 62127843418129) (lf 62127843418129)) (lf 135255903944894)) (node (node (lf 8043492070650799079562) (lf 810733702887145500) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015642841239) (lf 1035953266674679908) (lf 105015642841239) (lf 105015642841239)) (lf 8120901705) (lf 3309867))) (node (node (node (lf 738671712145571973) (lf 94567060389932) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 55528894275619) (lf 981883680853770292) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 7969714092754625363980) (lf 1630279) (lf 1630279)) (lf 56631493189671)) (node (node (lf 1302663) (lf 9329115200) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 981886979388653626) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 972859989864153110) (lf 129207314800843) (lf 129207314800843)) (lf 1076488969238724782)) (node (node (lf 954848892909928580) (lf 1026919677798285336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97318457409680) (lf 954875278705459276) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107619411) (lf 130854232637544) (lf 6107619411) (lf 6107619411)) (lf 3178765)) (node (node (lf 88521223348365) (lf 954848888681562140) (lf 88521223348365) (lf 88521223348365)) (node (lf 32439015923739) (lf 7969669054559328321544) (lf 32439015923739) (lf 32439015923739)) (lf 51683154018330) (lf 3342661))) (node (node (node (lf 13490004101) (lf 1053941278180196404) (lf 13490004101) (lf 13490004101)) (node (lf 15369281669) (lf 954863182198341686) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453701) (lf 675621314945531924) (lf 44535120453701) (lf 44535120453701)) (lf 1108012517094375590)) (node (node (lf 5436088337) (lf 116556286296071) (lf 5436088337) (lf 5436088337)) (node (lf 24741897609229) (lf 981901273039798336) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362968260748) (lf 7969759139746015428640) (lf 114362968260748) (lf 114362968260748)) (lf 2023651)) (node (node (lf 100065692762246) (lf 128649974513688) (lf 100065692762246) (lf 100065692762246)) (node (lf 12282388627) (lf 116556286312532) (lf 12282388627) (lf 12282388627)) (lf 119311307530389) (lf 3293461)) (node (node (lf 6375858207) (lf 7527091331768779194412) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244527) (lf 101164197412872) (lf 35738356244527) (lf 35738356244527)) (lf 52232909938767) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 286725) (lf 286725)) (node (lf 10671579287) (lf 94563771875372) (lf 10671579287) (lf 10671579287)) (node (lf 96111964126363120197550110) (lf 74773770567688) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 6376071249)) (node (node (lf 352267) (lf 98965375615028) (lf 352267) (lf 352267)) (node (lf 8412526040113556504708) (lf 8043681236124437119030) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 7969687075554907602964) (lf 57729796874311) (lf 57729796874311)) (lf 57731273498697)) (node (node (lf 14026940557) (lf 125353654517846) (lf 14026940557) (lf 14026940557)) (node (lf 26391299260428) (lf 7516897344) (lf 26391299260428) (lf 26391299260428)) (node (lf 5436465227) (lf 891813892027105312) (lf 5436465227) (lf 5436465227)) (lf 1728691)) (node (node (lf 48929945346069) (lf 109958679560216) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557179428) (lf 1026937270790029396) (lf 3557179428) (lf 3557179428)) (lf 14497259668) (lf 3277079))) (node (node (node (lf 1204359) (lf 100064618266648) (lf 1204359) (lf 1204359)) (node (lf 2214797329) (lf 1053936878858616876) (lf 2214797329) (lf 2214797329)) (node (lf 35738289045536) (lf 666609715228344332) (lf 35738289045536) (lf 35738289045536)) (lf 15504023779)) (node (node (lf 112711552868493) (lf 102263641604154) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486322024707295297670) (lf 954863184614424630) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614601) (lf 7305631311597431685142) (lf 114912455614601) (lf 114912455614601)) (lf 60480320978986)) (node (node (lf 12013707411) (lf 119854821228555) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 8043735289215570313288) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 828759099599880230) (lf 16040714443) (lf 16040714443)) (lf 8121024600)) (node (node (lf 85232590831888008332066826) (lf 1026940568519524376) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307581975) (lf 126451891093590) (lf 34638307581975) (lf 34638307581975)) (lf 5973401673) (lf 3309861))) (node (node (node (lf 2483134469) (lf 9329115160) (lf 2483134469) (lf 2483134469)) (node (lf 3615787041520735256611) (lf 8043681235024925491252) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 46734412161093) (lf 675616916899020812) (lf 46734412161093) (lf 46734412161093)) (lf 55531914428452)) (node (node (lf 647199) (lf 9060401216) (lf 647199) (lf 647199)) (node (lf 101166882259080) (lf 102262634971194) (lf 101166882259080) (lf 101166882259080)) (node (lf 99739700883462732043010058) (lf 891813891356016662) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856897071)) (node (node (lf 83417800140907063963435012) (lf 900805692213133336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 8486529204579442917448) (lf 1450033) (lf 1450033)) (node (lf 114912791199944) (lf 108863999754308) (lf 114912791199944) (lf 114912791199944)) (lf 3252619)) (node (node (lf 18143888236565) (lf 85767678853148) (lf 18143888236565) (lf 18143888236565)) (node (lf 7010591510958326464662) (lf 126451891175526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14564360392) (lf 3326257))) (node (node (node (lf 581639) (lf 94567329103916) (lf 581639) (lf 581639)) (node (lf 10773348923200854310916) (lf 98964100268084) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768226848774) (lf 7969759128750899150860) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 4353927054535982596134)) (node (node (lf 1695919) (lf 109958679560203) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 1026922977675739194) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058124478159274122) (lf 7453205266386399789082) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 62129789796432)) (node (node (lf 30238650343447) (lf 954863182198259736) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187603) (lf 8486529206778466173004) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 108858631045188) (lf 14295916691) (lf 14295916691)) (lf 3326221)) (node (node (lf 87971467526284) (lf 8486484144393913319452) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015911276715) (lf 7969714090555602108424) (lf 105015911276715) (lf 105015911276715)) (lf 120410684874907) (lf 3293511)))) (node (node (node (node (lf 286731) (lf 3260783) (lf 286731) (lf 286731)) (node (lf 14966579351) (lf 918828890037256236) (lf 14966579351) (lf 14966579351)) (node (lf 105015911309487) (lf 7969930263337716285448) (lf 105015911309487) (lf 105015911309487)) (lf 6308954192)) (node (node (lf 1400971) (lf 918834384642424839) (lf 1400971) (lf 1400971)) (node (lf 10847144907794593103878) (lf 900819988549009462) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 7453205263087864905748) (lf 57729259986953) (lf 57729259986953)) (lf 66528037642341)) (node (node (lf 11879587985) (lf 9060614230) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 125352379449408) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 1071957877122252832) (lf 5302214727) (lf 5302214727)) (lf 8121147479)) (node (node (lf 18143619751945) (lf 112158239719448) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973740197) (lf 1035944470581657684) (lf 101716973740197) (lf 101716973740197)) (lf 52232641470535) (lf 3195163))) (node (node (node (lf 1335435) (lf 109960223064088) (lf 1335435) (lf 1335435)) (node (lf 88521290514576) (lf 7822239241346715402292) (lf 88521290514576) (lf 88521290514576)) (node (lf 5033730115) (lf 7969660049559096819724) (lf 5033730115) (lf 5033730115)) (lf 15772475619)) (node (node (lf 112711552966797) (lf 981886982677020730) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416589991) (lf 1053942375477067830) (lf 12416589991) (lf 12416589991)) (node (lf 972891882211819656) (lf 720658410730946582) (lf 972891882211819656) (lf 972891882211819656)) (lf 131407411765419)) (node (node (lf 14161207443) (lf 125352379449355) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 954873079682203720) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 891813892429758502) (lf 1712209) (lf 1712209)) (lf 1958111)) (node (node (lf 120407194837147) (lf 125351842578456) (lf 120407194837147) (lf 120407194837147)) (node (lf 531458844581576726) (lf 8634103167064992415834) (lf 531458844581576726) (lf 531458844581576726)) (lf 48934106505241) (lf 3260711))) (node (node (node (lf 4630814725) (lf 1035913685531148316) (lf 4630814725) (lf 4630814725)) (node (lf 15235063971) (lf 900818889574252596) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 7969687071156861091852) (lf 55531042086981) (lf 55531042086981)) (lf 15369781412)) (node (node (lf 1187975) (lf 125353654517824) (lf 1187975) (lf 1187975)) (node (lf 32438747488291) (lf 8412616119798322495546) (lf 32438747488291) (lf 32438747488291)) (node (lf 120410416455883) (lf 999900282413105174) (lf 120410416455883) (lf 120410416455883)) (lf 13503516619794991923246)) (node (node (lf 117108525670547) (lf 1053928081825431576) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446929) (lf 1035937872975020104) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912791167120) (lf 972886383511928902) (lf 114912791167120) (lf 114912791167120)) (lf 3350935)) (node (node (lf 17594132414484) (lf 1053928081825726492) (lf 17594132414484) (lf 17594132414484)) (node (lf 9076653869361651826838) (lf 828743704423596040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1777864) (lf 3277119))) (node (node (node (lf 1630343) (lf 98965106720820) (lf 1630343) (lf 1630343)) (node (lf 15369281699) (lf 1026919679140855860) (lf 15369281699) (lf 15369281699)) (node (lf 127007486189767) (lf 936849886958714892) (lf 127007486189767) (lf 127007486189767)) (lf 135805726941383)) (node (node (lf 2214731789) (lf 109960491892808) (lf 2214731789) (lf 2214731789)) (node (lf 8633859947400709554314) (lf 918844280247222336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 84669375217690) (lf 42336231399437) (lf 42336231399437)) (lf 974947)) (node (node (lf 84022336846697872777953286) (lf 100063074762776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840803) (lf 1035940072535146572) (lf 3959840803) (lf 3959840803)) (node (lf 1744981) (lf 118754235842628) (lf 1744981) (lf 1744981)) (lf 3260687)) (node (node (lf 4228128799) (lf 1026906485001322524) (lf 4228128799) (lf 4228128799)) (node (lf 104466155454634) (lf 7969732104954111623176) (lf 104466155454634) (lf 104466155454634)) (lf 120410617757850) (lf 3244363)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 2214846489) (lf 954857687056285740) (lf 2214846489) (lf 2214846489)) (node (lf 12819325087) (lf 5682263784414951669772) (lf 12819325087) (lf 12819325087)) (lf 1859683)) (node (node (lf 80999653353768227677749252) (lf 100064618528822) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745419427) (lf 8486421108292781178934) (lf 11745419427) (lf 11745419427)) (node (lf 57730333745221) (lf 828753600833699860) (lf 57730333745221) (lf 57730333745221)) (lf 13282160193960349040712)) (node (node (lf 1204243) (lf 9060679766) (lf 1204243) (lf 1204243)) (node (lf 95119165653132) (lf 7822338331533634011208) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449731143) (lf 972865487422292000) (lf 7449731143) (lf 7449731143)) (lf 7986667575)) (node (node (lf 396334361072549908) (lf 116555749425176) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 101167217918116) (lf 1026940568519524438) (lf 101167217918116) (lf 101167217918116)) (lf 65427317907479) (lf 3326235))) (node (node (node (lf 1597603) (lf 9060401176) (lf 1597603) (lf 1597603)) (node (lf 10805821584) (lf 8633895980591412068404) (lf 10805821584) (lf 10805821584)) (node (lf 14161600707) (lf 5903633720499123699724) (lf 14161600707) (lf 14161600707)) (lf 15772442787)) (node (node (lf 7527046286980976582794) (lf 102263910432826) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879620745) (lf 981884782378696758) (lf 11879620745) (lf 11879620745)) (node (lf 118761216090248) (lf 7969732112650693017622) (lf 118761216090248) (lf 118761216090248)) (lf 130857655943338)) (node (node (lf 1220629) (lf 126452897874022) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 1035937872303800392) (lf 16040468655) (lf 16040468655)) (node (lf 62127843418185) (lf 999900283486847014) (lf 62127843418185) (lf 62127843418185)) (lf 16577847487)) (node (node (lf 120409073901723) (lf 128650914381848) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091735) (lf 1053962167626055770) (lf 105015777091735) (lf 105015777091735)) (lf 5973385241) (lf 3195179))) (node (node (node (lf 10000375941) (lf 85771236081692) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 8043735278220454035508) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 7010483400919983849484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61029942616135)) (node (node (lf 1302667) (lf 9329049664) (lf 1302667) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 918836586618650682) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 891795196571336726) (lf 129207314784459) (lf 129207314784459)) (lf 16040943791)) (node (node (lf 117110136348821) (lf 94566053412888) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124835161333678096) (lf 109959216758856) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107603027) (lf 972888582535184458) (lf 6107603027) (lf 6107603027)) (lf 3260681)) (node (node (lf 88521223397525) (lf 900805694897848348) (lf 88521223397525) (lf 88521223397525)) (node (lf 1531963) (lf 5903633718300100444168) (lf 1531963) (lf 1531963)) (lf 50033349713947) (lf 3195205))) (node (node (node (lf 9740205138888510980100) (lf 981883684142137396) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369347237) (lf 98964100481076) (lf 15369347237) (lf 15369347237)) (node (lf 1035941177416278150) (lf 5903633724897170210836) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1108016365720846534)) (node (node (lf 3288473609) (lf 1026937272601968724) (lf 3288473609) (lf 3288473609)) (node (lf 1417261) (lf 109958679560256) (lf 1417261) (lf 1417261)) (node (lf 43985633050636) (lf 7305658338692754096160) (lf 43985633050636) (lf 43985633050636)) (lf 811059)) (node (node (lf 100615985488019) (lf 109955995140120) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170899) (lf 1035944469373567060) (lf 12148170899) (lf 12148170899)) (node (lf 48384216547348) (lf 972886378143219782) (lf 48384216547348) (lf 48384216547348)) (lf 3195157)) (node (node (lf 6375596059) (lf 810742496698466348) (lf 6375596059) (lf 6375596059)) (node (lf 855786745484361882) (lf 891813890416492552) (lf 855786745484361882) (lf 855786745484361882)) (lf 6376087583) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 98965106622475) (lf 1204357) (lf 1204357)) (node (lf 2214830105) (lf 94566053756972) (lf 2214830105) (lf 2214830105)) (node (lf 35738356162593) (lf 6272559594774731063308) (lf 35738356162593) (lf 35738356162593)) (lf 6778806307)) (node (node (lf 95117487743109) (lf 100064887177270) (lf 95117487743109) (lf 95117487743109)) (node (lf 15503581351) (lf 8412670160794827784246) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852041) (lf 828747003898052630) (lf 48933703852041) (lf 48933703852041)) (lf 1925227)) (node (node (lf 1812127763) (lf 1035947770391609434) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 8486421118188385828936) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 101166076461092) (lf 14966989007) (lf 14966989007)) (lf 66528440295513)) (node (node (lf 50031738724379) (lf 126450683002904) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167217803412) (lf 1053967664244621398) (lf 101167217803412) (lf 101167217803412)) (lf 5973401685) (lf 3277089))) (node (node (node (lf 1409359877) (lf 126453166161944) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 837768494790950964) (lf 2885984291) (lf 2885984291)) (node (lf 1017928978064261315) (lf 6493929530858903093260) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 55531981545509)) (node (node (lf 647185) (lf 102263910498362) (lf 647185) (lf 647185)) (node (lf 101166882275492) (lf 1053942375879884854) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829040083011) (lf 7969759134248457289750) (lf 58829040083011) (lf 58829040083011)) (lf 62129856929895)) (node (node (lf 46731190542357) (lf 128650914381835) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 8486484168583169130568) (lf 12819226791) (lf 12819226791)) (node (lf 7583965257) (lf 7969786166841337839658) (lf 7583965257) (lf 7583965257)) (lf 3162371)) (node (node (lf 8043618172539944263818) (lf 819740898383806492) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015642742935) (lf 1053967664647323748) (lf 105015642742935) (lf 105015642742935)) (lf 5973286937) (lf 3178801))) (node (node (node (lf 1105927) (lf 1035922481624170540) (lf 1105927) (lf 1105927)) (node (lf 29140078338053) (lf 1026919677798563892) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630687899719) (lf 720652913172807692) (lf 56630687899719) (lf 56630687899719)) (lf 65428391780423)) (node (node (lf 1433735) (lf 954873077803057159) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 1026922976333447226) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314768067) (lf 1071939182069088278) (lf 129207314768067) (lf 129207314768067)) (lf 62129856913489)) (node (node (lf 954862087519248530) (lf 1053941275965161496) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466419) (lf 954875279242330188) (lf 1466419) (lf 1466419)) (node (lf 5839151171) (lf 972881979022803006) (lf 5839151171) (lf 5839151171)) (lf 3195149)) (node (node (lf 720662262378037388) (lf 954848890963263516) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34088820293674) (lf 8191029983444245594120) (lf 34088820293674) (lf 34088820293674)) (lf 50033282596890) (lf 3162439))) (node (node (node (lf 13490069641) (lf 98965375549492) (lf 13490069641) (lf 13490069641)) (node (lf 99517413499013) (lf 100063611715638) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 5903651739295679725588) (lf 48933166964805) (lf 48933166964805)) (lf 1108016365720617126)) (node (node (lf 5436219409) (lf 116557293224020) (lf 5436219409) (lf 5436219409)) (node (lf 26941055082509) (lf 1053958868151468096) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362968260748) (lf 765699904562872352) (lf 114362968260748) (lf 114362968260748)) (lf 2023635)) (node (node (lf 100066162565254) (lf 8053587992) (lf 100066162565254) (lf 100066162565254)) (node (lf 12550824099) (lf 8412697198885266473044) (lf 12550824099) (lf 12550824099)) (lf 14497259730) (lf 3326229)) (node (node (lf 10805829787) (lf 7822239236948668891180) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244511) (lf 1071957875511640072) (lf 35738356244511) (lf 35738356244511)) (lf 12913148743045081579550) (lf 3277145))))) (node (node (node (node (node (lf 548869) (lf 3342697) (lf 548869) (lf 548869)) (node (lf 12819095707) (lf 94566053576748) (lf 12819095707) (lf 12819095707)) (node (lf 11732417495893935505438) (lf 7674737322161552801800) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 6376071201)) (node (node (lf 614411) (lf 100064618348598) (lf 614411) (lf 614411)) (node (lf 1368103) (lf 8412616117599299239990) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 6272613642368306118676) (lf 44535120453641) (lf 44535120453641)) (lf 66528037642343)) (node (node (lf 10805715081) (lf 126452897726550) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292645) (lf 8053768256) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 972878685319921696) (lf 5436465223) (lf 5436465223)) (lf 135255098540210)) (node (node (lf 18143619768329) (lf 109959216431128) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557179412) (lf 1026937271326900308) (lf 3557179412) (lf 3557179412)) (lf 52232775721031) (lf 3293463))) (node (node (node (lf 1335431) (lf 100064886702104) (lf 1335431) (lf 1335431)) (node (lf 4362346521) (lf 94566053969964) (lf 4362346521) (lf 4362346521)) (node (lf 4362469408) (lf 7305577262904345001996) (lf 4362469408) (lf 4362469408)) (lf 15772459235)) (node (node (lf 95118293049477) (lf 102263910039610) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879637157) (lf 981884780365398070) (lf 11879637157) (lf 11879637157)) (node (lf 119310502125705) (lf 7674566193072293806102) (lf 119310502125705) (lf 119310502125705)) (lf 58830449360938)) (node (node (lf 14161191059) (lf 119856096542810) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 8412670170690432434248) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 7674638259462424887334) (lf 14966972615) (lf 14966972615)) (lf 2023663)) (node (node (lf 85232590957989897477251082) (lf 1035947767908483096) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 65425170161703) (lf 128650914381910) (lf 65425170161703) (lf 65425170161703)) (lf 8120901719) (lf 3162407))) (node (node (node (lf 4630618117) (lf 810733704162213916) (lf 4630618117) (lf 4630618117)) (node (lf 11208532131) (lf 8412616116499787612212) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 6272586616372495335436) (lf 55530505183301) (lf 55530505183301)) (lf 57181383196708)) (node (node (lf 647215) (lf 119855827861568) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 7527172404258653405242) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 909828289865531414) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13503521126143666995246)) (node (node (lf 83418980732527781374738436) (lf 981870486713761816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446959) (lf 8634103157169387765832) (lf 62126769446959) (lf 62126769446959)) (node (lf 941365585509941392) (lf 111063023042628) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260675)) (node (node (lf 18143888236557) (lf 981870486714056732) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651925158) (lf 128650914431082) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14564360392) (lf 3162431))) (node (node (node (lf 1122439) (lf 819754097288069172) (lf 1122439) (lf 1122439)) (node (lf 10773348927598900822020) (lf 981883682867068980) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821735768159698950) (lf 7969786150348663422988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407143526599)) (node (node (lf 7600842271574581133446) (lf 109959216431111) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129205167055019) (lf 1035930176930496570) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 7969714100451206758426) (lf 1679437) (lf 1679437)) (lf 62129789796400)) (node (node (lf 47830836387863) (lf 100061329932312) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959873587) (lf 1026932872743518284) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 111057654333508) (lf 14698569923) (lf 14698569923)) (lf 3162383)) (node (node (lf 1302559) (lf 981870488190664732) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 8191075019440519381000) (lf 105015911276699) (lf 105015911276699)) (lf 122060489244874) (lf 3342663)))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 14966841503) (lf 954857684774584364) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309471) (lf 936823496263729160) (lf 105015911309471) (lf 105015911309471)) (lf 6308954144)) (node (node (lf 1663115) (lf 918834384642424843) (lf 1663115) (lf 1663115)) (node (lf 10847144912192639614982) (lf 900819989085880374) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852101) (lf 7969714097152671875092) (lf 48933703852101) (lf 48933703852101)) (lf 62129454227529)) (node (node (lf 14027071633) (lf 7516897291) (lf 14027071633) (lf 14027071633)) (node (lf 96768634470564) (lf 126451891093568) (lf 96768634470564) (lf 96768634470564)) (node (lf 6375989323) (lf 891800691847757856) (lf 6375989323) (lf 6375989323)) (lf 8121147447)) (node (node (lf 48930482233365) (lf 116554004594712) (lf 48930482233365) (lf 48930482233365)) (node (lf 101716973740181) (lf 1053958868554301524) (lf 101716973740181) (lf 101716973740181)) (lf 47834326425623) (lf 3244315))) (node (node (node (lf 1597579) (lf 112159514787864) (lf 1597579) (lf 1597579)) (node (lf 88521290514576) (lf 819754093999734836) (lf 88521290514576) (lf 88521290514576)) (node (lf 5033746499) (lf 8191020978444014092300) (lf 5033746499) (lf 5033746499)) (lf 15504007363)) (node (node (lf 6346382602072256233604) (lf 1026922978950807610) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879637129) (lf 100063075024950) (lf 11879637129) (lf 11879637129)) (node (lf 114362699792520) (lf 6272631657866327261206) (lf 114362699792520) (lf 114362699792520)) (lf 129207851638955)) (node (node (lf 12013756563) (lf 125353654681700) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 954873080219074632) (lf 11879702699) (lf 11879702699)) (node (lf 5436465229) (lf 909828290939273254) (lf 5436465229) (lf 5436465229)) (lf 1958079)) (node (node (lf 102814874558611) (lf 125352379449368) (lf 102814874558611) (lf 102814874558611)) (node (lf 531454995955236886) (lf 1026940569861783642) (lf 531454995955236886) (lf 531454995955236886)) (lf 66526426882073) (lf 3309863))) (node (node (node (lf 9463472261) (lf 85771236016156) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 7822338320538517733428) (lf 11476983971) (lf 11476983971)) (node (lf 46734412128261) (lf 6051252709085342334988) (lf 46734412128261) (lf 46734412128261)) (lf 15369781412)) (node (node (lf 1302673) (lf 126452897726528) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 8633977048683239768122) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509478091) (lf 101165136936982) (lf 129206509478091) (lf 129206509478091)) (lf 16040943847)) (node (node (lf 117110136283283) (lf 85769960259608) (lf 117110136283283) (lf 117110136283283)) (node (lf 11215908654132681342992) (lf 1035937873511891016) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912656949392) (lf 108864000032838) (lf 114912656949392) (lf 114912656949392)) (lf 3178761)) (node (node (lf 17594132414476) (lf 85769960554524) (lf 17594132414476) (lf 17594132414476)) (node (lf 9076653868811560468630) (lf 7969660047360073564168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14564360392) (lf 3309887))) (node (node (node (lf 1122313) (lf 918833289358835764) (lf 1122313) (lf 1122313)) (node (lf 125905692565667) (lf 1035926877858742324) (lf 125905692565667) (lf 125905692565667)) (node (lf 927851487757353094) (lf 101164465848332) (lf 927851487757353094) (lf 927851487757353094)) (lf 135805726941351)) (node (node (lf 3288473613) (lf 112159515148364) (lf 3288473613) (lf 3288473613)) (node (lf 8633913991695816810634) (lf 954873077803057216) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 828752502127362080) (lf 44535388872717) (lf 44535388872717)) (lf 974931)) (node (node (lf 84023517438318590189256710) (lf 100063611633688) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 1053954471044661324) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 122052770775108) (lf 46734814781461) (lf 46734814781461)) (lf 3293455)) (node (node (lf 6375612447) (lf 1035913684256079900) (lf 6375612447) (lf 6375612447)) (node (lf 104466155454618) (lf 828753600028393480) (lf 104466155454618) (lf 104466155454618)) (lf 999919527894007962) (lf 3260747)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362346527) (lf 981879282807259180) (lf 4362346527) (lf 4362346527)) (node (lf 12819292335) (lf 5903624713299868942348) (lf 12819292335) (lf 12819292335)) (lf 6913040483)) (node (node (lf 81000833945388945089052676) (lf 981884783385329718) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282290339) (lf 918834387595395126) (lf 12282290339) (lf 12282290339)) (node (lf 48933166948361) (lf 972878684514615316) (lf 48933166948361) (lf 48933166948361)) (lf 13282196222757368004680)) (node (node (lf 1543675923) (lf 8053768203) (lf 1543675923) (lf 1543675923)) (node (lf 96768634421388) (lf 918844280918343752) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449862223) (lf 828753601907441700) (lf 7449862223) (lf 7449862223)) (lf 2023655)) (node (node (lf 396330512580509704) (lf 116556286296088) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 101167217918100) (lf 119854284357718) (lf 101167217918100) (lf 101167217918100)) (lf 4353854988144777773078) (lf 3178785))) (node (node (node (lf 7158066364012550996100) (lf 9328836632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10805805200) (lf 819754095744565300) (lf 10805805200) (lf 10805805200)) (node (lf 15235342531) (lf 6051207673089068548108) (lf 15235342531) (lf 15235342531)) (lf 8634112179769926238370)) (node (node (lf 7527046286980775231620) (lf 102262634921991) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416491657) (lf 1026920778652483638) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 828753600967917590) (lf 1663051) (lf 1663051)) (lf 129207784521898)) (node (node (lf 29139004465171) (lf 126451891093515) (lf 29139004465171) (lf 29139004465171)) (node (lf 11745452199) (lf 109958679674952) (lf 11745452199) (lf 11745452199)) (node (lf 7583965261) (lf 101166210678822) (lf 7583965261) (lf 7583965261)) (lf 16577716415)) (node (node (lf 120409073868947) (lf 8053981208) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107859607) (lf 119854821408858) (lf 101717107859607) (lf 101717107859607)) (lf 48933972287513) (lf 3244331))) (node (node (node (lf 11074117765) (lf 810742500255236140) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 8634031088580233429044) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 720652910756888588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 61029942616103)) (node (node (lf 1433739) (lf 9060679744) (lf 1433739) (lf 1433739)) (node (lf 90068884532267569981440010) (lf 954865381355978810) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416439491) (lf 909809595080851478) (lf 120410416439491) (lf 120410416439491)) (lf 16040911055)) (node (node (lf 117110136283269) (lf 900818886352863256) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702701) (lf 954875276960628812) (lf 11879702701) (lf 11879702701)) (node (lf 5704933443) (lf 999917876880851032) (lf 5704933443) (lf 5704933443)) (lf 3293449)) (node (node (lf 88521223397517) (lf 900805695434719260) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576115755) (lf 6493929528659879837704) (lf 34638576115755) (lf 34638576115755)) (lf 51683154083914) (lf 3227973))) (node (node (node (lf 9740205143286557491204) (lf 1026919680415924276) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148056197) (lf 837769592020877366) (lf 12148056197) (lf 12148056197)) (node (lf 1035941177349128326) (lf 828744804740546580) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1108016365720846502)) (node (node (lf 5435957257) (lf 1053958870097805396) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131685) (lf 109959216431168) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 7674593220167616217120) (lf 114912724082829) (lf 114912724082829)) (lf 679987)) (node (node (lf 819742003734659206) (lf 116553870213144) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550856883) (lf 1053958868151484500) (lf 12550856883) (lf 12550856883)) (node (lf 46734747664404) (lf 972888577166475338) (lf 46734747664404) (lf 46734747664404)) (lf 3227925)) (node (node (lf 4228112407) (lf 810742498980167724) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 972878683709308936) (lf 1564735) (lf 1564735)) (lf 6376054863) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 94567328481304) (lf 1335429) (lf 1335429)) (node (lf 2214830097) (lf 981879284820557868) (lf 2214830097) (lf 2214830097)) (node (lf 35738289045536) (lf 6493920523659648335884) (lf 35738289045536) (lf 35738289045536)) (lf 7181492323)) (node (node (lf 112709673787525) (lf 100064618807350) (lf 112709673787525) (lf 112709673787525)) (node (lf 15503646887) (lf 8486457137089800208438) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 6125039690877872898070) (lf 57729796874249) (lf 57729796874249)) (lf 61030076604459)) (node (node (lf 5570224147) (lf 119856096477274) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 918844282663174216) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 7969849213937586257956) (lf 16040730831) (lf 16040730831)) (lf 66528373178456)) (node (node (lf 50031738740763) (lf 128649974693912) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 125351842578518) (lf 1499191) (lf 1499191)) (lf 48934106603593) (lf 3178789))) (node (node (node (lf 2483101701) (lf 9329049624) (lf 2483101701) (lf 2483101701)) (node (lf 3422855203) (lf 1026919677798383668) (lf 3422855203) (lf 3422855203)) (node (lf 42336097181763) (lf 828744804203675660) (lf 42336097181763) (lf 42336097181763)) (lf 57731139018789)) (node (node (lf 253963) (lf 112155286831111) (lf 253963) (lf 253963)) (node (lf 96768164659336) (lf 1053942376416755766) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829979623499) (lf 828759098526138390) (lf 58829979623499) (lf 58829979623499)) (lf 62129856929871)) (node (node (lf 46732801155093) (lf 128652189565034) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 8634058121173113978952) (lf 16040452263) (lf 16040452263)) (node (lf 101553901283135817486237712) (lf 101166479114282) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3187075)) (node (node (lf 8043618171440365453450) (lf 819740902141902876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 135802505322663) (lf 1053967665184194660) (lf 135802505322663) (lf 135802505322663)) (lf 8120901657) (lf 3211569))) (node (node (node (lf 73735) (lf 94567329038380) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 1035926877187522612) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 7969732107153134878732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 61029808136231)) (node (node (lf 1695879) (lf 954873077803057163) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 102262635151418) (lf 129204227498147) (lf 129204227498147)) (node (lf 8043708269824413548682) (lf 6272613645666841002010) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129856913457)) (node (node (lf 954862087049461892) (lf 98963563118616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3691421747) (lf 1026932871938097228) (lf 3691421747) (lf 3691421747)) (node (lf 5839151123) (lf 972881980096708670) (lf 5839151123) (lf 5839151123)) (lf 3244301)) (node (node (lf 87971467575444) (lf 1026906483659030556) (lf 87971467575444) (lf 87971467575444)) (node (lf 34088820293658) (lf 675614717875765256) (lf 34088820293658) (lf 34088820293658)) (lf 122610245066955) (lf 3211591))) (node (node (node (lf 900799099506311300) (lf 98964099989511) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 125906229502117) (lf 7527172402059630149686) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 6272586620770541846548) (lf 57729259987013) (lf 57729259987013)) (lf 9076870067985174806694)) (node (node (lf 9731940489) (lf 116556286296075) (lf 9731940489) (lf 9731940489)) (node (lf 26391299309604) (lf 116556286296128) (lf 26391299309604) (lf 26391299309604)) (node (lf 13758972044) (lf 828759099197227040) (lf 13758972044) (lf 13758972044)) (lf 2023603)) (node (node (lf 819742003734659206) (lf 918844280247222296) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550824083) (lf 981901274516242516) (lf 12550824083) (lf 12550824083)) (lf 118761551708308) (lf 3162391)) (node (node (lf 10805829783) (lf 819749695953223724) (lf 10805829783) (lf 10805829783)) (node (lf 35738356211759) (lf 891787497708224520) (lf 35738356211759) (lf 35738356211759)) (lf 14967070927) (lf 3244383))))))
set_option maxRecDepth 524288 in
private def p37036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ba60ff8e2380d2388a773c083023207140d14ee58c6600da771c12102f701a40bd417d80d205f2646c101045905de03481ff02ed316662c81c7038a30a262ccc5903923232770c31f01f210741a74e3f80d207fc0be47b59c7e1ed273dc1f300c60e9473d4edf838608c2743c5fb1d0e102a740c1db046111de03684769c83128c2a64e119c821f3e40087ce8f5f3a043d747ab865207cc1ec8e1108161eac40a87ca8fe31f443f8478b902e1e2a6ebce110596375a76ec08101de0bf402280949db70d8437c4ed983fe039a732ce6505ad367e0468d9e9daf175437c476d8a4e19fa146c063051903263b680c89dab018c1d28e369da70444768c51b01cd3b3e0888ecd8a3a039a765c7e101311de640787789d931b8429f4ec7883a08aa762c7dd0e9d3b0e3c687de9d83070c1164ebf885e3a7271bce3701913af61918e109d77044475c47eb90321faa75cc08d065e039a271c08f09c51d9e02f80c90ece205c3a78075000a385275bc10d045d38e60648e3902dd139604784e49d6b01ac19880e69d6307cc0418eb09d670e947104eb1823a0e9472b4eaf8e2a1be2756c03b01313aae07a850d0e893a9e282805f085e3a9a754c05f1d4f121c2304ea581ea144c32c87449d471fcc29f47718ee20322750c0c90ece205c3a780749d3f017c0c3816e9d3b1a7c2654e9b8ea61fda3a2c48d0753017c3a243a387520e8c37c4e9987b61be273ac1871ce93a5e3b380c88b1b163437c4e159c2a0a32743ce8701913a4602f8e909d2b1d4c3e04e9381e601e602f80789d2300fc0384e8f830e03cc18e8e209d1b017c7164e8b80be010424c80729d1310741aa4e2180be390440087af051600440028e209c83017c3ab87871c8138de71b82909d0f1db43e6c80f0f99389600b80c91c4a1d023ddc8010f753a160908e8380d208340bc47d7902a1f5a3f3c7d10fcd3a0640087928fc31f8406447698ed20322713c3d90192389c0d14e7f9cba08aa73ec7530ebd39ee08e816c85a70f641694e798ab617cc2ec4e77810a0b4a73ac05f01e607ac115816d0f061e6a739c7fb0fa21d92738c7bb10021d8a3b7c76f019137561b083868f671ecc6ea834e9c63040471847758eea20643a84e6f86c20f7a736c51f01cd1e9e07f87a69c17033c06a8e0a9cd701a410583b502ed39a6083822c9ccf0d841c24e65819238943da4e63902e1eca730c2430cbe0a4a72fc8150f5539763cd8753902a1d4a72dc1c5045539660c3822a9caf01840648e3902e5395608782349ca71ed471f83508ebb20643ae4e0f9c1e0d42723c08500c6090c72382d50f52394640c87b49c6f38dc3d54e4f80c6391a719c1e9038e032404b87e18ece205c3ad47a78112013c057474d809e01440f147498fce03243a687708e7f1e9c3d7873f0e921d3c3f28e328ed71dac064474581921d9c3b5873f0e8a1d3c3f08e339c6601d2726c8150fc1392e1058069076a05f2724c7af10021f92723c24305193916217859308cd390e073802b02f13906038800302d938fe40c87be9c7b023c71dc51901cd38d671a80c88f0720543c14e398f0638de40a876a9c6b1db46e5816c8f871d243e14e33800e1182718c08903b6382a3bfc8170efd38be030803f01e6061c716c0711c1b0324706874e8f23203c3c84dd79bae0d3a70ece1d0f4d38ae0f8816c9c53205c3d3478d90321e323eec8170fb9389e3c68e2590321da20dec08b0379388e09081768f0b1e1440787ac9c4305b40388e1f8efe387640b874e9c3720643ba4e13811a384a6e1c08f1b8538663a487ae9c2f18643514e158f5e03243a4876e9c270ce417741c181160702708c2430515070609481c09c1f03243de8e0d902e1d9a705c055015d382629684f89c0f022c0e04e05843a183a701c0a30a013806385868b0e3d37fe0ce81cc9bfb0d142104dfb86de0e5a6fcc24d006d37de11384229beb156c2ec4df38442108a6f8c169075937be098812f0e0d37b61f783f106fa0bb26f5c031006618da6f4c25306760bb26f3c7150b5205a42cb4de586720baa111c34d0446109a6f1c33705d9153e26a84f88a8b1514069854e8b3f167c6f0c5530ae5377e1f783f3011a092419c82ec9bbb149c6dc4daf872204940ac4b6b886636ba5b3c08f0a4210cc2724b6596ca2d9c340868d16d92d9e5b8868316d52d965b48b670d0e2d926edcddb181a12146044ddb8936303c2448c069bb30d446ebc7a71bab205c3de4dd3819e034c30147c7902e1f1a6e8c0d301c608ba24dc49b0906302a237c06d08dd373e033810700fd37363f18dcb901e1e126e4c3710729371e06c80df006d0936125824d0e0d3716036852108dd370e29184e49b83019c08784a900fd36fe29580e69b7b049c2b54dbb8a3a36e610186029b6f041c0ff822e846f04840ad4231846e033c1184db58a3a15326d9c0e1046536c6086835a9b5f023c29084de9b5b09e43284dab840608b26d4c0670a3612942384da78a3612942374da58e1e368e2df87229b4312fc2eb4d9f86760bba6cec24f05d5366e25f85dc9b3319c46c24d978e1a16bc3914d95826206ea6c9c5a70b662de26c8c70f0e45363e2b18565006d36363918d8b8de20e126c4c34b0dd5361e1b383f907b9361612783370549360e2f98d818ab6175a6bfc5a70b762bc26becb070b4a2bda6bdc34b05fd) (ReplayFast.packedGroup 6 0x38e280dc71b0e0d1ed618d834f0f6a39da80cc31b047a0bdc16a50178a2a195423050158dc20d52809c205025205fa808c20707d20ce420d500f87d23792806c3f7058e0fb2805c1030165402605681e4a00f154c2ce8574a00b185c37c50038c2e190a800c2710729058609181b882bb058400e815c9fff15842be4ffd815a0c5a7fdc68f0dd53fe6381864e9fef15842bf4ff586e20fca7f9c5610b053f460568fd09fe302b47f7c1b303c53fb62d987229fd709e41ce4fe98e0219227f3c2e107e53f962f885e89fc7189c3584fe189aa179a7efc1b30bd13f761ae83869fb715d437787229fb3089c3094fd78dda19027eac1530b0524de3158629006d242649b89091fa71c342d387229fa307942808fcf842614b43094fcd8ac2179a7e5c70d0e453f262cd87229f8f05541cd4fc586960c027e1c14103a13f0613c83949f7f0b843594fbd8c4e192a7ddc2e107d93ee61b083e29f6f09241764fb58e121c8a7d9c53709e53ec639b83ee9f5f08840e74fad8c321a9a7d5c5550bb93ea603187e51c9a38643b5800d05193e9e043851110113e96044810101cd3e8e1ec840a9f431d743ef4f9f885e12347cec4611f373b1403a4f998a4e07f42f086029f2f080c0878ecc9f2b01842c98d7f1b9a05ca7c9c1cb0129101618f841d08093e4602080f5093201d27c7c62d0d613e3618f841d0ede1f3c2024f8b808212042308f899d8a01ca7c3c04f01613e1619a851f0db53e0e09481769f03081409481b89b2b17846ca4f7f8dba19543644f7d883a07b473f4f7b83ee0e940b64f79837206f409885e69ca70bdc11e8e529eef16240b94f75841605e2772c6351dc93dce2e886029ee300cc092812708ee3dbe333866d0e0d3db608682349ed7038411a4f69886e10d43834e27810a0c947134e65810a0c941ec8e649ecf38741464e7b874a39ec3c2828a9ecb02b41ad4f63803a05e27b0c51b08e13d7e2aa85d69c9339241474f5d86de0e527adc4a700fd3d661cf817c9eaf00ec24984ef00e63d5673e80969ea708340bf4f518c4e192276cc0691db13d3e30b86449e9b0c9c3b54f4b8ba206a27a4c3d9064a1e2c7318f4700220b5a7a3c3d903e6068a7a2c333041e3b3a7a1c20f1b7d3d060ad8161024a0e5279fc62d0d6d3cf6215845e9ddb082c0348eec9e7705e4019846e87830f041dd87069e73149c23b4f37863a195c36f86c89b7f0d046df4f358c4e1ada724ce4908c93cce3bb875e9e63082c7784f2f8a4e11ba796c78b03493bfe17d8efe9e5713bc04b4f299d7a0e7c20d4f278a3611ba3a3c16f1b961d1a792c51b0a8d3c8e1b083dc9e430d9c1ef4dd9863a195c36f8dd905193c7e2c981729d4720247514f1d829609ac01b4f1b8ae2051a75fc2f51d7d3c663bc87469e2f082c0be4f158ca611da789c3d50345093612682849e231d4c03a4ef781ea127477b4f0f8cb23c3621584609e17146c23b4e238416388a784c3411e0f14a40734e538636394c16a4f05806204ac1cb82849e070fdc2114f0187aa106a77fc045047a025473882d49dfb070c3d347b3810a0bdc11e87b29df707d44044ef980e2387c7154ef78dc2142c29f4ef586be0e12779c53509e13bc609081789da7155422285729d97061c7154ebf838602ba758c4790b990f360808234878b0f1437f83cc9d5b0a44755ce4908c13aa60ff82349baf018c6eb47b386361eca752c0811d9538560318e149c6f018c71b4e3381da38ca74fc0871d553a7618e8ea48e7f019439f4e2f83d638ba3d5c0630f550b4e04282d29d130c7c7444e97810e3a72747c0871d7d39861948eb09c8b01947304d7f8a1e39126becd7f1af9391e0368ed2903307ac74f481783d63a3a40ac5071d51204e0408eac90230c8c723449b893a126a03ac05f00e901c602f807080ef017c03b407380be01ca0d1c08303450a2e031828a8133020404c409b8102026a16ac08505a9069604181a48353020c0d4446380ca118a230c06508c102560408094898f021c263445f80ca117a233c06508cd11960328464834f020c0d3428f80c60a3a149c06305250a46031829082e701840b9416f80c205ba0b8c06102e105b6030816c898b021c26244c9810e132204bc081012d203e29b84f085af021416b44cb810e132a3a1c8150e85200e40a88028f4720543d14777902a1dda404c8171d2d1cf640b873c900f205c40447e9902e1fa23e8c7d1102520163e888068ff71f443fd47db8fa21f6a400c80110211ff640088048f4b20043d247d5901e1ff23cec80f0f391d0640c87408f4320643ea474b90321e8200bc74b002d1d1e3a380168e871d0c00b47418e82005a39ec73d002d39fe079805f1cfd3af60318ebc9c5704740308e2a9dcf07a47734de9811a37a26f1c08d1bc537960468de49b5f01646d74da780da369a777c10f1b69137e04784de816f022405b40b3811202ca6ccc06b1b31138604784e0854b01ac15242f3811a0bca175c08d05d50bb604682ec85df02341774d9d811a3672178c08d05e111c6036847082ff01a40bf407f80ce01fa058c089016102be04480ae816b022405a417980d205e26cac08b1b2906ee04581ba8373022c0dc41bf811606fa239c06d08e511d603684749b8b10cc6e24d8580d63612646c1db19193bb61a08e6c8f671ecc16a4eeb8e261be273fce7f00e1)) (q (ReplayFast.packedGroup 6 0x44e28c6c3f3060e377a8c5cb8d089a2db28c4c6810d1e1a345a75187969640fc5a2502b826240aa6dfc06701fe36fa8c2c4a921e9460e11d832905153e1e07f8f86a30315842f4517f841205828bec631006d45ee2d9871ea2f310b427484c49bc7093c6f14c8d83fe32328bbc04d092218fc22a4e6b825239aa8bac63309a61ac28b9c247054945c6170830ea2df1c2c39048f18b66169c478516d86be1be287cc65f21f145ae0eb80b0a2d315542b944899d6212228b3c7a9051945962f181baa0bb39dc3dd905ca2c70e7c8084c4d8396071462651618dfa1c141e7515f83f245762c9816ea2b70d2c2135139a272124c24c8d72a2b315b42e35155839645528abc08504861d028aac0ed012d454e02181c9028d3cce02180ed1e6545463808582a29f3fa42c15137890a44da8a4c3a5102d44fe3a78070a27b0bf404c5139a27e35826edc39f1c6d351611d828a97eb0b2c6c34bf397e62fd424b8d4497e7122c23e8bf29acb03d418e88091c721d3c00180708913122423c80df019a1532250cddb1ac612846b24ddb892e44f224dc481091a122c6b6448980da019c6ed849b091244e460344898912122c6074ddb9bb6452489c4ddb80da019c6ed8c10a29b090c70a514b84be0e2a8a4c48d090e35e2727c3231c9d451e4a0834b11ad44e603691388f7f1d2c3df5145981611f46025143921a23141a5885aa28306cc88051158e32445289fc49f1ac944f624c8d74a2771bc41c35139a272127424f8d74a27335c42508d72a26f11fc60051358c4a192a719c0831c6544ce3f587a88cfb0ca475946798cfa1bec33c5131801e119a799c1cb1e6544be2e68d74a25b1354358512b815a1402894c23b220d449e21784c49e67025c7998146a24b166c3074f9d802a00147ce5123808201cc22a91218f421d4288fc6170c81342603480671a1133660b48cd89f1704fc2bc4cb588563e2a5f6ccb517da061c678511d97ee06245ec4d0998ee34245e6806900ce446e0c08bd89a1301a463b806717c131de6848187031a31da684cc890306328a5f3c2930f0a05ca5eec1871a112f46034806717ba2f9c0c08bd0a23306cc0ef511782d2327c656865919494456035806908220ddc1e748c39062089c4614cc580da01a40338cc517ea061c682427f84fe444e7fc8394a22301ac034836f0795443e036806b221b189433d510b827e401a884c7550fc6121c22f800700e510160f68404a20f0c7470a473f8e7e0a32882c7010e0a0952881c2f322030ddc1f750ff840a05e287ec42b08fa117a87dc23b21f30cac14650f79e221fda87ac04f01fe01fa879c021005200bc01a8d8f0b0143c628284e9098a114c877c7d70fd911c62948470a1db18b435c50eb81c6034c11a50e98da218b433a502b8bc2381a3c9c3d905f21e4c0d18003002240aa3c9c7930f221eec3b082d3000a0252873c5d3035140ae18d902aa1cb07c408e8172a1c704040eb80aea1c310ec38350df8bc62daa86ec3230525436e096817ea1b301643274e4380d2390a86bc09303a53c2e2588f0b0969435622590d38c321902868c6ef0ae9433e3468643219b1bb439050cb8402408a864c4d509fd431e3128648a18b0dd40a7839aa1871af430f86a2a18302b41894f3f811e023479f50bf97de34ac2408d2ca17b348c697869f1a7142ee12b8642a1730224046827f062942de1388310a16b09c41ce4f679ece01d2859c5f10c2142c609e9086a15f1c4c30f86f8a15b14d437250ab811e022c2f550a98a6e1832853c44d0c81429625f8d82a14709e43254c81991232040e38c20a14304d4848509f8e1e1c82482cd97120942761af9096a1370d7c1c350998112022c0f1509782760e1a84ac5110d9620043b7509384be399a643c6190c8531fe1658c51811a31fc62881c70392321a628cc7f0112023460e81c518a142462d98fdaa11f12fc351508d8b6a320a845c13503c54226047808b20d537c638a8df0a10f154c842c5a30ae9420e09a8386a103186416584bf0d4d41fe09f8574a0fb022404581e0a0f7095c733506b8ac217b27cfc089011a0c5263fc089011a022c6238cdf039631fa671c50d1f3d31561388314989702240458c551895322e38783ac98ab41ac64581c918a9312e6258ce2a0f302240458ce11892072c64050778a9a13f283ac03b00e639f4409507386ce0e1a838c3f9084541be2d98d90a0db16cc641c5550ae9312e64181cb189541ae0e281c7184541a60e48c5a8e931d2422f50679d16419670f816ca0c70b2c1ee425184a2094c383506186fa417e383825307e54176042831b0edd416e088854aa0b3021c2878808a0af0ca40fd876aa0ab08ec131505382060c240595051821a413e10080e6a09b0434825c20301cd41262948474a08f0cbc183904584920baa821c05300fd4106348868d169940fe343868b0d062d2281ec5550bb140ee30c8644a073408c073808b07e540de27584e9184940d61a584209f133e2422f5033985a062c6095031821e04046154f9b8a0e121c7cd84649ca71a7c729502f8ba61312815c2f9205540b602c815ea05702547388e76a05319c415250278f221d8404b502583e204740d14e9b9d3614fa78dc04b1e35408e046833901cd40863598b668eeb125c2b8877500e5407e08b811d18291dd63ba8146a03b1d043a84e3980c2) (q (ReplayFast.packedGroup 6 0x4d0609a91f2a67f19ec33b933d8a5211ba841d0830b054cee948864ea58f0d2c963508b826a401a1c4c35f0712422c18153398122078a99bc25f1af5422e048908aa66b084c0ef533383364cc61bb841107dd4cbe163932d86ee10441f6532b81264862994c6bb0dcd4c9e1a5929ca64b0fdc88053238a6e024c279532186961ba255cc70b0e1e2ae25c4ca1315fa2d645c4834b0a6e1a1c375531f8a6e470a98ec2fd07154c6e77a8abe977b2ef43468693168d2ef65de869116a14c1632485830e0618ac21d930309ca048c0718519260a06ea98cc25f219d4c5e2cd8724a62b1c3439053138b9a15f2988c16918694c3e9568ab4a61b0abc33c530b956a4ab450f53098c621c1a983cde307d94c1628081d90b054c0e1f983ef06720bb2514cd9114514c062be85830b3604d489d52ff8f4e140297ec70307d94bee97a8388a5f318ac136864aa27744ec3914fc98e163f22137c62b04de192a97bc71b053e0f3a52ec95b1b2e297297ac1350b054bce94d8420a5e304d47fb52ef8b3615fa976c56100b2160a975d23505d94ba66c18b7a87eb0ddc1fa52e78b4e2dd2972c34525614b8e2ad8b7aa5c3360c52952df8aaa4b762a98b98a5b7149427152d990021f9231dc63b0df14b5e22285b122d14aa614f92a8a5ab097c6c652d386ba0fb27edc13f1fb54b4612f8c86a59f1bfc3818674a59b164c61752cb8ffa1f92964c35f1dd54b1e21392c7060937f61fb8dfca58f072c1c552c58b4e294a961c1b30bd21c0438292c19bbe193a95fc7031bbd4af638d83ca8bcb179438352bb81220c12922c0a324894ae612f91eaa45748ac1c452b78122074a95ac19b03994ace8038ba0a563084c2134f4f84be3d3a957c057016d4ab612f8ef4a1c310e487052ab84ae44d2907d20f16ed4aa638d919aa54f15442ba52a581260c0a951c05701614a861af9290a53f169c5bb49db8b4e276a94ec221084d4a6e1a2830ea533095c328529784420fcc1f6819b07ee3ebc2128091068a0c4a94ac10501614a4e1fb8420a523095c1c2528f9f0e0c5a946c61523c54a2e2b481b70bd14a260488316a397472c2bb5287889a15e2942c553250711342b9528188661484270527f8e0a0fba93ec275061d49ee6c18a98a4f33644518527787da081c0dd527581223eba939c5190afa158c2b084e4a4e314642a6526f829a00da936c221244949ae3468691149549a6346869113a9499e27285190a01499610e8612a3c347844e452638b7649862df8982929b08844a6525f8b9a15fa92ec68d0d1e2d4a92dc68f0c8d49662cd857ca4af048c0ac52558b4e3642474c48911d1494e1858309057548ce07080e32465494638886f8a49f066c7dc524d8b661c92925c54301cd49261098422a48f0fac383524582be078a921c29f0cf14906019802102bd48fe21d84e4a477104491d523d846a078291dc7190e7548e60a08dd4a35b46b435352378e2e19fa91ac253240d48ce179803509c948c61e4922f840a04a40dd522d9b062de2915c6f70ae948a612b864ca44f043c2a652258be6183a911c5b32331488689d8720a43f066c8ee521d8dba184a90dc19b07dd486611081d2a42f185c3408640a42b0884307521381fa3a8a908c02701ba0bca907cfd31721483622e8662a417037401b52098b3a47fa903c2490c9548162d08fcaa407150c28052018282426a8ffc1410ae947f6140864ea3f71bd41c351f98de615ca8fbc9f302822e4a8fac1fd01cd47ce12b838aa3e305041c351ef8c2e476a8f6c59d174d47ae0a0838aa3d309d432851e793ae1a344ea51e58b662d2a8f1c2750c95478610e8978a1ab1a3c86a51df844214f430951dd844207328edc55322d94766127833705e5475e0a08221191d47562518678a3a7088458951d18b6216cc2ce8b38a39f169c4c751cd8aea472e37b8386a3930c7c07e8e0ea38f16c42d98a4ca38b16cc2da8960a387088430951c183fa08ca3c9c31f0f2546fe2df87249e3b09dc78e4e2783e6389a732c1f31cc93c160908f048293012c0a4518f8d0645ba884c0f7221143c621690f0a02b03f480a505780c6415a7cdc0f71f353e560fc8f949f470c947d14f7f8a2a3dfa73dc3291cf53dc62948f70a2af14b48c74dbf811236fa8a9c11922a544f6022913ca26f018c8ab44a1891a44da24dc49b0941439e0fa90e69eef07e47bb5055807e4152820c68320813cae0788f2aa0a30ccc8284f9380863e4a7abc0f11ead0b4e19282d29d1303e47444e978a223a5a747c50d1d1d39161938e449aff01946bf51798a0a45e28dec20922c945560219154a37707fc0bc50ff825243fa8dcc681200540a619f9028902703ac40951b786e20fb2815c209205536561048d949bd31aac6f44d9d866e36728d8d1a5236202ca8dacff309c546ce27184e1006a10e47ef82f0a363007c01082ed01ca13828d7c65f0e7d46b637985dca35706cc2f551a9836617a438283f2a34f020c0428fb8a34b034406982ed006a13828d1c52b0676039a8d0c6150c99467e12f8302a33b06cc8c0519b86ee0f1a8ccc68d0e4905262b88148a32f1c0c33d5195830e19f28c9c37107dd437617b8ee09f3b149419d86ad0db51cfe7ce873ea0d3090c86e4ce786ae0a12626c44d207520de626906919cd20ce42288330b4220da8c8c68f0d121a4c5dd518f890e) (ReplayFast.packedGroup 6 0x10fc0d99344887f10fc2208a671bda29549028a5a888337b421f844114b220e4528855514e64e246d04441907210fc6f684410bfa222425f85b31f56066c9988d91145d223e6c88a36911b14b42f8860c911316cc6c88559145517f652784bf25c111066f68a570b6636442ac8a34887f37b441c843f08822e042fe844116c62c2c5db85370c26089c4d445fd8b3a2e62220c5fd0aaa11048f6859d11122d8425f8da10c0a13c42b8937091170a6433d4889a662066c9b244418bfa15548b485750272050c44685590882283425f8d83143911062aa888f03860f544c890af1112366c2208da1010617d40d1878f218e24cc445488991122db24c8c55526c5223e1ae835f228e4d1c54b488d8bfa15542ac8abf06be3bd491486150c4a1be43898bc28bfb37b45c88b5d097e4ba221fc43f0bfa16cc39186f127652226312933a8fff09249af45fd9bda284457d8b7f0696109c11389908aaf16e47ed443f907210fc2ab85b30aaa11e42ac8d9122d215d409c81430bfa1ffc0cd92bf26951ffe2d985551b361c8c6c692ab157117f62d9863913f617f40cd92bf245236322fec88d111e16cc7d5842d08aa1f4c39e82591b191566998819b207a17c49a493568aaf37b42ab85fd0ab24ed425f927a8bfb37b4998932d03360b1c73c93a916ed1566550929f1b21155e6f68557152236442d38b568aaf37b4998819b1cf22d5a224c227084d10fe41c843f1bda290c2248a51149a29647698a66889310fc41c8ded246a290c22492790aae3b4c51445579b2228aa224c43f1bda48d45218d91145910fe91a8839038610fc224888916862ad45da8921124a287c5b185b1088a14cc2b985790b3e184c30684f10aae15640a181ef097617f444587fe911337b40e1888923a215541ea857522d204e40a1844508822a3c47588e714162d4c6d08d9b0bea068c3c7888b8e86096477a48898aaa2dbc54b835f215e2db4312920a889316cc22488891b2216cc54284452749222622485550b660f548b48d91089e1114220888b11122a2c4fc85751b36368409c85f503461e3c6c682590e8511262d98d9114fe38048638a94887f37b49d88aa517022cbc5c888fb142a23fc5ae835f0a6612fc27884f3089210fc9db85bd070e0e1412c82fb235a046478c9152a76f2e045ae8b91097e13cc0488aa506be184c1098ef5070e0bec09a91ad033607729d8d3b10b762a049dac35f27674a641c253b19b222a0470090c7153d4ebe09f8986a75b077c0f1810101654d0e998934326594eae2aa8d9aa46b4cb438c8377271e3fa43838629274248d29d4c4bf23594e9e2d993a58e461bbc2b953a3897e13c280dc62520354e8613d8650a73f18ac314936ca73b02a4280539b804202a493352c38b622a3a8e3c15f26f9290e5218a4d0b622962521d1c70b76290a830c5bb15dd20e641c81b325861cc41f783f10e0a1c0c1bf808d0bda418405490d903c54e6628e9397899a13e283bc089011e032c06c9076905b12244164b7996fe39e45bc5395a6020fb2171c02704aa0b8c07351d1a3a24dcc4cb85a916f54e0e9c1936ca72711bc33c538f811600b498153558b664e4a903c10f1c0520e66f6917324ce481c05480a3004a036c88a815f079a08d41e9819b1a1220d473c8838a40f499c903808901521bfc395923507d94c16343916ea40f499c903808901524d549b6498f931e39e44c852eb82f20f1291ad2eb01ba0b8c9b652078e021c142b5864f035e377a8b9c6290c91451e981923507e528c62f9860c945f28d451890a5145d37b66f6837102aa09e41cd4deda28e1584844919d036617fc300857d0b0617b4998814d02a6173483084e1250200d4014862926061bfc1e98ded08261ce4073864d0cea45cc03e82c31e8a12ba8a3d305228e4e449c79207228e4e4e9c58722a7234e0453285a912c14e3e5398a6714a24294532538d8c3e1af4352538b8e1e1c3451753898be629929c3c53d0c194e16033806d019a037c9bf538381ba0bb29c0c5bf0b4e25629bfc54b095d257e5318d9712bd4df61e683ef26f708040ef4a498d2629229bcc3ef07e20234980537792aa16a450e5375811602341f853738b7e169c2dd8980a6e30e1c37b835f26c54dbe06580d520fb08d483e536da60200dc9b5c1af26054d6e99881af26624d6c0d58178a6d312fc407530186fa0dfc01b51479fba451a6f6cded07e203448d8923ca28f4c147f492070b0604d41c386f706be4c049b14861a28e21829b3c53d1b11267e4cf84bf13110f360ef83cd03c54d966cd8e7916c14d8e55a8ab1152e2afc9b0c5f31b41499e93384fea40f0ddc208871926620fb40d5936105da481c128536188220ddc1f680e50676180c91d535f865e0bb2905c35f26753f762b09089233a06cc2c185ff0bda04d40a6815320c2138401a8fdd260541860d984d10e521cc4830920b1bd94d7621e8036a6b70ddc2088719260e0f3a9acc0e50c054d5e1bb923b08221c646f4c3ed1bd21c1a9a4c705247610441f6833b2691481e38287010822481c1f653498e0a4bac1f653059fd2160c982934909fd4d561be862b0e0d4d4e2de8fd8a6a316fc4cc534f8b3616129a6c5510dee420a9a5c64d04ae377c1ae8384a69307649a252c183364b029a3c19b1b354d1632492bfa57e19429a1c19b058e46b2969d2d30709)))) (q (q (ReplayFast.packedGroup 6 0xa442088d72706089c78183ec8c4309dc13584c19b1e160a12ec26b04ee00da12cc71b053e18bc235867a84a712dc2eb4143828610fc12982590b66130412e9205173909762d9825d08221c64998932d03360b1c90287230dda1bbc4fe8b9484bb16cc12e44c183664cc412ecd911f962aa212cc25916fa097454e93310336471a12ecda5132509660d9933116e6495454e414384a610fc5c3843f144233645368bbf02862ebc12c933114ae2e8212cca21177e050c5d78b0d125a24a455b835f1dea0e1c12e8259026a04e45e0834b206a109c1ff8401042608a40ef819b09823eaa1a4cb0d07ee40d45e04143961a24b449481b326622e8455b859d0aa6401c9168135028604e4310862303be1d0c10984230c1e109c1ff84010bee0d243b54cd9887e33645d78ba106e2401c73c81350336377c1cd4cd986e206cc6ef8ba121160e6a5bcc5051c4927f62ec89fd0d492dde2d98d8d22d218fc3924aa394ea4ab45604a9ba616299a529d2bb03c9286e3f4875a9423321c37382f7171d27f62f886bb0e75265618d905c92ef03f437083211c1d223e16386bb0d49110617186191cf22ed2171d22d13f9094e17182530b6611046c6825f240a466450d444188820b8c129935b26a920e69c5871f0d1a223a129c2e30882094c41c89770b3a2e9c50e825f207615c41c5497790724d6c985897722d2186431e931a92ef4c2c2aa8575026a25dc77a922d04be28724bbcab114f617cc499c19b266a183a41cca6514ce47142f9860f207a401c10985fd833620e2129c44105c6094c0d993310bfa167455892ad143917f62208a1084a706cc9988a3914ca471453987150aa618642b986f9089a0d741298a5085c711044ca85fd05c64cc40cd89330b4e364c4bb8a52926746645bc42e392660b8c2d38d9312ef2ddc507868d25a117f60d99331088226544bb82e3a33217f2129c1b317124e3c91e8ddf07e60fbc9818de3082a007c129924505c526565bd8a1514b2097c4ca93311dea2a924cac19b036626524c7c2c705fd25de2df91ce91e314dc7ec444192ee11049ad88f10336263c83785b3153639e48cc8aae95374814553498f8336263c54d8aa31cf2268a551c2271cf22ea48ad8a1c953726a450f8afb176d29ee55889fd9cf22ad24c7cb0b160e17cc81e48f1a6b646cc2e4837111e2464c9be873707ee04d4848898f14fa2b0481a8a00931f263c4fe89b7206a25524fed007211a2e624c7cb0b12fa2c1c2f985b519b125de220935b12ee464c0cd898f153639e454c498f8336263c6d28b7b132b39e45c0497787ee4d6c93c89771b4a2a8c53d903513f925de4bb8951206a265293cca1515fe40d45c9444186e206cc1f9919324f21cc4220527983660dc46ef9303004e0fcc6f19193082a2e2481180a303c2041c08682bea49711342258b1ea3370ddc983919aa47b00c49b55235815207921c4c25f071148b61af8eaea3db097c8dc51db8b624e1a8e3ce7916e546ce809817b00620dfc98151b18b3a4a12700c5f31c013b4e2f98ed2a28f089c8a1c5a9214314dc30948918b6a2242835c5a90c19417e2f985d69fb716d409f91cc9e330fdc81a4f07827e0e2a769c2271c0316a43074deda0be4c0a5d9c4b71f59130e2689300898313042618e24971f18643524a11836628425c4c5ff099a17aa508ca1106fe156410987051fbe2d662f8860e942328449814afd8a46180a55ec52521c21392559c54124952a860368f0695171a148014a57833639e2509c1b320d5250609f909a924706cc9be48fd86be156c75748f1a6060fcc01888f091ef3da423b48f1806a15ac1284891889a45a242dc44d21a515660ef81e100aa057a220c5eb236646c48d280e3247910fe220843f03660dc48a3443f90b6156421f8371271e4e6c6f6889111e223f455048f19bda23c42ac843f06e24e3c9cd8aa091232a2c52b91151b22224242dc43f10b6295c491911520de225a42dc8f7087e0dc452b9147033639e442d48f78ab210fc1b88a57228e066c014865124ce39e412b809122860c12461c0e30a8d1566220894106e20a0c9c78ded118615647698a1311ee2d6457e939f0a6e4c845c486bb0e2e19dc33a8707053238022accded17662e3c2d98d910ab22af2461cab312823c641b88283271e37b413c8dc907a22dfc46189fd1b4a25425bfca7b1b4a25da461cded0696109c32688c3273d2ace4a08ded1fb62dfc2d98d9126b62aca7edcded1e322d6c25f922c9e332504769c37104f23826850839a957314ac3014941928237b45b18b81176e2c2c29b8ab91351380621a936c9b4304b40bd4941928237b45e38b9116de2c4429b89b5157316d47ec49419bda2ae44a08a1496af043c11a80e30a95250655c8ded132e2ae44a08ded15fe2bee1a5844895732ae457d898d06e20a0c9c7938527564e7c9604afb9572263496b898695730dc413c839b026a42324a0c37105064e3c4a08aa1a73e428a54ac4b71c112a4638d829f07a2466a545c8fd14af0dc4141938f273e192252ace1b0fbd293e2f98a43844e183a141c15105060e6a51bc55b0be6379a51ac5370dd128be30f871323b528b66f183b307d928ae35e8a2986961b9a508c01f0062471a4fdc35d252127e691482fe932348a46bd4933945a495452948898a46138241cc13503bd17f66c88aa28883) (q (ReplayFast.packedGroup 6 0x1746528bd50b22109c74e871f11010176113881d0bee17e4244806d00ce01742c98be30846109c1fd80f51a1e1dac0208f10993f01b40358069193e164c67a40198b52036c066801927ba21b411a82271a2500662d485f301b603340348067004a006411a8bcf02b2057c6898227114a46744634d1380da01a468953dd8b52036c066806900ce08d45ed8dd49a2732a42c98d129063375409a8ff7240a20c29edcdd50b924f6609a8ff2917322e49eacfd310812f461fd842091734f546cb889f222a2f4445c93d7826a37529eac5a91f9622029e9c257058132ae3168fbe97a3036c0668069046a235c5e882271922060c65553c99baa22e24fec9fd279227f448a8fb18b522102666c6ff0dfa06cc7d88fde93fb3ed448a8fb511ae036c06680690e32227c420823507a627f25fcc5c9179d2f766668bdd17f13aae28a823b1d554f46034886d13fa219a9e7c4b70d614f3635684e0a797067473c53c98b4e16fc41a4e5d81e608ac72e807298eb12046b548519082036c0668069004a00644288159045e087409d8c74a78f060c0c08be8a03b407403a53c586ce0fe41d553c3971e095c163830ea5fb3efc17092fca7830cec1289102a02b0c8480a4fa383e63e8a9ddc18127754efe05684fe9b7f083c6df513d81de44f27c9c0ed1f254ef609091baa12b021c84a4e3580c238d27c6c1ed1f19375e1678dd69d57197c75590f8a77707ac5f25109892601040394f89830e44242438dcb1032004c0018f88a63b4c7421353b984ea44d29dbc05100fd4ed60878e6ca7670b641f853b1869610929d5c4cd0bcd4e962aa939f827a15d29c8c3352099428e31290a2a71f022404784fea7170f2415483cea7131bf437f8132a70f1c6c14f933ea70b03fc059479381de1e4a9c1c2ad079d4dc638186fb07914db614b8254a6d71e343a8466f8cde1c1a99dc71b0cf549e6980933a8b7716ec93c533ba67600da9b2c12703c54d8e0fe8e06a23707940f08123205934fe01b81af26f1346e0f281e10296346a63bc2cb05fd31be68e8c6f05f634fa5e6cc7717c2446c5e64d3d8ac6160a68dc08b006d3466045808d07e5319e10783ee98cb06bc0a581e298bf317c69e8c6705f6346a62fcc5f05ee0bf46324c5f98be0be468c523d836248f29adc32f066a1aca461c0cf11853cae0238f2aa6af0924178535586e20e5a9a8c2071c0d31e62758e32979f2f6c6478bcf030e31e25f2c11702dd2f6e5f28bdb031a32a25f2c18103062f92971d2e313ed4d2e34f82d4a69310e426f4f7587963dd41e3531b9cce2b8a2ddc5bb26354d1e26884f8a68b15a40d89345111217b29a2c5e70bd213840d88dc6a5bb188496e8b80835b06b42f4533b829a06bc9be531b950216cc547530b8e364b04383530787964ba60968706a5c728f41658a72a5c3192c38186290c560e6c96bc14b006d4b0e1b98375006d4b061bc837b006d35960318d649ccb39941e652bf82aa0e7295dcd8f006e05342bf529f815a13f293dc705078d49e69618aa4a0c316cc830525b824a049c383525586f60f1a922c2091ccb080c0ef45b184863992299c5330b6148f62b485e88b6311142d88d68a41b189c8f151c78b664a7a8d9cb93136e168c5d4517d942a28742d1895489871c147ea81b3098545a6341868d14dd420e1639082a12306cc2f6508b8dfa15f2841c4b70d4d41be511825f14e1130e3829089098617b282ec29707953f7612f8a069d5f29d43478a4c9bdb1a145e24de78e3619da6d2c25d072928462268a1099b318647574b9d8d7a48325beca2704be29d25b9c44b24b52c665d3928516dd2a9e3f587f4953b0d2c9584a57882a06ac1f74a1188962c8241cc44d08962c62310c55525c510fe34086bd14210d262d381438b7e266a014d35b028610fc0148fd3155236944cd4143887e00a45d083490e0a050c21f80290c4229b441c835d070e04d42bf859b175e24ce2f989331cf10d26014843f1442188441c8baf06922e82495c13521350d2673c8349243520e621f802914da3f740a14621805210fc1b8814302aa0e6c495892f0c4100a654e8a5700520ddc1b8938110712a8e3718e0e94af295c54ec02902862a6e1ae87052105295e0a1802906ee0dc452b8a4114ce46742f8939114862582507c62f22f9222e318888a92a706cc1f742e38b7e169c4a9402985c6283c2df85a70052050c4a9859b04be0e2c53dc1350b09283e01482e325aa4d6c7e58d9113fd00a61718a0f00524e02507d35b05c600a441c46238b4e16cc507444184be0e2697a838a85c74d6c311802914ae0b8c0cd838885c717442208a7b04be28742ad82e288831bcc30c8441174d29ee2e88ef514f50e26014862314ae0fcc16383890c322a6c12f8a0111fa28721c4ca2507122afa54dca570c32321c3528a9b1dea280254dc2ff0dbe2a8a52bca3914ca17cc2ad8de712c1188e9ad86229253104438c919a8c4700a4494862303662a6a311c1430c464c2a4fec22702d2328a494c14314ce06cc311c3ef0ac2467439b8dec8053050c0aa83970736377c0cd80290c464e3c1e8827704d624a46c88e79112a1882494c59b0b4e16fc2bf88351b1d225e386870f154d188e01481550736377c0d983970c460f440aa839b1bbe06cc9c78d91112e1882311c5a726a100a60aa839b04ee09ac9c78621271e) (ReplayFast.packedGroup 6 0x22bc34688b491e716bc2dc88f29287250c4938c7d120132468448023011200bc015801b005a337a480c845211224042da80d50046032c044802f0056006c01688db046a089c6488cdf82b6346c0af4c918112022c0ee8c8f027a215263ed0890b9131660118089005e006c0168d1a92870354065894320fa21524a1cc59128624fa62cc845043a035406581c3045e0224046808b18b2337c63e8ec3117a0b2c62a886498fb070c422802b0036022c4428159027631f262cc845043a035406581c3045e31642e880d90056006c2e9819d117a3b0c44281590276180c6484c598386023c044802b0036022c672819d18b222f47618158928750bc49789430d023cfc49c4425844210927e0c3d106de3f02762c03b1d8a4f42876c08f011a43b2a23c61f0d7a0b2c352544584ae0c42a21c0d5019608d289cc48d2271107e10d841ea8830ac433d51978dfe465aa1fc2f7183d50f660c863f184950ee1bb8d189feb023c04686b69d8702340458ff4927735fc76190e690bf217c49d82cb11694f9e38b862d27cd0e0601a8033070150e62e68ffea2a3454432753098e2e4c22908c315062e484475c54378066159c867c5ed219e179aa1ac0a5062e04442805433a6f20b749ca5379806e06dc9bc543189a213faa17c08d011e3cd2a16c2e122e20d9618a8103016104de1b28137070d50ae18487a6a853133c27c542786821acaa12c537131945a6a128a5894d345a4534868714d550962268a50a847178c6dc4171822e05c2a10c23b051d507e37a8384a83b16e44ac541b8fba1f4aa0ccea109f1505e0fb8be4a82b043418b541381ee4422a08c6871359503e4b0825f135d50364ee813f1375502e5c3940997261a045c654078d0226ba5c5c6870d1a2e0a5c2cb850d062e2a112c04b0449501638d83cea80718b435954018c5a1b3c35953ff861e37f48db53fd87f2361c21093fb858e4a6a9fcc41127eb0ddc9fa53f78d762e3a9fad33121fe0f3a9f9c34517c54fc61658d7aa7df496c01b53ed853e4fae367862d27d54c1e1e383cb04164c1c0bc53eb8e2e19da954c411255145fe2f6917f0bcd4fa616e83f2a7cf1b3c33a53e380aa02da9c8c52b2721319e1048c66973b1a245ce5385806a00b4013801f27293a5674a8e90a1df10b426390ef08a9330602793848bcb17941f94c49a7c63304624461b85fa005400387a90eba1d2c89e82650c36110c3204f5d87a23d729f2c08d06764ed29f1c1cb18914f865d289b30b462e329efc32905214f76268843ca4f71bf493d4ead8cb20ca47564ceb810a020c67553db8d5a0bb28d7c515235d4f562c593baa7a303ac03a53c986760bca9e1c51b08e9447622386408b330eb437b859899c31a348694c85985a32140e38c8e9893314c0e28c489983072467047a58f4a1d8a5f8d11d0326061c6654bd797ae064c0c38cc097af2f5c0c48bf0a6d700c40ac52d9823a05ba8bed25b02b1459e08e81a4a26f0944175512583d6061c72e4c7b830e31ea88ac2511bc93a5674a834ea1fb00ec03949818b162602867c20903713ec6106817c8f6b08f417b87b49a130c8c68447b3983e30643d98c1c9ecb2d840b48a969e3f060461049cb8fb61d924a5c94b044e272a788c1071d513b361e681ff03bd3b26028815e9d7f041c11a4ea18a4210cc23b48058cae43ec3d888050d293a767d484611c77003c00a8e149a9f4b643644d138a2e142c3064d0f8a2e1b32684d13722cd33d63c187430aba2f92653c4d50bd93296282853e88771c042f485ed08762222650c52309bd188e311917c993f363c2be4c8b858e3c8a5f1c6192786190a5eac5d319d127f632f86571a9d231e17382d9005122e60fe808b021e38ea455cf471d7e0b4a452c0fd1d91221e3f380169103017c75047c581fa0d4429f87fb0f8921ce01e8119038a03cc0d2936b00e521b6274917690d307e42c48be490cf144c87e48518a0e162c87e48318216019c1078ecc9053023419b80e6904b1434217845e904304640f481a48eeb00f43ba481d83e205ba2cac1f91e3d0896215847d0ae2114a10ac6270d65037e29b86108033006448a883513fa036c066806b00ce037c4628235044e33146858cf30cb2241c88782c1121a240c12b90ce81bf006443989fd07a6445445593d7118a20d411380cd01b608d448a85bf00d2019c5e785c91e0601ac03483cf01bb1c142c140198032169c7d8401980323f2c420405d81ea01d200cc01902d20e7c24480db019a01ac0348067046a0f4c68493d119462f6465b813506be089c10a82251986235c0208c8b1baa0ca42038f110f9500669ea80db01be006430185f1019a08d402e80dd1fa6235a06ec2272249017606e8825222a017206ec06900ce16a45ed80dd222a16547e988808b2b365c9e440dd87a6221c1138d0680bb208442088311051006645c93d5003217cc06d80cd046a017406e8227118e221c88a93db114903769ea80dd1b2e235a06ec8b9019a036c11a93d500ba16a4036806701ba16542c98be3198a060c1e991150e464f2206ec8b9019a036c11a806d00d232942c893d500ba327c2d485f71bee019c03480cd01b608d45ea806d194a122406f80dd0652207439f80f701ea03ac6538723194230d42a58f6510a1207632c8cac80bb16a42fc806d00d2019c40e886710da44541138869193e))) (q (ReplayFast.packedGroup 6 0x41c03387e51c3232642958cdf8c0a30ba658cc1f194b0ae46104c998c0a30bc10180e706320cec19f8c1d1836090c32c828c990b22d46184c8188f6309263fc2f706a1318e1db8c2098b31954612943d08fe405c965869498ab10bc74787ed1c9a405c23f8c2498a307f460b4c4b87663082624cdc5184d311e03187711c2a1fc400a84ca987b034c19c830706b530de042914c981b30748088c14980b005487c4c0381fa0cac24391ae92ef3d0c4a1c023186120c62868507185230ac04788309263178c5b3491f8dbe195c011831d00c608e40068015000a090c60e833905da0bcc17a83e906a230543e08e4d0ea6405c03a8c271792247c617851703ea244248fc06d0672149c1078831204630ac083850b12ee07a460b491d8dbe195c18e86c692371b7c32b831d12220214041800d183a30546ec828d07d20ce417a87b105de1f4434e86c892230c740318e150ede383c11c824310020bd460e86c9201e379434e83e52605212632b88f310912416290806d0cae408c60e82431c9e376471482f70e9e30646128f91179223d615b8c208ff3031461588b5184e1fe447c88f5184523e60fd81f3185e178c60a47f98866148436f8b6b09ca139c34e853f1e6e20043fc48f5985622d4613843300da195c06281e700460c7447a8c1503e207d46098c2f0bbe3a840bc817d003a0e7c98582910c5a1ec421d87fb09ce229247ac5e3185e07e46098e6b184123266158653063a23cc011806f068a1d9c283850b0a12309c6198c2f00da234460b81131e86308c8a48c13041a23246e248f3800200347b348d18ca6080c293806d0ce2306c618831d00461b647cb80e71856041c5e4849f11aa30a44688dc491ab021c282876691a330c461581071792127c3388c1b0ca6080c39c8c231192304c1d28c2527be38747c848c988d6008c333865300da23241cf93df1c521d3c03a803902f204b498548cd83ee43fc60948c982fe436c0958f6e9183304c8198eb2916b22d480a8655090a0c8437085071182232423048c18dc20c8432a84850a0e230423288c98fca200436548c18dc20c8432a85071182202c36548c1802a001c00786e1064203f445a835105ea1954242850700ca1d4c72f880300ea0a3434c8bc918360aac60c82f7183a378c34e8f7f0fa21dc410b85f90b4e183a45ac65506421b8428387bd100e1b2a457cc1f064203f424391af183622bc458c2a9184122be60f8c310caa121c37080fd183200fc03a8f9b0eae1ff47e98698915b079c0be48a9a0263052453d0f9184d227601186dd0dbe30ac60f83331c8d224e05081e490fb21f460184871ad121f623d8481181921ee6248c8090f3341c5f0818b194521d60798e5890e321c417d82f7187921c661b82f9196121ae57f89cf0282290242fc85f193213b4615485f89de13a4614485da38e26d42da8b9090b303dc87b884a90af10ac80b484fa3162eea426c0eb20e9212e2748ca490930cac3b348479ce614fa41fc1b5232520ee009845e906f0fcc10383ec90671c1c1f286b6905f04bc0dc482782164eda411c63f164d207e243847b1809074630f908e81af055484c402f85963f12011c9430112022ca218833104e50bc01180d7005e21d443e887b19221a1c0ee8879108e189462891e30596215a017c023104e510c4a1802f192220bc48f8687226a2472017c8272172035c1ea942f288600bc4a140d78046510c0e88ec3115a316442480d7114d074601188332886250c43a886b19224464411402383a2008c41389431d8622d434390a31161008e01181d1906641f2011d44300460f54413942f128642e4017c85f0d0e428c044808b03ba21344988c7f10b9008e419944300460224017801b005a074440f887d1a36213a40fc1d1104e20cca21894300460224017802b003600b4343881f19bd20be13c8826903f33940aa90a31099074609a83d5104e00ac00d81c3033a056485c938f03a220dc4178093103d20de9c785d1285e21dc46090b910b1209e4a188711d8622bc413891b106e1a3441f883b109e0674425813511aa21de10d81cc9097209c48d88711d8622bc4a188370d1a20ec427819d107e510c466821b20f2108c1e883f9113920ee438944318b120de4a189051075209ea2189430112022c8448c9103ba20dc43b868d1096209c41d48778112022c64881dd107e209c42748719066250c43e868d10ed217e044808b03ba213c42f8c50906f250c47c868d11e9208e423908910e2209c411482b87a237ea413cc9121120224045883681af250ca218ec31922035c84488a9105604f410d83d11911035e64890890112022c06b88a9106e20aa06bcc9101ae035420d8c4b2112022404583f91126209c41bc5b9106d230646888c91182229c41ec2cb107922ce044808d18a920f60478089011a022c0498c63188e12fc0ce88b2906f172441b8c849067250c4888687106623cc9b7913b289604ec863883ca897431c4265449827644ea479c833128624443469443107644ec044808b026a04ec0ee884a9067250ca2488f3106551261c1802b00364dbc0ac934e98fb11dc2554911928620fc488944328920224045813503ba31f2a24d13b128541f64a1887d0d1a1a1c43b8ce5a18e21e248dc943123e1a3448d49118b5e244263ec83f0276213a466c943119a1a3446a48af9286) (q (ReplayFast.packedGroup 6 0x407c6178c2301060e941488e370f5a03dc6e58c2b0b2a390461347bd8656079c0ff8c1701e65174424469580be01bc0f38dc10d2a517c6098c23040a07fc60a8c17010603cc4048c210f7a518aa38c5150a1614446138c2b185251be2518dc49e6f164c2324dc19b82080460b8f37030e51ae3d58bc89b831eac5e48dc1010630540fe8c17030e51aa6e0cbc918460cb40f38dc1030e308460b82ad0552080c60f8c31183230bc07a803f0a2e51744404dc19792308c196946b182e07f41018c15185e145ca37803f18320a9c6e080f5183d51be1018c2f0a2e0cb403081e71c5a03d4a36d465183d51ae7088c309e6f1eac1078c2f0a2e081c60a81e7179203cc79b869518613846a328e10a8d33b2c60a4e11a8d230cc5e48c2303ce038460f831f1d2a0e7c7084e959792308c20e831f01e622c460c803f1d2a0bd417b8c1d049e36646c282ed184e194c3568ce3185151a65e480f31846519460f86df1d121f04458875328cf3a4460c5465855a3082708c0f3083a38442045463855a307c20e94618dbe0d526e0c08303ce3704746545f83ce08041058207182e304c60a80f3030e3cda34ac0e3019e038406d8bc901760c9c1968321183a308c60f824f2196082c103820f182e304c60a901f185e061c1538c19007e01c477c874f0eae0e7c3bf87fd054a20648af86530b12309c616866b184a1934a1e849913061a5425186dd18553cde0418f09a02a3a32482c06d0046039c8118319067a0ccc60e8c1b183e090c784828d01ea1ec43e88f370d3e24146144ce58656140c3654027849e30741238c19005a009ca2f86711c5e3394613545f806a3dac613943f8b263e6e39c8c2e9eff19c47b5c52908ed3ac6105817e9b8300fc9ef4d45863e0cb460f8c330222147c75a4d1b821a3b6264cc505085a131a62ccc2508563162642c2af190a307a402c28f0f570ac4610428f9862041c60d88050f5630b41478c27094e35146e79043183a008401c8c19287a090c68d428f9f3630bc6128805183630c4011810700ce196423f842b0a2611843f28e4d1c321fdc7278c1d06760a3c60981ff1db24ed42928c2b1852329460f80fd0f7f1b8c425428f983630c432c8c2508fe10ac7cd8c2f0a2611843f28e191c9e30743f18dcb100a0a3c1d28c2118460adc15c820118323dfc60f428f851e00442ca47ab900a306c6188023020e019c61284950f7e30ac28f8c99184e10ac3d58c1d21960cec6118f971db230bc6098513074a3ab23d5cc31100a1efc6158023020e019c7b587aa99331efc61584a51b811eae60d851f0f564ed23dfc805183630c4011810700ce326461385291a8a30743df80e70f573b6410081fd1826308c60a83a50f551efe4028c1b18620cd460f80fd0dc623d41218323184a3064a1e804d05ee31fc3df82649b83306c4028d45183a090c6188107208601fc60c943d004200e468dc4710ca6393c3d4874b1842099415c943e900b30c460d8c33184a517c68d8c2d092a23d44024d1b9866517c6188c1b1a363ac44024d1b9862041c02990431b82129c6158d1b184d517e61886df1961201660c943d10094b2e9658698a8bb12646124f77885a21b26a2c529020e019c04690cb0676308c0738ed90652080c0fe8c13185e0e9480f8f770f0e38646a292cc9eef3ddc61684a71b9e008499e4f7f86760234083806727ca30ac7bf80e69e13008c32c8657184e3c24619545b8fa21b2a5f3c3d903510a4e0fb8061074a2f9c3b58e571cbe00441494be7801600345f35459810a090c88350e585261e1487252138dc2484aa2bc1eb03da3e0e60983bd184538be0428671184e019461880e901a6033c06880cb1c5e2f240858107238e30ac60b8c1f0a0e1b8c18d82f71f06383a717c23d04ae19c46138c3101d200fc24680750e9e1d44717874b183e0bdca1e82649c5f04446158e2f0a0e142c6138671186538be0868c1701d202147178325064e308ca2ac72f18654ba609592e89c5f017c7178809182607a40f68c1518460ef48094e1d9c3a01d2a29cc291d42309aa28c1871cb1513e18d82f71e0239daa26c48d1861512e23c80e9185640c408584a3182e2f24616819300f1510e2858c2aa7bf30841548c18a76f1a7417952cd91ea30628e3c0670212039a8c5c3d5229b070c0dc50f7810a0c943b5508f817a031428385050a12142c6138c29185e30cc0478ea12722234460f4ebb863a0c8c60f8ebb183941f605e80c52062043428385050a12142c60f8c27185230bc61988d11d4141e62198da6a0eb01c480ac0411849403e61083b718253e6e1018ebe9f07079c0f581e91826305409481789eff08ec18e850701fa14ac2928c2f1852021c7bf8c1703de3d9c8834f7f810e141c0328c811efe1f947268e190ed60a2c0fc81f5073e304c7c18c149eff10bc2308f678cb230c2454c1f903ea22a46094eb3820e40c45e48c81007e337a739c03f19c539660bf8c1299cb3d0c96648318a2620c46174cdf81ee01d264cc023020e019c672800f002a10bc6148d1b1932149472c865918360cfc073820319bd39660838c8100ce141c232858b0b0e304c61781ff21fe390c9c88f43182a0cfc60f8c2303e6306c07e910699cb339468dcc33116a32c2672c1071902141c64c846108be19642c585871836304c617833f03fe14ac7214c998046) (ReplayFast.packedGroup 6 0xe66188f2f0866309401c8c2b09f6217c248897e80733cbc010810b00fd009e01c8bc9004e11e40638289184d00e6013803918560a3e2498c24804f00e4615834f004e1424617828f232a2f22147c0391856009c2828c29018e309c1478c2d094e3712147c0391856009c2848c2f0406182c60b4027807230ac1478c17004e308c10784628513038c0678292804f00e4615834f0512230c5e4828f182e009c2328c12852711bc010807e804f009c60d803918560d3c14981e706523b52652c18918590a4e01c8c2b069e031c61380271836038c0438083018230a460a8433040a081c1048c13184630bc149858908de129c61648c3851e305c01c8c2b069e4654231428f807230ac1a78289004e306c0f3828f03fa08045e48c151846020c1948766869f03dc07d834e88eb201460b42898ca6031c613803918560a245e48805182e11d425386958c1630b223ac0c7184e038c23a42898d2a009c60d83290512308c7c28e1f28d11a5632980c7184e079c61280411102021c34a469788f63cf2063c0391856031c60981ff182e119610684638c1230ba063c0391856141c0138c1b00c6079c0638c1701f6118c2c98c2f041e08246118c15203e0ca41d280830ed638d47268e5f030e2f24232847918623c3c6124465804e306c06790430d2d118e01c8c2b018e305c07d8507004e306c03181e71186308c1038c1501063294231876b1c9a32042324463804e306c18e8c1f007230ac0638c170a0e03ec7c48462994b009c7b38c1a918700e461580c7182e141c07d802718360ca47b38292818f00e46158507004e306c14781fd040608045e48c15185e308c07b85931cc100e601c8c1f018e118e6528bc8807330c40638bc9100a305c0138c1b03ce0c7407c803908f212a42528c2d184e309432c842b1d3a384428987b1185e1f9c10684630b16304a01cc0e3019e230c0138c1b063a30c40638bc901c201fc821943d0ca2007c0108039183208ec6d4828d0f521d2c13282f505ee307417684ff0d5a30cc9c986df177136a632986591b52309a3dec475184d1a5e8c18c18818f30c40138c1b0d2e03cc60b81ff03fa08046098c1518460e940638e2b1cf6372c00287551df1031e0138c1b018e1a5c0798c1703fe304c1018c2f0402308c7248c2701c6033c72087bc9c930e9432c848d0b263ab400a8e488d2f031c0138c1b03ce1a5c6138659091a3a741948c231f0a457470fce1f00f13e16100820b182e061c60946978d2e207607180cf0a991a5e34b8c29010e009c60d9195185e031c23c84a3185a1ef403c874f0ea61dfc82b8c230416081c6098c150b12407c40e4697804e306c8ca80c703ce371423c84a30f7a309403c80410e9e1d443ab878b0f421ff44248c3327b60c8c18e8c1d183e1ab434b8f84a7b71ef40138c1b00c6079c7168083182a081410393da90930cac42446978ca630942518c2d08f24a045b384e728c60924a1e86970b661162a31c5d103ce038417983d5036a30542f481a90e0a04741f7820b1825517e12882f2903318b43568676818f51740638c33017a46546178513184e20643a7850f185201e4a3787bca32b009c60d81e7041a083c1018c13232a308a063c0bd018e009c60d81e70a2e51c4617820d041e4f6e4608c229c23031c0138c1b0cb2144c1488c2f041a083c60983a518452066714878b0efe031c0138c1b1c22194c727828d0522307411c801127b6304c1d28c230402083c60b8c2f1032143c2c48c291b8a128c61653db83ce038c0708205041a3054617850f185210cc3568f4b85e613941ea8f4a9c2302f40138c1b03ce4f6c6118e11185e08341018c13232b465460b53db841e30bc708c50f0d2b3a84614402783ce009c7088c17100a07fc0fe820304022f248198c15185e308c34a80831866308415682a91862307c60c80f5063e00fc9ed849f28c53846708946aa7b730ac9ed8c27091a144c44053db8ce2128c9e14e11804e061c6098c21076e0aa460c8205182a020c1568c1f0416308c18f8c31041a30bc34a8c3301e6079c07180cf0c1230ac6e090dd183a36146cc854d0ca6309c23c8513075137063e08c518ea651da013d46d004e17ee07c80f5069f305c4028bc8804f51ec0f380e118420ac41548bc91862306402f947928be1d5c61787c3004e308c18f905918520d3c60981ff182e107486e8ee128c2307417a8c33049e4f6a1a7cc210562009c611831f179251e43ab87c31862517c617875300be31441548c1928f61e2c3bf8dc11c2230cc60b81fd0bf6407c1a7915f05ee309c6cc8c1c804f51ec3bf8c5103ce082c103915d1826407c6138dc102de30cc01390288bf7079c0ff81fd040238ac6098c15203e308c1ff83f902de020c0d485fb0ed545760f3820b040e083c609901f22ba30baa3dc74f28f251aaa30c32128c151e6618946d28ef3e446124c519162314277cd45d00ed314660c8c5128d938ae0ff81fd182638ac60a4c518f562f2401f839f01ea01c43a7877f28d230841db8c3118263be47088c51182951a6100820b040e305ca348c12a8eb312c6115473893e03dca31c5091101517e106820f0406304c7088c168f7b30b4819819303fe305a34ac7bd0d2a30c23dec51728e230bc10690328d2b079c07180cf0d2a306c19586570f7a304c8198187182e07f41018201182a))))) (q (q (q (ReplayFast.packedGroup 6 0x22b2238c5030646306c0318129182a020c060801d01921dbc3b587710f22386472687f1074e30cc23885210a32309c615865f180a14d628180d308c2205429a44718252305404180c10a060c8c60d806301921e443b887f1074e30cc3b58e4d01a6045400e8031185211c417983d521ce30bc293851d184e30ac32f842f1d4e118429acbc908f201fa238cc291866140c04180c100c61dc43f8876b1c9a1dbc400869d08e2174c61785270a3a309c615865f085e1b242308535098d11c628184cb085a30921d3c503022a00c4294852b0a4a309c6178c290ba6439c2178668843f0c8c60d806302523054041812b0182045401883f703e6087c3dc84710f220e9c28185290a5614943b88c27185e30a43f885d321ce10bc1ec8c6309950e9e2388791043e1ee40948c1503e60fdc1918c1b010604b409580c100620e9c3298f6f184e1eb460e886d0b621a743568c2f1852144c2e98c468f5b07cc06081150066090c1ec8c371c9e06a428687a90ba230a472884e50d3a0b5a2d8c86d0d5620321d3c4710f22087c3dc8129182a07cc1fb8323183604b40958115006600c43d68e73074e30a46ed886d1b8630742e88be6874f00cc10f8e730f7204a460a81f30646306c095812d0f5a11c43e6879107ee045401885b110da307439983d91f461c1c0d483a70742185476b45b180c61a7439987070d5616c2739c21f0f7204a460a8083018207cc1918c1b00c600cc095812d0f5a1dc43f884710f220fdc08a8031185e39cc61485d321ce0f6460e886d0d3a39ee265842f0fdd39ce60a8ddb1c9317a42724ddb80c61a7435685b18b6230723d6c7ad185e144c3f7cf6b184d1eb67b58c271bb614346144471843e1ee40948c1503e60c8c60d8063010604b409580c1019211c42838505184e30a47b78ea088e300cc095812d043e1d540948c1503e6020c06083231836018c3dc80c900560094013850301ce1fbc61787ad07ee00c42388c270a1a30a46ed86531c9e3074356886c9bb71b6c687c6a9101b1ccc38347ef8a12144c61384719ede512c23847b9804a00ac01380e9069e039c28f8c2a843f04a460a81f307ee0c8c60d812b01820454012802b0062009c61987b901d20d3c0738c2b0a36147428c8c27185e30a432f85d3043e20343f78d0f1d1e318e34e886d1839087e1a78c2b0a3a30bc28c8c290ba61e440d281c3043e374460b47b99866318c0948c15010603040f983231836018c715876f1002376c61787b91c5f195c61847b98182343c34e87b89bb738ac0198f39184e3ec41918c1b0cbe04a460a8083018207cc6ed4e2b8a2a1444a294c63804e318c38d817c8f7304a460a81f307ee0c8c60d80630256030401887b898c7194c6198129182a07cc1fb83231836018c096812b018200c4383862d0f7321b460e824307b21ee416b869f185230dc62ac033004a00ac01385030a1614542708c2b184e2acc79347b98106030408a87b91ca21e443b481a90a2a14442e88c2716ce30a2436c3ef05e50c8e6318322875314546428bc9090e0ea4339c65518610c8e096812b00620a941918c27077b19ac3398706864704b40958031054a0fd4619865302523054060845b06461eac5e4886d077a07d461785230a3a30a46158475115d21b628a811500620d3c61585190a3a30a46178c31085e174c246846118aa1f7c60e878d0fd6439c334c4cb07aa4eda1dec3f50f562f2461985150ca6020c1de4323825a04ac01882a507ea30cc012802b004e039c1918bc9190a042c61543238056009401380e701d204b40958031054a0fd461985150ca604a460a808301820c8c1ded44d07510c8e0158025004e039c0fa81e9185e305c818904d115d030618c8323077a30cc01880c10cd21b3c152466f985640c40858c171792061c24680788cd30304a328c1f063e51d223acc27054a0a9c329930d18322f247398c3088c700cc7bf43bd877a03021e1c0250056042c768432381820c8c61983bd864251b20b9c3c302e50c8e0608319022a00c4191851f0a5214ac2928c2b184e30bc6148463054a0e7c64083bd1826164c2ca83c39b9a20921dec03101820c6423182a5025204b41e183bd18464f0443644638dae0c8e0608319004a00ac018802701ce0c8c1798c1d0db638bc9ef432380560c6401280c10066007498083230db60fd6334866e864700cc0158025003a4c041ea80c106320454018812d0ad204c460984e5182a30a419186530ce2309c1f7893b1f350c8e152841122060fd2060c0250056306c1958329063a30cc6118c1f1c3e30ac0609051182e1ce423140c198360cac6198525185214a4613842f0a5630bc0128e1f18560c8c60e831d183e0ca461180c301820c6408a80310da60bb4179830707aa0fa460c8c150476439c3c78743007e2f2430484749c3f0cac61980270a3e3aea708c1f903ea304c60a812919cb009c0bc47d18cae0cac14687b10fa233926d4c32b0b26197c8724d458a1614542888c2b184e30a40478e468813305c0f5839f01d2032c60f802700de061c0898c210766308c6a2841d08121f2c3a982a928cd230e0c381eb022a000c80f914d1cfd21b61928c1c90bf194c3388815184d119618e823b051a1ea43d085291b8a11bc6148c25085221b46184293866a39b20c9c0f3032601ca144c3272695031e04282f71c1d) (ReplayFast.packedGroup 6 0x30948848bc88cd308646098061018200cc33485030a4e148428d8529185e30a46158c3303f2021c1a787710ff61a542398479184a30c436e884a8d2b19a42938c2f0432304c28181f90a3630ac1a780c10a4230a404380610ede20042948c330ca630c436e86ca8cd300cc23786c91b961d5434a8bc90f62306c3548c1f0cd23092231c50b08c51aa601386a90662351423147b18d2a2f243648dcb0eaa1e1c70c8479018201743d88c1f017a1aa234ac805094a129c60b869518551ec623c80c10f6201d202ec05d0f63001414546c98432304c01980270ff2308c3f780c503d607c460b8c15100a04bc0988bc90d92306c23b87b11ede40c410fc21f18651ec63548c1f018200cc23b86531ede0a4461987b10dc2516a3f7c7f9184611e410c8c13018204540198025005605b43d684771792194c81981870946305c6108c25185630c48288041069e423c60f87ef0dc6306c44083b311351fe623c82191826030408a8033004a07dc0b684770ca61eb45e49033030e128c60b8c25185630c48478041069e1aa43f78c1f18361b8c440829f11351fbe4798e368f5b20142538ca5182d1aa610c8c1300c2030408a80330f5a0cd41988333065e30cc60d8c23183a07dc04286a90ed60d3c615846f094630c432b90691c3212943c38bc920663dea3d7c78520d11eb610c8c1301820454012802b004e039c72391c701d204346158bc9182e061c0f5816d1c6a372c0008755051e01ca364c219182600cc0fc81eb03e230bc60b8c151f3204bc3644791a8ca306a231c46318651b360868c17030e3882364c3bd08ed1aa672f8f1520d119a67c88c308a6b1e3c72f824307b70e941454219806614d461986a90fde086429a8c33067e306c19d8c1d048603041ed8f6705190f6e10c853518660cfc60d8063025230541a08c23067630741ec8243066a307c2fd83db01ca020c060811500661ea472f8e510f1a1dac16b81a90a1a1a7433446a9843214d4619833f18360cec60e8243066a307c2fd8341184603940948c15025a04ac06086531ede309c3d687af051914d610c8535183e0cbc1988c1d18361aa43d486c90ca6393a364c6a90f52086429a8c1f0662306c1978c1d0486229c10c80e5006611da354c129182a086429a8c1f0666308c1978c1d07b20cc460d824307b603940608115006639443c682d703521a7434f86698ba2139461445358cd2309c29a8c1b04320394019829d08ed19a629a8c1b0cd22f2402f8129182a086419e8c23066e30742fd83db01a2020c0608115004e14543b78e270f86070c354841d045a305a354c5fb28c230c2334c129182a086429a8c1b067a308c19b8c1d07b2308c4028c17083a17ec3da82ab183119862fd865f22524b3232dc849186116c603c847908dd14d606080270a6a142c28a85111c5630ac6138c290ca641e46128bc918623e443a78e291eb20a4229ac0630bf60f6c0948c15010603043b787c30a6a308c2d88bc9100a305c74486df186116c61ed8129182a020c060821901ca00cc01385b1184e197c7ac8e368b6311dc237865308f21d9a29ac5fb08e3246c61843db843203940688129182a0304012802b017203140fa81e903e630bc60b8c231e86201419e8c331792306c1918c27289a46ba191c027043f241461842198066009401580270646306c10c80e701d20f6c6198535185211c4613865b182e043c68d8c1f043e11bc23c87f91861087e0158025004e0864073865b182e40c41ed8c331a36307c370850b01d2087c6118323183604a460a80830b62244232dc53518520f6c61983230cb638ac9f58c548cb704a460a81e90b6214d461483db186600ac01280270432039c07483231836018c04180c1022a00cc01880c90ede1e444008c370d9a307434e8f4a8b6311c461385350b1b30a43298ea088e30f6c619802b004a009c10c80e701d2087c6118323183604a460a80c10cbe1454238453587b630cc0158025004e086407380e9043e308c1918c1b0252305406085110a6a309c32f84718b1a305c0f484708b1b03a44029031190246bc5e4453587b630cc288802b004a009c10c80e701d2087c61183231836018c0948c15025a04ac060803308ee11bc329871708f21c1c3168c31113a425436581e91016305c72f8d1b051a247c60f4471810638dc1cf8f1687b700ac01280270432039c074821f18460c8c60d806302523054041812d0256030408a803300621cd439c8707185e07d41ed8c290a1e174c064876f0ee21e4470c87f121ce0f5423882f31e523072238c69d0c5a39ea1edc6a91c9108661918c1b043211c460e82430a0604a460a808301820f6c61385270a5230bc61981f51c5e38521edc5b118560c8c60d821908e23074121850300c604a460a80830182045429a8c330a5614946178c2903ea3204064876b1c2a1e44726865b0cc2439c41283db0b1914d6121850302523054060801d21f2197c3d88c370fce07d429a8c2f085e148c61445b1843211c460e850301a6087c6118323183604a460a80c10056146c776851d184e30cc617865f03ea30da10cc323025204b4013834f0f7230ac28e85190bde08645e480f31caa305a10ccc15069e30ac28c8c290a3a30bc2e9851b186620140ee8679100a305c60d834f1856146c613865f13ca08644d34471843e308c2388c21076a)) (q (ReplayFast.packedGroup 6 0x38e40c38f1f0b630ae45e445358d5a4f22265c65f034511c62fd83c38432304c0fc8039184e164c0608f6703450ef629286ad05e606dc27241a39f5238ec233416582ca068a1d3c739184505961e18c3302ca306c10c8c1303e2020c01c8c2701820454012802b004e0cd43dc83a701ce471c08681111792305c61581870a0e203471a43a7878630cc10c8c1303e2020c01c8c2700c2030428185250a56147c3b88c29185e30ac3f3842f0b26320422f41a38432304c0b28c1b03460e9461183c328a9068e60f847102ca306c01c8c270432304c012802b004e068c61183a70a06141c41880e720622f2440b8c16874f307c0d18c230bf60f0c6198219182607c40418039184e030408a943f1cad068e23885fb078630cc0b28c1b0432304c0f880830072309c03080c10062009c29a87691cc20ef40d1878d0fd6164c60e83d5185e0e9c179869d0d5a30a42178f73099514d601c8c270432304c012802b004e140c28380e71856042c8188bc92292305a238c5fb078630cc0b28c1b0432304c0f88039184e030408a803301ca0d0419d8c23183a0e941ec8535077a06a428685d118521b5427243c382ca306c10c8c1303e200e461380c10cbe14542388661183e17ec2d883a50786308a330c47101ca00e461381651836086460981f1022a009c1978333183a308c12183d9074a36a47228c2f0f521e347b981a888e300e461381651836197c10c8c13022a0094015802708e21984074834f02de039c61583a50a3a14646118c2f18523c0449d46618072309c28a81651836197c10c8c1303e2020c03080c10ede1dc470c87e70b62199c60f866121f22f2400a800508ce05a471646678432304c0b28c1b184200e4613851503e2030404180610ede386432f82b321f630622d8c039184e145410c8c1303e2030404181651836197c71b44718072309c28a81651836197c10c8c1303e2020c060839f1c6e05be01c8c270432304c08a80250056009c074834f01ce30ac28e8519185e3e5461441658072309c10c8c13022a00940158031004e05940b780e9069e17ec6158c1f06623ad41498ecf054a14646198c2f073e30a461886551f2905be0b2816f0432304c0f880830072309c0608471186630841588c31179219543a244778a3a180a238c0830432304c0f880c100c2066c0b2816f0192372c01c8c27022a00c4013833f054a0e7c1bd8595026630bc2b48ab882df00e46138219182600940158031004e140c28a85130a0e30cc6178c2b067e4ed476782a501ce042c2048bc882cb066c10c803902ca11dc615819b02de0cf42388219182607c40418039184e018406080250056009c28f8c3101ce19bc3a788090a263e6a23bc19b02de0cf42388219182607c40418039184e03041d4945488e300e410c87b902c905be0b78c3083470864609808303e2045406080610ed21e347c681a31dbe305a1dec2191826020c0f88115018201843b4878d1e8e0f640e18f8d0462305a0b7c19b0072309c10c8c13004a00ac0138165067e1ee40b785030a0e039c61590310cde04440858c170e9e307c5e4877f1d96061c1cf8e9482df086401c819b02ca0cfc3dc86530432304c0f880830072309c0608c2105621d145e44165a7124b3c33a8701026500e610c8c1300c2030423b86530072059460d8671186630c40b78c15010607c41de876f1002519460f84638dbe1b2a1dec47702ca306c14e80250056009c074834f01ce146c615416f825e04c41de416582de2f2423b86530cd20e7c10c8c1300660e942318c23017207e40f88165185e30542939011183a393c714874f0b61118e019802b0432304c33483a51846030423b8653007205bc5e483c3073e009c2318c1f1c8e30ac1a78c37183a404460a80831c2a1d9c11d8479183230f4237446382de2f2401c84770ca6030401985fb08c614a4237847911e61d9a231c5fb007208646098669074a308c2388c3287870ccc19c8c1f183a17ec61b416f8cd2086460987ab08ca009c23b80390432304c4028c1703d605bc1e18c2b069e194c61082b9056e307c60c8c312252246c0418c33182a19b43338dee82df194c199829d0672307c60d8c1d0bf6516201cc16f179219a410c8c1308c600e43d5cc23074a11963d58c1a807305bc5e485030066009401580270072039c1a08c331b4e510a01cc07d021600e46158509185d118e0b78bc9100a305c23b86530432304c00e87ad03123c7c03f8c2d05720ac415b810b28e2307c60d8c1918561194619416f8a0619a41cf8219182600940158031004e05bc819818728e2305c619902918360e94611834120fa039a0b7c16f017a140c01985b082df19a410c8c1302de30ac2858c3308c6306c406c3a50ff31cbc611416f8066140c08a80c50432304c3a7877f02de11bc01384a3185a162461786031fee16742d389968fdf308c8118c1c8d53086460980250056009c3f7447780661aa423b47ef9e8a04446118eb5074a306a3d8c041069e216429f8c2909ce437a364c0c11b0a307404288808d5319a41cf82191826030408a80330062039428185270a42146c29482a5185e30a46158c33183607e4043834f0d5238e42398c1308f21eb432d8bc88d53146c615834f0432304c03085030a4e30bc0fc80c10a4230a404388090e9e19a401981690b1211cc61684a70d2b) (q (ReplayFast.packedGroup 6 0x2f460f8f910e9e38a40d18c230432305c9f28c1d1d7a0e7c1d28177182508662fd8007004e07b40bc88c08347009c618802300da02f460f85fb06824ed460b8f9b02df07bc82c416782ca30a40368c1b1c3e2f246128c310046128c23c851b0a5a009c288816701ce391c07490310586196c60b81ed03d607a46118c131cd630520b3cc311836195c288842d1792010401380d1120a308c0b38c1d065e307c2fd8f910cb61d3c0fb8e2918260a441cf88ac82cf009c1218e4f0d3e1ea47148e510fd61d3c16b8e9700ee0f541ec85d12066070460a416580da306c70f8bc9184a01042518c3108f2001c01381651866195c0b3816f183e0cbc60e8e4f1c521d3c03b8179206505be6188c1b0cae2f241a285fb1f221b7c15f874f0eae095c71487c31c9e0c0c1a84167984a0104618802308f2146c036802701ce391c55980e9183e4a0403a869d0e9e201c48e4165886601b46188023184a2f2401380bd183e3e443a78e2902ce2acc94086ad02c9059e5e48c31184a009c011806d017a307c7c8874f1c520cec0b2cc1d1c9e194c7b54131873e05fa05ec111052500e660b8bc9030e00e43fc80bd018a01ac060c67d183500e64a1802700720cd47674039982e2f2460f80390a06009c07380c118361ce42048bc90072061c74a8c30818345243fc4039867e0d0460d91491845001e0198039184e059460a812f0262001c28185150a2614346198c2f1852178c68784e4800f001c60d816f185e00e4613802701820d3c2fd81a31856307c07286a9066a0cbc3018c33183a197c834913302cd030601c8c270432304c0038c1b02de30bc0b28c15004a00ac06081eb03ee305c61188050e722f2461983a71f2e30ac6018c1f21d641321d3c0d101ca36e40d891c08183001c60d83a7073e0ea46118039184e3d9c0038c1b02ca30540608c37202230721d3c039184e001c1d38c1a875300e461382191826001c60d83a5074f0e9c1d48c33077a3d9c06080071c6e306a1d4c007183600e461380c10cbe38dc01c8c27000e306c32f86bb02de30bc0b28c15006602140438909183a30a429185e309ca1abc91b43a7800e306c0b78c2f02ca305401c8c27006603941d38085010e3074614833b0bc6139461986af0cbe48dc48443a7800e306c10c8c1300c203043b58e5f074e30cc19d8ebd18390e9e01c8c270182197c148400782de30bc0038337183a0cfc619808501820cc460f85fb0432304c030833d184607dc3b887f102ce0394013860282cf059460a8039184e17442f18e8f1851001e0b78c2f02ca3054098812f0432304c06081150062068c003816718660fd41de82a5073e395c0fb83a682cf0efc2388bc90072309ca3288ae800f0efc0b78c2f0346059460a8039184e086460980c1000e059c23a8c3308e22f240c38c170b2a30a404383a888eb0864609800702ce0efc296816f185e068c0b28c15026204bc01c8c2700c20304012802b0062009c1fa83bd0a560a9440480e70e9e1ce438c938b0792306415682b11d66044a003c3bf02de30bc0d18165182a04c409782191826030408a8031000e2f244028c1703d611c461983f5077a0a941cf8e3488e300e46428c26800f00e4613821918260efc0b78c2f0346059460a80c1022a00c4238800703d607dc60b8c230b2a30a439c8c330072309c1df816f185e068c0188c31189622d423a8c1e8b2b148ca11447182de30bc0b28c15004e021c61483c38a46178c301400780c238d43b88e8d073e1f9c00382a50ca620521dfc16f185e068c0b28c150072309c10c8c1300c20304012802b004e30ac7cb851d182e039c0f586030bc630a404388090e9e19bc61841a3804a00ac01380e9069e039c28e8c2a82df068c60d816f0bf651b20b7c165182a11c40b7839f0062068c60d833d054a04c409783f5202230740428c330ca6086460981f90072309c2c98061018204540128e390ee20ea43f38c2b1e6e35fc1e18c291e3e22e460b416f8346306c238833d0432304c0fc8039184e164c0b28c15026204bc0608115006216543c487e702de395c0428087001e3074614846707d2194c8ec82a50d5e0efc383416f8072309c3dc816e88e3068c60d8039184e0094015802708e216c4074834f0bf630ac60f8293066205be619867302dd16c661185b10072309c08a8219182611c42ca87890fce1e0c0d18c1b03f2164c0b28c15025e018406080311cae43dc0078c1d08ce0cdc32982a50e320f222d8c4710072309c08a8219182616543c487e70346306c0fc859301820ab41e18c1f08be17ec0078e5688e3068c60d8219182607e401c8c270b2603041cf9465183e30842fd82b105520f0c5e48c19007e01d43ac86c911021f9c329913087870ac4618848d1791068e1e18c1708e2307c01c8c270cc230cc32f82191826030461081a301e616c20d1c1f90b26068a1e1c471183e00e461386611866197c33482191826009c33383c302de0e7c1d2841b184519a601c8c270432304c08a832f0666307461183a50f5e1652333c165182a06bc2388c1f021a009c116466188e2307c10c8c1303f200e4613859302ca30540608115004e0cd43dc83bd1cae19841cf83a5182e308c086841b035e08b21dec165182a00cc0188085010e30741de8c288cc311c460f83350f72086460981f90072309c2c980c1022a) (ReplayFast.packedGroup 6 0xd0461181f3119a305202ec05d018e309c19b8291185230cc0638c270a36009c036805d06460c0c8118c1d0d3e000c60d824302e604c418e80071c9e1ea472887eb05ae0f542a484e7099217440cf816686470a446148087018e309c28d817300da04c40018c1b063a17ec013833f186e0c8c3f7433f818e309c02e83378ca64f0a191c1730262000c60d831d0bf6001c01383c31c6d0c0e61181fb03da30bc7778c1680bb30cc0638c2702e604c40018c1b063a0a1c5e4847909460174618880b0dbe195c3654291818e309c7508003004e031c613806d1c7a04c41a28c3305220d0c611817318360c741438bc90bf6001c191847923aa0c0c0bf865b0e3623e440c8b668647031c6244291818e309c28d8173050e0c8c5e44173818e309c03681310006306c18e8287179217ec0138503043205cc18190331846408c60e82911866309402080710e9e30c471486571c9d0a461488c2f0262000c60d831d0bf60a1c5e4821902e60c0c61180c7184e01b44bb42918262000c60d831d0bf60a1c5e4821902e60c0c61180c7184e01b401385090a2e143c6158c3318520d0471e41738a06031c6138173185e14247208c2a82e751c46198219182603140638c27026217ec1438c2502e630ac251803911a241220b9c287179203140638c270262000c60d8505092630a41d38ea0818f001c0138173018a05e40634173850e2f2409885fb0006306c18e8f6708e230c2063c0c7185604c40018c1b063a0a1c5e485fb182605cc3298291186630c42388e9f0a2630a461780390b2a078c6d54291850e2f2409880031836304c0638c2b063a17ec8d78515099611e42c98db5185d05ce60981310006306c18e8287179217ec02f81731866197c28a84cb1212385471b8809000a05a489f41738262000c60d831d050e2f2461886591d3e30a47ce8c1d1c9e38a43a79476818f04c40018c1b063a0a1c5e485fb090e141c7b3873e8007000c19b8c1d067e30cc09885fb050e2f2461886df116230646e08464800701ac0138003185638f46148173018e309a0b9c003185601ac013851b02e5031e0018c2b00d6009c0638c2f0a3a05ce4a180e6818f000c615806b186204c41438bc9004e008c073851f186619541908e111d3d000e0358131068a0a1c5e480271862008c24f80e7074a102461388b51866031c2958525054a30bc614839f080a403c2c98173104a000c3f3875905210e961438bc9186204c4003802708ea309c33885270a4230cc6178c29053e05fc1d283f488eb04c401388b5186614ac6178609046a305a232c31b18fd0e960fc8c12869f01042498858826304c460f4291890e337a098c1311861068ea288c1682631e440988023004e195c32c8c33184e0cd45504131850e2f24148806900d601b460981a31836309c246834f08ca22641d28c2318420acc60c803f00ea1d3c098945488cb0a441438bc900da309c246806b1836068c1cf846518320acc6104465a84200fc70e434f98420a44036806b232e0acc1cd801885231e441a78c33050e009c2328eb9183a0a447278e290e9e0a1c5e4945d050e2f2480a807488cb0cac01182871792009c072850308ca11c46138e470a4e14846158c2f18521b7424f88d50fa207d40fd8243182a308c60e83e9208e08ec60c4471891a1cfa232c28705210d3e01182871792009c05e83351856039c1a785030a5214942958c27185230bc75380870fca393470c8ce3007e30641538c1b20ae393c6118c1d0da6411c1f483e523190a4e190876a850f32c447a8c3108e230cc0118067050e30ac08580270526146c0738c1908ca30c436f83190bf6201460b865704760a346ec8e5f05ee1f0460e8e890672308a238cc310046019c1438c2b0216009c149851b01ce17ec1a28805182e001c19f833b0682306c60e8c23083a23d460c87b30f6a375c1e1c39f074a39621dbc3b703710a4e1438c2b021630c40118805182e019c0138c2705260f0c619851f01ce0cfc19d8341183630746118e4f1cbe1f0486e92cc8787309c61886df11ea3162149c10b1862008c03380270cb2195460d8c33067e39b2143c465000e009c1498805182e009c3048c2f050e021c0418c2907863052143c805182e07ac47a8805182e182c6168609185e17ec6188c1904760a1c6138527094e11bc2e38435886a160a143c5070cb2441a123c50708f63c32063cc330a4a30a42958c2f190210bc0438065069e140c1438247049e306460e831b08e2031c3b7876b0dc61eec726901908be118435085910cc911c620288a88813307c37185fb0a5214846198c290812091c1278c191ca63072204c5211852149c617852918660a94202946b07eb127c1fa440583f207ec7c143f580be021c1908503206e484a1dfc6e318610ef61478c251d4201046148c3128ca307c3718858876f0f5420243a98752515c1cf8c1f0bf6009c6258c23083a0ef461083b7182641d44619064877b0ea41cf85fb07aa10143e5875320e90ea60c3900e826338a43ee90f9002a405a02ec31d0bf6001c01387531cbe01e402e813120650e9e296831d0bf6194c46a8c29119230c2181cc1303ee2302149c17918250a460d18bc88433001c67241a381e6305c1a78c2b004e39520b3ce07182905966188023184a128c5e4805f00da001c0138c1b1c3e059461481671866)))) (q (q (ReplayFast.packedGroup 6 0x19da337d24b165a111c5ad466982a64d72333c18703122f2a332c18f1e3519860c688728cbf0d4431b8deb003e056232dc5a5146117ee2b084d522fe160a060c62702623ef4864824900ae0c2c06045b1812221c465782fd197516467b4846e8b1b007c018815a8a9303446d9451782a2052c50744cb8c7e01dc8908456899304643ba449f8a1e40ba246c1e100aa077a243c05900ae078a23ac123037511c602a929488cb048c0fe81ba88c70404204c0550161101e09d8194880b4b0c3834007800e464420286910d162ee2202d191178218e48c88dec87eb00d417582f1067645d21e1c04701da071c81381a4877f0b8418a43bd8a6e1b9213ec15104f90ee60a8800a876f158c9c343b38c924e8449b43b1a5860e6a1d4c21b08450e9e1ac82be874b09c47ae427d84fa002a1a8c0330042056219fca270a6e2832149c5bf05250cde28c84f709c50cae2d992e68647023c291904a860727cc09d8a74852716a42da8b7a852307f4734428d851a265c2ce89a2851f082457e428d8b66473a145c87d09263022143c6810dc9087e5f88878843300a40dcc35f25223ef20d1c5a1250905ce17086b682cb055c976800a8263135435b40c784fa055c1cd40c1815e0344082854f05d902fe27c84ff00eb0414057405d8e061bec1e340398682413a013c0f90525003e0288f5a801b0cd41ad4007a30e41048c48b54800b02240548d3e8007133c7c740018002000c60d800518460c7ca3640058006003460d400380020ca4611832b28a9000600180cd000200148479030800b000414380390006044c0028c29182e003c613800702ca3712002c21918260a1c288850f0009001e9ef821918260a1c5e481870072307c02e800301d203440138e910e9e1d5c73187c300ea307486e8007184501d63ab87c30e9e201c01c8c1f00ba00040078c27000603a46c28d990ca630cc61886df06a20bd46f1869d0d8d00e600080c50432304c00180e901a20a1c5e48027022204346a28c2b182e30cc01c818718361cbc33e8c2280bb000406282191826000c074828717920e7c02e8c1b0d9a00041cf805d183601d42968003019a0a1c847811280eb08646098003050e2f2461590310222305c40b8c1e80bb000c1438bc9007230ac81881110752305a01cc00f184e0a1c5e4850b186619c41de400f8432304c00182870a0e14542898c2b206200166198039185d00060028c1b0002003600180d1004e30841d982a908360f4c005c3710735001e11e944e800b08646098003050e2f240028187182e40c4003874f0261001e000828717920864609800301d2017c7148007101207e43988c2e800f0214041800d183a30548b1828a800b001c60f80010432304c00182871792002c00281eb182e40c400787590ff601746138c0328a901760018219182607ac60b903103f230bc0f88c15050e2f2402e8c25077e1ec202ec0030432304c0f58c1720620a1c1478bc8801f000c10c8c1303d6305c81880e9050e1a52002c007183e0864609800301d2034c1438bc900be20243b58e2d1aca1d3c72f800500f20a3423c845d0ca61ef2005c2191826000c07482871792021404180bf183a30548b18e20800f000410c8c13000603a41438bc9021a305c0f58e21073e001c04280831819001e10c8c130006043460b81eb01d20a1c7848bc880030864609800301d20a1c5e48c2303ee000460f810d182e061c060946d0003000c07482871792017c10c8c13184607dc00088090e9e002c61282871792010400340018016308c10c8c13000200340078c19184a001c3a78e2907b622c460d4007800603a41438bc9000e009c0b380712062068a007c345050e095c15f80031846002c02e8c1720620a1c5e48085183a000410c8c1301d23614329800f031630c4371849f00ea1d5c3fe86991b22226a007c653050e2f24007800301d23a443a787dd100e217c6198463186101761438bc9010630540008219182607dc00180e9000e009c0c3841d1efa3a440e1874f03721f1c1ea84068017308c02e8c1b184a031c0058001073e086460981f7000603a41438bc902e6307c088810d1856305c249818720ca01ca0b9c0c7010630540438c29010a3074005839f0432304c0fb8003050e2f24003802702e640c460b8187083a05b473a878703861f3c1db4173868a000c07480d3050e2f242968493022630841d883b902e61d5c3ac87c30ff630c4371853f06a2139c17a8231234a367449186af26921c1a0b9c28702ce2f22063c39f0432304c0fb800301d20a1c5e4805f10121dac3a787970f06031c098c1671849031e10c8c1303ee000c07482871792017c0038027185640c40888c17183e3b2c20e8f8d182a462c43a405d8432304c61181f7000603a41438bc90cfa0e7c10c8c13184607dc00180e9050e2f240c38c17206230940208167092622043a7800d1c520a2a001c0c7184e000c02e85271c2230ba02ec0c7184e0a1c5e480030432304c0fb8c2302e6009c0f88c15011601b40fc8c2f1e86087a001c05d185605cc0638c270262000c60d831d050e2f242fd8c250082124c44088f3010e16320b3c0410926337a02ec173018e309c03681310006306c18e8287179217ec02f80270a360174618802301ce0cec60e808502ce31443b5416780ba031c613806d0a36009c618802301ce) (q (ReplayFast.packedGroup 6 0x2dac3e58b21163e2c5458d868d22f61c2c3878b1d14fe18b4367829f246d1f2e41c8b6b27ce001c6108c1f16aa2d2433787cb166d307e0038c1f089a151429b8d6a983b001c5a5916f168920e63ba8007107230665908b15183a2c7241cc77518322cec5928b41167a20e490b4c198eea001c60f877518323086597916f165130662268c190e5a1ac430a90a6983f001c5938b4b168a3076385917a9837113490b4c199ade359c2e98cec982f43642c14c1589aa1ce435a4a11965e28445a54c13981a1c1a607c37f06e20562606c0191dc9302e3678caa97bb09f44834b9d8032369249ac01904d609743198a60922b1b3c9f38dc51f1d23ce48288f2921b2b2c2d08ac888730b74056890d087213fa486c0191a7e00dc1f49364920f00648d48fdf05ba15a2474d36303c923160ed889f82b20574093857c85a7011417d823d012a39c416948418032054496b482d8542379a39bd2e902f1122630f8b9c81b710ac22940cd8aa615d2036c55b200901ae1cb87050afd01a60aa858280cf174426f401980d2006403384890b3620b2034c4891f9200660338737118a036c066806d00d601a449a8841003208d448a83d1044e445c44f486181660772033c01900d623a446280671082089c2138345057e09c4430490384e23f1a474cfd309121c5c88789030b36466448648e182d232a246bc2791f7920b67e5890689131224033806d09611226474806d00ce12c4244882d1b2e238244ac6bd0f6120d630b916c8c7718ec2b947378e6e21047e988348e6f006406d80cd046a2314035806900ce33141138ca3112a24540b48593113e2f741e28737222122560348067043e166c44a8fb52221225644a872291a705542c18705072d233e2cd8d90918b231446948cb8d7a1b92462c8d7260a233c38b88cb262a2312465c06d00d61a3488688ca98131c142b48c0585d20fca601c2e11fce0fc43818c018e5e3efa5f8c70707d644da44ac70d0e1e2252242c485181e31d46b94be78d621adc19d9136979712dc21e4bc9896e360a242d157090a302a4a6c6bd129a1b92012c033004a20ac78e8f5c977b2bac3478ad296b72ef45df925d178d2bf604591f49543177c29193488d97142c19086e10d950a36149828c953311ac96747c983e63e8c1ec87c90f1a069a539c5710096115a530c7070ad315a42b3803693fb2b0458983f915d527960b985251f7d27366c991b2939718d416f86b293870b8418949a79b3a384c1e3497b8a4a4f324bbc1b7026715a409947bf81fa12443df4965811a468a4aec0831df5253627486a2911b153c4468fe080c701840318cb89287019c02893ee9277356c4fe8d36923f247c49d896f0b42259a49dc5a30b722ac248fc965153216bc552491d8b1634b248dca23144e1a045104071807a03cc0c68070922304442a64905a6e616a44c348f985c2085247ac7050ac6159412e8fc691e74dcc4d185bd1671235637f87030ced23460569266919b41ec89a48c985be18d49b648c385be0952460c56502b122e62be87010c9d22d635d912c8b6b16d49d248b1841206f2457c09128891e7e25b877484cb1cf43cf8264915b49d418848a98a4a137a453cf8706210a061408648914b06743a54281926e0a04328489d800e356244dc26904e600da44cc899281a04f409d8a589133265c4a7814112c1220618189b690fb333c659863f198521e61fc8f2090eb49ac75743db99264f1c656432986520c9469142638476098c1ed4873a3a627ca438c945044e270a436c19b1fc921a693489ea8f0b3c841ee87ef0f0a393a40fc12b1d61106e20d873a8cc307a433043db86520f6a242c485103d219e268943680f303d403c485f840608d242cc50b1149201601888048f2707cc3c948578a1a449a424c4e91931186e088861a8d2f141c34b400d82220032418c1ff1ca920a607590fc904300ec9e84817830a21a240ac58710cd20460e28820901b01ac414446383b6118a405c4a9104d11960ea8464838308140e04805803a4d12400c01d1e09027e04f92028ffb04048b5428f8bc60a3a3fcc0591bf11fbe0f892d88fcb01840fb876e893b178c6e1448b86761ab47db448388fe215a145c28b10fa122c241847d18010a2e145849d092e123c603449d9ac212745ff428b8516358a3e8c153029a283a3e5c5a11bc11f1e3e3821d044e27323e3c94d12f51ec63d88a728f83183454a85d68f6b0fe43da462ba2e61924380862b0b063f5493747bd827a323a3dcc2a104a91ed61b38df08f671c649988377082248c22ecc19d0bb11ec6530870d0e4616bc4ae46858d0a185c88e47af87f240d49e288111b0d1eb609e90d685170a2c6b8433d867a36141f6474b8282073230dc51f0a99098e11d806305fa011404087a90c361d743a587411dba04dc13147ab89aa1adc35a87010e5a179a3c8c6010bd6179c10386fd0e751ae62f585e71ef21bf4380923b0e76404435c478781260c123bac6cf1f1d1dc638c8f748ecf0084793474589aa45fc2b4815b00aa43222d8c5b110e230ea203c169080d1cfe6798cb7030e2fba366cd2307b234a219ec33d0549090e1218d088d93086c6ff46c78c2e429a354c1c50c1d1a8629b86ea8d330fdc39d46958d761b84859873a8cfb141c29f4673808e114c4e580968ce3507c321413182621c04653405d80ba) (ReplayFast.packedGroup 6 0x2d166c88b38967f1c5c47985cd11392cf6989802e96771b6c39d4b33805e055447a925e965b404c7664b2982aa20aa1dbc701076d081e103937a93ab275c8cc89d4964f040c05a4b258126316a00cc0191811130600c84c092cb00644b24afd80322bf2530c01914c115a600c85688ff300643fc48f5803223d244dc01911350a0600c82808fa300643e8462b803218aa334c0190cd10ec600c83b0864700641914a0f8032283a28bc0190a2d101600c8404800b00640024b23803238f205ec019017900e600c803896370064a194b1780324c2a58ac01926f124de00c893695df006464f4ad180324e52567c01927692b3600c9390876700641d94ac9803234fa563c01925c12ace00c92789513006495d4a8780324b0a542c0192581130e00c84c295070064559425d80320972540c019260129fe00c90ca94a7006475c4a4580324132486c0192045237e00c903891ab0064828486980323e923c2c0191f2d1c7600c8f1c8cdf00647a1463b80323d12073c01901cd00de00c8036859f00646c7402f805e0b3a2edcc8704ae16ea29dc21b084d114687f83c887bb08841b8915b14164a5c17082c7171e2d4a1ebcef521360b4612b813504fb3ff49729008826330347df402fa3a21144098802f23a2154c902871c83470f745a5419f85c21eaa017d1d10bb600bc098c131167100be2a9853b005e41dc2ed91d1240a2d5457b81a3149a067c0148575026a3f420d1c575026a3f44505825f06964ab417f932f151d067e1b8819f14160d2c2ba813522b60e6c109825714a5067e056827d05c231948db8c0d180104c68cc8b36805f0b440cf8451034619bc5aa8b2f15ee04c42f891d11672183c3069215200e084c29689d7026a07942a7900901222d4c0178a0a82632cbc0988a8f23a21c643c28a0b167237841eb8711169e18ec78c873a8c770d2c35d86cf14522d4c31f8c7687af1c6481a8de10aa60fdc39d86bb145218ec31f83d71af51e1659c8b2f0aa6401c09a8fd10e3b275c9cf898682630d9c43c8d8703360b1c2f481311672154466c8b528cdf19bc38e870d166d1c763378fed165919be8e8866e8d331aec34c466fa33211420d1c4510a76068c596453b88a214ec5aa866f274d14ee38e8b2123622ce2278cb4b1fa62cca228c5db164d0f8612f8670875b4f2c59c419f833e0b3e5968b2703472cbc34687210e1a2c8a0cfc2cf033e2cec5a08b43167e1a3484f8a850f0a321c522825706de38220cfc2d1059e067c2aa85db08a22d6c00383df0c32068c5aa83ad151e0a7c1f08a0b06960b2c63b86a504ae18fc12f86bb0aee293446a813507a20e621f0c555074a21d4733863f275e15da1d6c36707f2237c831825714163bd41388a4c8347006400387170ca61864011868d075a2a3414f8b7710ea0dbc1e883a5078e28241fb82cb07c21a940ce86bb034621a2228c19f059e0b442ed924d16a6321c12b8af711be2a3c86984f108a2293429d8571070d14ee12b8451149a155483f898688a3114429d48df86ce0fe46c3887920c60b1c0ce8a0b13ae20e605683148f5f4fcc37347858f0a3f5c3904785a44215c48cc45db969647941eecfcb16650eb61b383f90e1e4f146c89205075a16e43c242d185a22b32167c19f059e0f745a0922316850f760cf82cf05a20f7400393e727d618b43ba86cf20420a7c16383df1b0e2a343468a8e87bf2bd43468af687bb15540cf82cf05a20f7c38c85db249a2d3c31687750d9e1acc25b82c70bae17c439d83f707ba1bd485d84f08e3b47448cc45db85a215548018257231e13c48028711167116ee89593bf1ffa0444938453b86de0e6a278c35d06c229341cd8451826a42344c343df8aaa0f7c22884f115ee1c3c830871e89e3361c163909f28022d3a228ca89151e1c5c31687750d9e1acc25b82c70bae17c439d85bb07ee1c7c37883dc87bf155430b83df06ce3baa1efca8f0e161c7c2d08a8285a32b44569890d23310b3e59d8acd059e2a1c1688b4523ca00643ba84cf096e1b3c31686b30e32155459e85d70aea066c0ce85f1026a274c39d84192046481c0ef42d1969640fc38591e50e3d0b3e5a591e51b21068e41585170ced068635d8e16833f067c5908b1f162a2c6c346917b0e1a2c5a0cfc1a309e22c9456488df16562cb446e8b27165e12fc38e8b290e2e2bbc34684bf19c23eb470b844308a20b4416786bb0d7e14ec0cf8d9b0bb61bdc2f8869907bd067e0cf81a11c4914ee29d834d0dd51c768618b2c89e3068c3d7883909e22d045a88b550c3212fc2aa844d0ae6434c6cd8fad0e3a3a62278c1a30f5e20e422684f11686338459f44f183461ebc41c844d14fe2d6c25f84f11c2d29fe22690d3169a2d4a278c6dd09e120e65a38b4b16922cec25f85551b36066c0ce89d30b6641b48508fb3026a084c04881dc8f5f2b3c5668ad115a61a3442d41a38d3a20e432987cb158e068c5908b1f15da1ebc53f41a3958e20e43e586530d3a068c5968b2f15de2a043d7c70f0f5d2b1e56481a3158d1f2e367862d0e2e0a7c33f8b6b0d61068e3e58839183230745a181a3166130760cd8b3c9833066c59d8b3d8d9e18b49e78faa9073001c60c80071842001c60e883916792d3686690a6967b113488f8b4c9073113490b8b3d169e155441c8572963b4f9c5b587749073168459a47cb9072))) (q (ReplayFast.packedGroup 6 0x15c02c81e493eb36343d887230dda1c343528a3b059627d2524c0e10e6d1a2e345868714911a2e525868b14dd2d160118651168a15f2485c90b0e4528fe8a78651029a28fa5a2c5630aca2cca5a0c13509812cce97c827b006d2cc606880e50a9528fe8b980230c921c0437d8a3e963f24dc3244ad78b4e2b5a4a5c22112952c167f4857c9603431c0a14a5f96ea297c2ab899c95eb46042918af095e7197c8be4af18ac245fa1dac3b507952b7676484b485470b3c38341758e360f1c1e482a302ea390a565c5610e0d2a460ce8d9a94d70b3c58b440f882e039a206c40d081e039a1dac36f076a05e4090839693d7055c4f547d18e021f442bf4a5d8146039a228c37708a20fba51fc7f90b05286696285a12839256e1bb895a8b23146c2c84a0988da039a4f0c20f01cd07ee09e90d0837f048c0df414382861a0c34681fb1fa62e8a487c52b066a039a0fdc14303f6243c34689a1043a0a7c485871b160a5124531836f07a23c0c1e3490f82861a3448749458e0a3f5454241fb828607ec34689e1121f242c7e541fb82861a3448581fb1f962c120fdc94502861a3448581fb12bd242e2df85a7134107ee0a1868d1412089c7e5890f12164b543078613084e108c0fd8509239128267e989a093d7053c01b49d5853e1c6c1b789d187a20f1c4e883ca80bb1c6c02e49d1841605e40908dfa80bb0ccc19a805c854310448a041b185424cea099c1b10265251638d836f004600941e8829f1ee9050e0a1894487bb1b6436b80e68287050c1ee86870d26008c4158f5d026a1c740aa89d117062e6c34390871355274612c802e87bb27440a1834907ba275452e49df829a13024eac9d51fa6266c11390a116be109c1a2834b1ffa28624eac2571fa6399c56e43dd82861a1c4ea8411266245041ee49d582860ddc3498023053e00bc9f68a91265a4cc452b82590052231c0d7889b01ce0e9e03e83a692b70fbc87f940487bb2eac0cd8e791735050e0a189eb12b60f745dc870b1b4626b24c1d2b507dd0f761ee8a6b07a228221eec3dd1359239e38c841111ce1eca0a1c14313bd25e65078a608287256c343814307a228244c1414392f23f4c0a14979947e0f744bc414382862752504cdc904ee0e941bb80230e360a7c1e58801173a283c7b4933a92b7277c4c2894512b60f4438d829f06de0f1c1fb8df313a33f4c580495b93a23f4c5048a3f12b616fc4ea4a9188da1b5c9214a8d8aa647fa4efcfd313bd28261b09097133527467e98adc930b251434389839fa62e6a4a2cfd3173d23d6091815a91d7134c05f487189ba1ac206bc0d711e91f3e05681e08bb31b4487485211f1d094612882f089e348bc1e74407a1fe464a1efc4bf0ab606742ee43dd827616fc89d41a3843a16a4203402f87be00bc27881a30bb20f745aa89850b7e1f3a1eec02f034623ac27885d911e60f722ecc8eb0462479c43889451a2900be01783de875b0b3c2bf402f834613c401785d915a62d544eb929d13060d2c50583a5149a0d841c381351fee0eb45a145d9941213c40d1802f13a22d1c34691990e421bbc384870d15964a741108df31ffe0fdc59886950bb2181437249d19fa62742504c1a311d72d245a5926111d525164eb85bf128923ae4e989d51411239e49a919a8f9f2d546f9872328921c941fb870f1496001c5488a8c87bb0f548cc88eb11ce261c10d91c31c0a37cc11184270a621b840fd831f07ba1dbc52687cf213a102a527c717141e1c1a4eac22123861b8c21344f18b36293c01781a30b3613c44ea8af116aa2ce411090a10c1e470c94e8b210be217cc370834506961b8c5a18a0b0ac23f845f18b5295e313c498b868d168d293e5798af523322bda4c1caf713ae260c6f94a4786ae0d640734a098e4a2d2a4c1cad315ee0fe454749758e2e1b3c39d48e991d225d427584e918d125d66a384ef18d523a66368d5309da3522472c31b1a45238e47481e290eb17cc30843b78be642a20d1c02f076e068c5a48b55130a28242df92d51b22292c5948a8c8347068c1efcaf315ee25d41ef91be83470edc47981a32332261c57d8a0a8bb717342c2452f82aa4d521dbc3b715ee25d46cb8af0876f0bd41db85db16922d544c285bf044e14bc2738d91151a1044998932d2282066c16382e116822d448d68b8f084e108c309860f0a1e0cb43e2452f91c6239458f84270846184c307831f0a7214bc0fd8e0e8bb70edc4c18875265a0b1c1708a4711e646644c38b53171e089c90e85da948f23cc523487590ea260c52788f323320f5c5474a4f91e6260c523d1991689260e5a5898324c6089c39284270dc6184a4abd0ff25ed21d61db802f148e293c526895710ea46fa523c02f148e293e1b88902913b2f5c68043b7a6de0edc527889d16652d1e7e98b36913b23cc1ef85f1113a1a344c2822716b12cce5798983044e2d2c9318b58948713543ba489d9486261a1dbc89d005e293c00383b72625293e4798b330b9a00bc52781350e4a2b4c6ea8a4c949f3fdc3928af71672261c5278b42968b2bdc5aa898711e22c8259fc29922092cf66cf8e130e752276599802f07a62cfc59e87010e0a15842b2856311e617340bd8ccb113a2d140a982cf05324cfa5a2c8f30b9a22743298d57167e325c08b8b470d9e4cf455e8d4d1aaa3e542c98b44968f1cec9a882070799) (q (ReplayFast.packedGroup 6 0x2e4a62ac10f09692186162886105812c6658c8b9095173144545903b17852ffe35b8bff0d612da6222844b16d13146223844b16b9308e8448c23119d312e4f18169137d26b634089b691e708844be46918d2223ca349cac102d22ea2348c6930d2226b2624c9d915aa2d8c3648af8985b0dc454383f518592006400817a984700cc6114c4781c2033c1ad4c43a026388c1f74c3d990e46e45e14c3b936a26a44b989af131a42044aa4c37a5be15d22f7c5ff0bdd30ce4d18997135e46c44c64c3189ba2bc23d6ca270f5a26da617c60f20062e942f98bb0985b1c0c6158a8697972f2c70b4c2389ba433a3d6cb7117261eb44f94a5d8656308a255c9a3019a265a234ca8309563a842348a5d09f530ae26986b69853076c27f4c1f983e2dba613d1b9135d30962268b9298472ec46418b8c8b6b27cc5c98bb70b6a26da610cb93250a2f0260fcb911786306c5df4c1d9d4213642a584aa983327cc5d48aeb27962eda604c51f20b5301e5d48d83176d16ae64d85ab18210f6e1ed818d18f5199e621866718b52fce9e38bde8b6305a42d848f3936e1a3c4d74659943e280c50e93cb137116f647993730b79062e699818b196d12065f984808caf301c32b86591aa1301e69686551a71300626c80e68a6714f45b885331725101e725840697ff0cec1754bf78d661ad40478c0c8bdf135c2f74be3806600840ad47ff9e820e722abc135071e155a250cec306e22982237c3070ffd0a2e237828a876b0dbc38d83b4890b1284242449b893645122dec5bd0b4a268a5eec169156d2f5e5bd8169154912062408d4a970727745c189969773268c10e89e297470b2c50a4b9f821e152a11bc395072e016411b4b7782d22dda5cec257237112065fb84811a992e6e22591f90c812e0e29e926496ef334466486e1197d2dd68a8938f1a7a499c02b84c104de02bc069810509ca13e25afc37710ce2a12197cffd10720cbca2f4b5b836610ea5accff907352d461a2927c90db485443691dc969f156c9644b4b87e620dc23a4b1b8be61f0253dca7b24412c566e491b704ae263a57ac257026a454256bc153029a24da568c37115a21cc44a949f5a17227d2430c33105490a0e1418ac681af05f48098ee3019e07fc430406981ae01a24a4c9490442478202ec33100b9241e855890695a342ac5ee482d8c6220b2556c3331b612aa6087885e900b00cc402481f8776207a334c57b0cd1047e08f8cf48997017c80e403f807e132a2ccc7150b3113260c884c8953f4dd458a432b86564f82549d38f0c5528ce9ba8b1a93ff4dd456844898e2212224edcee31659272641c9083277d25264e48227129116ce2d989da8b432b5c2d085b912e1275621e86fd0cf5274613890b520020dcc4b48f4112d702ac179c31705e60c524b4c8391ffa0bce1ab82f2923f1c141c7858282c32bc427080e302c22bd214ec29d06ae0af2151c71705450d261a483a50b7d0d268518348921701ec2e0c0a900b50a8e50782a28b57060c66d45a7826609721a4c71706920dbc2d34349869200bc22b872508ae16ac2e0909f12cd233e4f5825d07390d264ea8348912f1c6c2d3470f8b9235621a4c3490e1d1d9e20a87238826237a387c4570e1e247c392470f88ae427a1a4c3490b7e3b0c12c83d11bf63d740a7825c8b7f115c39287210e1a1c3c2df89668693115c1a487248db3115c392434993aa0d222d3c29f13a10d261a483730c6209ac14c82550db20bba1a4c59b08ae1c8c7ff83490e421c3438788970b4e2a4c4ff908115591c8e2be8585271e158c4f54687853225a22d7c46b232d155e953870688af242c34388cf0286115c2d78723153e28cc2ab896a8b5f36b42d7445792161a1c0a184570ece1c8e86385ae88af115c2d7c14312161a344678aa90e1a16bc39148cf8e1e1c8c48588cf16952d16317846b0ace4f72467d0c7169e233c5a24b4f92161a1c1958d908db31c5c36c490b8286242a557c1e321d62bf2186c30d201525b65078aca9217242c4b68aaf1b45242e387890a969b2e7c3418ba292d30b7412a46d98db219da22bc59b1689005e00b87db08ad16be55485af12d12d2e3468348955f1c343878aae969347548458676960705642604b01a32646dc0d588c701cd2aae0da8aab0bd61c146334aab836a17b253bc4a30879266e341899a94d718047e6470b8e461a2e385868a94c71c0c324497786fe25da2d3c5a714ed297e531827704d6297a531c395073a05445434a5f90822816543839693eb2b1c325870305051d9e391868b8e1a1c3c555400181260002250d13909422ffc2488c06800304f400045818ece01fa1e5ca0f0ced050e0a18f51028647a40a18a5f004636b4581825704da09ec1678b4907ee10441e585810b3636344fa43cb82862c0c13d8023160224dc314870314be1a2c1368a6b0e3204845028f0b05560adc1e54a0582862c0c5a484111b5a04d41fb82570b3644ec4faca0513ea1c8c36f870d14c52d26011814314be2c0c136827b059e1c645808703126e4e2c0908582960319240a14a6b8c4a0964535468b9602050c58182571b5a4dcc3454b038ca2050a52fc1431f82297a502c42114092b0e87f938a94df3afc66081e494bf0a3458087230e1a1c2c52f468b9b1a1a2a525c6d309bd28163918fcb0de22c0c5619063140904b609683c89477) (ReplayFast.packedGroup 6 0xd2c30f8553215e024c19e842107460e8461c4d9d86920f4409a828d032a317a6b3c349186a0f445938d671b1a00041498d970b9208c40058407056e2f3a6c6c9b7131a26cc4cb8c1b135d1eb64f9821b0f5935be4f7868113d9359e1a48c3507a22c9c13c8fbd00162fd40008d931aa9000650389cf15f2000457f4c3587a22c9c1a48c35026a3b8c6ce823118be36641138d6f16ca36346b34937926e192a6cecc35072619426b3c6931ace289a6b7c2271ade1a4c6564d9992aa2634995894e9adf089c6b7915b26ed365e3c88d559aaa26da5eecbdd17411b264f68b0d175e1b245724d939a8e086c6c8c9bf13c61ed44e04c359afe3fcc61a4d8f9972355a4bbc00b12ee097265ccced0d022b9c5878ba515761ed44d94c3584620d241e88b2719722d946c78693144e27cc4398c190126101c61a4d8f86923634a0389b29b1b36343408b0f15f6288a6c6cb0d15f6288265cc23119722dc451389f310e6024c62e4b27a55e2c9c3d380b5016e0afc068801f054935fe13c8b589aef2e1c5d092df210935ce35e8e169ae32c4457c8b07214a2c2a0cac2271ade1a4c0ca4d6f844e06548508f6498cf485c6334d6b844e351a668ccd1162535a61138d6515f62dc43498d6793e6024c61a4d65867e184a668cb0d19a22c3a620ca07139e29f45888af9160e2c2c0498169097e3102610cb7118422ea2652c97d1633253c4068df283f72c6430c90d3109e25344ec8b5d03f632926b1c5cf23a22f3a59dd0eb26c636e41e680e1040e2cea5fcc17b051a2fe25fac97312aa25bc4be8bf5136933b66768b0c9aab35545754d61a43235364e093fd137d35164e78ac5161633846ff4c5f9a8a281a3c8cd4d076116c60cd828d0b9230cc5e781d7046a03441758c5f0f2216c26afca0d1446285460d8a209abb184c8ad833e876340d41d88422997332e44be8a7d160e28dc5854cb9997225545008a1f146e287265cccb91b11355e57589b71626355656087b5175135461758de501c2039436a8d5098eb426463a4d53a06a35366a68d469aa3180c39d4c0193e62bac4db8c0116253536113880c9a97351c6a4cb0d161e2be460d8afe9a8f108c8ad8a0307f2280246dc855108a22f446d86c9124d35164e78af919c2435a687ca07140625544dc86c9143d32e657d942498031b245db4b798042007c36a86d305d6137c35b4aaf84620a345fc8c329083024c10d8c34901b25cc1fc896e8f23280c43c8a00876332e44aa409d813a0c761568316813b1b3c4e5862d0e2e02741c7805514c10276367940307360ec4382809d101a18044ba90110bd108ee1ab82df0476210426993be84772abc0f240639fce07641df40499a76018c6908cdb1936350c6bc8d7704760c74024811701fa021c5bc41ad8c0206b226cc4d90da61ac2393d42d00aa0efa35cc7910d71084639387290e561ac41088c0094970d9435b86b30042292a03ad26700aa01d405784f901a648fa1a4c3491f8216fa60ac5c9096121c638c87711bd64c1a24dc14f1bf510de5fb808d181a21c401b43499a1e16fc1b783491a1e16fc1b78719182a1b640a18d471a8a09ac13b8437260e1c1c2b28d48886f1c646f58637086e126c7ba4d478db216fc6878c150e32166c0a1836f1a8a09ac13b8d4700563dd46a4cc810935351e1b78d3f059e053c2bf4c31986227aa6a2cf5d0b7d305614686d88937166c155849b096200ba1a4c71b053e30541a44d3f8e3230343839307052e0b3a561c719266210445614935872a4dbc49a4c158c5a4c1a5ffc36f0e8a13541cc826b17fe1c0437d8ca71fc23e0460a937091cf3724761836f11cd305688a8c148cff1c5c367862d21da34fc52f867f08661dd21fad36f07e934fe6ce94009a3f15840aa917e9a37158438b862d15960dcc1ba8c229a1f0f442df4caf8e2e1b3c65746758c661c5c3678f690ce9006666681b300321c1a475cec302ae23ac4f54d0985524faa67aca0312aa1ed450e4ced935e2adc57287b5174133961138ce099c72c448ee89f09907320c2bc844d16c533864be821d139d199e4be8667140d337e5a98b21097e2d0a66cc61f0d493346588843f140d333e5878abb27fa2b9a238c47120b642da453c2b9114d33263188686998b26bc5c38ba1216227b265fcb91142a2b645528bf515fd32ee43984229973086c4dc4cb1827a28522d7c5af150d32be31686b31b3a19da1adc11106b516862d08ad915be168c4b94bf3889a2f5a5f6d1b51f99230e3168299118522764d78b87175e4e944f646938d2626da333c66717da0bf444e4bd3936e40d44be48f391e6253a1edc3db17e62f4a4a4c94908462c32299c53316d235a21add35b06b532ae8708036994b1c7c64fcad5131a2be464bca970f6a2d82649cae505962882642d27109fd2e0e34791d117362e0a634cc6915a932067b48dc711ed31fe85585690bd131ee6ac8d0b0312333a2d8ca7d12fa281c2d88b0698eb0dd44718c2d275a02cc0678e0696e726dc4d7899716e600ba636cb93019a2ea2635c1b30ace13742f64c6995f22a5c5068bf516dd319e8698bc297472e445d18ad892d309c44b447af8d021eba1faca5f0c660fd461544b38966302416249d58c5e2752632c2e7185531463478ba886cb0d941874b6998a22da45c34c639a3e357431f8d5e98b340ec58c4b85970a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe543498d57189235c465c822718f6166c8504395869204d446d8157029e09e449b42078002012485a823106920e8c64b815b1876364411383df01260e749578c5282b701247f5406b809237ea000c39506de0124000839106e60dd4035815a800301ac1ca837506de05ec1b9870506920004867808f09ba097401b8fbd07b601ec5574001872a012485a806b06de0004024839c80d70e541ba83730e0a012461183950e0601ac09a83911f7a081c52582c706920dbc1ba817b046201246008cb90b96166c63d8bf28b97172c57c8ce12141172e13185cb12dd081e0358349072a0dbc448406b86920e541b7804911ae0e7412b806b0b3633b46ab8cb9185e081c6704395872a235c31ec04920020d241d08647113a08dc118828d0b9230cc1138d5f043e0d2c15a8d0082b7056c0288860872b0e5402490010692422431e8135029e055c69f8c5f1307325c6cc8d91186a0f7a4a6cbb919c211744a543958c7a04d44a688d7009240041a485a30742191c52e91b904ae0e524a6c63d026a01241a4814f02ae253446d8d3e929b18f402490010692224609a88911a1d227602483949123317c61c8d988b472e844d7889d0b462e1a323c7ad136d18f6024839680034abc13c8257069200042da8d9300c514ee6a6853b163116c6586897d15f22bfc4488b0a840f089c031406d8846351c4fe4063936e309c4d94001800225f2024c3d1069201b4024813507260e3c771815502a2081c7618647129a018c2d88ccd03660fcc21d82dd14c116c61468c330b6218f45b88bb7178e12fc603463d983e320c31e494d840e01b402483490726191c0aa828d026a30cc1d086c9844e357463646479f7a27d4014463d97022f5c5ae8b8d097e1a0435e8cd725b633722d8d2b3170d081e036804902aa0e4c1e88349040e27d414144d79aee26ba202c3df250e0cf65528b7b0f6a2b62141c28d1866355c1d0826391e20f7a103c06d009205541a483d1040e30cc6ab83a1044e352a103c06d26de01241c78393050506fe583908715fd012603683d1069206fc13889f500160e6c382837502f601a414685c91866355c0248cb9035a336c64d85ab1d7e060468a404986920f4403681bf04e20e6c1ba8069051a002c4fa8ced042217240bd86ff1aae32e466d8c9b0302345459d834907a206fc138806d13ea0e6c1ba817b04c64dbc03485c9051a002c67683730e061bfc38290eb26c60f340f180e1019e079c10380a7054a152c20284b50852307415c804918c632e44fe41bf80da06fc19e837112450cf603683d1165a0d2426b825704f20adc034833c89af01b40df83d1165a0d241cd870506e606b403483cd16b229bc61985c9051a2f3c7b685b0837f01b41e88349037e09e413b82b7071a035c26b8a5700d230cc1ed828d0b922f3c62a823489af01b41e881bf04ee035c1a48279056e095c26b833d8b920a346768c33067a16ac5b28cb91849135e034806c867b33b46c78646842326344d19285132d06fe1a483d100da002c1cd870300d2192c1468c33037e30846b58cd0837f0e6c1b986ff001635441cd870300161acc5bc8c7480db0f441a4833d04e201b477181bf0462084431e8dad04c6135c14685c918660e841138d1119e2345431f8cc489af0e3c0638231192209c41e883651b0a0b741d389eb08120c5c15c86c92502135c9bf46c99f9a29ac2ff8a468c7b0d241e88dad0c7a0d241e8833d00da3b8c1088dad04c606fc1c78271018e058401a836505e636141d38408842301b40df823119220f441c7833d04e20d247de8727042218f61468c33074235541ef931f1b21084639380c718620b7c1b241bf87a201b41c78135067a09c41a482110d2636b431e81be8d2726344d189a9214a26d231ecd71044e367421183f71305098e00385cd0b7a1b243498cda837f3b8c09a8c01037e33b465c86c908f2319c61e863d04c6229c6758be9131a26cc4a689b497d301341188c491ae2088c6c88443044e07346568cfd17d2047411e84ca84c70b1c6c283a70812098c5f9c96f12fa172e6c3897284c708c46b88d91044e0ea42138cad18ba098c67c421187a201b47718135067a09c41a48fbd0e4e30040df88db046232e43648211199e30cc1d085cb1b210846118838f04e20f44063814f06ca303416f8d8505b60b3c4f58707074e0842364c02f0a8a17342de853d1af1172e62486c904361a0490b8bf319590f6e2e58c4e80db0cf4138839b07a201b41ba817b0e06478c1a48ff319622aba036c33d04e2002c1a483d107360dd40bd870323c60d741188ced183232e465883db12de26cc4d189a90e2601b2658c2b9251d313e003802f23a22da46b64c418462281c4e78a7d19622be2420ccf51882089c6b38d9d10822d847008b629083313c4204d9d844e278c70089e89acf287450f8d49a6ee4892420c9ed14422f744204cf59b3225f262bc23118ae281c4e78a7d19632c1c67080932621315e6c88227192e313e0498c5d18ae18fc6274c9799ea280261ccc491b2230d611390d6964f00041ef8d91044e316c647809319610f7e64b8ad48747273c57c8b07158a2c2c1ef8b10867b0f441a48c351ace04d419e8d8d07420a340ca43a19a922c4a19ecc351ace16341e88ee3071e0e4c1a48b271f7a36744db895512de25f44c689b31346265c4da894f17ea) (ReplayFast.packedGroup 6 0x11a49038d6316e50bc61b880691d860d2400583b9026a052c6068019033f0a3461b8aa5132e2dec51b8b808093018c1b88001033e012413883bf1fce002c05588f480930d246d6800100c6067c76185c9051a0acc09a8be3067a0d94178825700910d9626a87ab15560b9c541854e85e30dc41a485c9051a0acc621813504620bc41fb919308ea23d46238e0b00a2199c61b836485e330dc1788b9286cb265c5c98afb14290cf600384730a5d0ace118834926aa002c15b8407179e25544a7897d264e26da0cfc00100c60dc417d82b305c2067c5a542fb9d86002c69e85830aca0972159c37102ae23ac05f82e909aa2d2a036c87312964e343e3406385f6018c00084e706920e0c159806d05ea0e941388969116602b47fe801f13a20ae415685c91aae0a345638cb91a7634846088c7320aa011407587a5013101b6031806d1056052c38c836f02a23d7413582b31f820f4443882ab05f60a343878c81182a001a036c34905660bec0368135197e355c14685b10a6501b61a482b31afe2fd4668822700da3342159c063000208ec1fa83d1056508ee9b78271286a02b47fe823b10710ace000806326de0bec1a483f50b92355c146853313b6235c65c82b3026a05440a58c0d065630dc26a912d0e5a17ac0ec90c886572bfc19e899685670d24195839b056e0acc2d58d43069625f2195c7050dfe1c0c1ba8c2d17ce02a426a88e285f701a40314283a1c213fa031c28300c642d409a900106e609c41d283491dc608c417d87ff0b920a34028821f09550bee1a483a5000222cc09a827113d6219c26b421193ba401c4f1406384221c641b7828300020d2417d825704d609e413b836500c62ffc43386370b92240453040638b4616d42e28063200627bc5c68bb106564e921b2c00105f609dc13582110e320dbc1418dfb029e02fc9c78caa85f73d7410842f1986e2bfc4ee8a15132e0d2c20f4211869236b414180011aae14cc67682110b920a341b282fb10ce2404178839904ee2812178c1350b1a3b8c3a282f10b622e8c4cb8bd719790e66000886707321c141ba8a87219e01ec02d8ea109ee12b217dc34905f608466d682108a5f08c401785cd0b7a14bc4a68d748b8b168c6b78681171a2ec419593a5136516c60668ba515be511c5d34533992e281a1d0c13509ad0a0e141823104e20f441a48dad0a660a341d0843d026a10122bbc4d50e8a0e6c3828375219d14ee11884d7027b04d4202813c8a670d241e88d5719da0004138891f073604d426b856122fe12dc26a843d161e35cc588452f8b9a16f468a44d79a8a10f629d8d6107b70d14944428385060f441a483da880b0a342e48b19067a089c3de8d9087b70a346cb83a1960e2bfc09e80cc86cb2e0c01742fb8b6a1e444be81bf827a06fa141cdad07a208460008349042216147ff81351802343c6a9820712fa09fe2d48b068423166c6ab82070bf61e4466842078cb2354c5838ce1244a2c2a0fdc01f015d04f64e7897d027a2bfa024cc37171a2e1c8dc8b92800300040fd8371009240046e49355069209e409a852f0742081c3648d8c840f188c8d9834b1e322c520fdc001009207ec13892bf074a0d248f4828283f707ec000804904220dbc7e0882b16523d740a8814b04d6081c38c887119020aac60a4207800208447ae825706922ca40fd804906de1c644d38fc1087a47442e78d4107b6081a108c21104f2095c1a481fb0002012467688d3051a09fa108c3490092000495f839d026a0a3417d8ced0422101457c8b07250a2bfa17dc049222507ee46b81fb000201241a4836506de1c644158f5d026a05440a58257126a0bea1b2c8d703f60d2414142fb85f6213c0318d7706ca400a17dc2fb09ad07ee000804911a506560e6915b13e500060ca8349009200046e4827903f60dc48009355026a0a3467a87ad044e35720cac04900024d541b890011b9209dc0a788e7032a3ffc2cd8dc906e240041a492af26aa310c09a8cf5188208c46b44195800201246e4837120024d540ca827704f20d2447a83a107de191c1fb83b0832b0d24024800106e240046e4827926aa09ac09a82771d860b3c2be859b255e33d43d98801032a310221ecb6914210f6e545802e874730945b84365909e2d943408c2485f7191437986170aee2e3213fcc5918d2113465f420799262efa0fdcb0d02c32be458391b115fd02de01791d10b8a1514299406b8d6e1ac436a90448003081c00080b706de1c64035815b0b920a341a48135074a4f8c67a82310092269c31e827918be089c67d8c5b19e20bec6b2415b82c24384578406b80d602de05b800102b6172414683490092355c1b2827f1b1a33b465c81fa86cb08c409a93e319ea317c64b8d9107be089c592415b80020d2405b82070ac2055c2be8dad0b36355c0ad827106ca0e5616385ca82b704d44c18cd0816f012485a8207069208c47f9828d0b92056c6768211164e1e9c05b801d17f1081e1ca82070e3200041b783a30b1a2f8c6de87071f8218da1d1c3490002081c1d283a3072a04d438c804906de053c0ab8771052e32044f582cf21c210f43148c3b19a2089c6ce8d6703a6024c5b88b6d15aa511c5b743a3927e215445e886511de20f44934395809237ec103c207072a04d41a4828d1b5a33b42d8840504210e5610380011dc604d411880490692)) (q (ReplayFast.packedGroup 6 0x18b436784a10e0e44b402a855119ea31041138ca917ae2f749418f64813b00941b88ec3000205940a7896c80c7002c09a834900c6067a036c2b10cd612c2034c3a7141219e2031c3490002009476183710016055c0a782a304d633245a582e9226a0a64163871707961aec03183f7067a25245c78b1080c7000438b802506e2002c5a581571d86053c15182e905320f2c55e826b199244d411883491dc604d48c98475017e382c420400b80021c5c01283711d864d54005840704e234241548ddf00d2018c0d7825d1ed243844ea4069804a002c13b826b1d860004250862f12ed018e012800b06924d5415b840700c608c42e4828d179e253c4be89a324da26a2031c2fb004b01a4012836f00020a7c95e8717013900960008717004a01a41a4806d018e4dbc52f803500660084317856714c206b40318271277204f419785c9016e2a64235829d0dae12cc03e80e680c70d240008069018e00949b78a5f0c5e008438b803514c201b4146832b00c604d41c8804919da15e406e80cd089a2d145b04063869201a400080c70cfe018c012936f14be159c0368d5706563fac1ce8ced04ae313464f84d1168a179c01785f123b5031e03680690692031c1388133216904f63678436826717241188f411dc60154028821f062e253c4be880d068a109206ed1d1005e112c2cf8c511735031e1a4806d037e0002036c06911a60d240348025211236b46768561000201b41389001216a43141b98d1f1846233c25b80632872385c35d8a9880db00947f980250ac2000438b80c704a20d248448dad19da04d40a781571dc601b41c88a8710ce327c9f18c5719e9031e01280691a36000204ec09d078d00960348001018e03741b7829f257a1dc40158025046d03761a480011aae01a406380dd26de297c09980630c5e0cac0cf8135073a0e5c13c870519da4354017846b15321aec5e5413380020d2446b86cf0cfe45d48008a99016d03761a480c7046204f40cf40c7800201a4063836f053e126c3b840c780d2234c1a480dd0002031c0ad89cf160e04cc562415b80d242d409a900106e609c41a482f3012248646c8894e82674f2c58540dd869201a400086cf21da355c65782712002272ca0190c5119e2a6416391750b7a172a04ec20b076901b60008a0f0e2e0a8c383826b167d01a6000834907a21c5c036809d214633b403482711ffa20e411d832f055a0b1c031870127ee19da034c34907a201b404e806906560a346ab8001214633b49b789db195e018c06e8133071e0e3486a802f168a242c54341338002428c38b90d5005e2d140ad85a7073503761a4806d07a200046578bf500c601a4195828d0b92355c8518ced26de276c06e90d5005e04cc15b82b100f616bc1cd4133979e3f3c25a409d80da0f440008349013a1c141c7838d00d20a341958c9f02c24ee46768133035a0f340cd92830aa62c1c56f8879156104ce1958c9f051a04ca0b0c34907a2327c036809d06ea01a40bd85c9051a0cac0008d57071a0e3c3828133035a29bc0b08ced089a32bc5fa92830af22f6c2a982131a8e2c1a0b0ca63013904ce96f9283226a33b204ec06d00020f4438b809d13b64dbc0b0839b026609ac13b897882c30d241e8806d00d20a34195936f00021c5c0adc5170aad02761a4800107a20274146832b1b5a33b406e839b04ae342462c8161089a0f7c4c640dd86920f44195828d026a30da04ec06900db0f44000834900da0dcc1c7838d013a056c45980dd0a76219c2bb896b150d02761e8806d04620dd41c6838f06920654658809d1fe62fe4652409d86920f440368195071a02746ab8231071e1c146b88b19080a0d249778262813b00041e887170d9e3cfca018b1d1f1e206426d84dd013906561a483d1032a0002036c3d100020d2403682710726056e0638ff3037d01b61a483d1000201b40ad8867040e0a340df832b073604d421e80cd160d06fe6578bf51b2e06fa103c5611fe6422498489ea82b701b41a483d11aae012411880010e2e06541cd8c91040e056c2e4828d016e0e5400088a7096212d42368470840f0e6c00087170c5a1b3c46194031f1e1c1c2b4881900aa0c720cacd57195e2fd46cb8af9160e33848a1406d86920f44000806d018f355c65782071b2e09fc5fa406d87420e6a031cae9136a2c445d387b5157d012689a800180c600047ae83711585000603183710692000402482711206002c5688135033d01260318001009200a2000c06306e20d240ca9001080e08c415980010b920a34036897d14fa2c1c67088e08003018c0008271286a031a159c063032a09c4005804906e20d245a582c700da2c3c589938d162101b6024806d0329031e1b880c71ffe1734159841508261cc446f84cd1f990ace76191b7146620fc16c8a83268d01b60318271001604d41b8834927fe0b1c036842307ee0fbc0cd8ce3039a27bc9c689f2832b0bc41a48dad0092334403185c9051a0acc09a839903290bc61a48dad00923344178839987ee0cf61d88cba85e3018c17d81350092065603191b7058e464c0cd834900da07340ca89b88093018c02480011d860bc413b833d02961c74606917509a613643978b0106cb028c27f433d80c60004024837113b636b4034834905e209dc12b85c914ae3b0c9aa937d056e06bc606825d1856136463283e91602) (q (ReplayFast.packedGroup 6 0x4f5c9249008833b2c3c32589ef033a0b1c6f983d90e39192e32587190e7617c45878bc50e2a0004538836107aa399c1c38257026a09f45b68537215218442cd821303be079481580910afe13d42b88b8c8c972f14393819d0e2a1aec587800114e20d84733838704ae04d413e8b6d0a6e0ef439186e90d560d1432583171776024431f84f4833b0004538836113de3ee40ce8bb123e20e1c9ec8b8c8e4f0b1c393800114e241ec3a2c71525e62c3a393c2c70d762f141ec871d0e471c540008a711cce095c41c830f16da0d1451a471d961e1c540008a7113de399c94e8257068a22b238aca23161e2f148ad822713650e4610983908e1f2a0c89546f39cf22e92370c21321411b561c3813b13651b4e8fd86a48d9326fc0a08aa48d73178c6504693885a13b424f8a1b012d1a1e28e89e08897112c536467f803e4daa33ec0851e9919e622d8679055e0ad432b8d1d1a6e3aac6ad467997fa19545fd46758dba14fa335c037150a4172258c4b113ed0b3e0a982ce8cd32d1c5aa4667a6620a840d786478c8e24da32cc2750051191e7de939a8c7b362c39046298c522cd459b9305167118be31392291ccd18a6863802e8b671bec381938326e1002e2d9800a8bfb0194043850d0ed517be00083d28b97121c2e045c580524d5a2e0c24900020a122dacc8704ae2722082cac10b6a04144df8ab709aa4efc50085a70eea46e455d45b58b6a26fc035c06909aa4efc03545b583860302082c001020a28e455885510ac248245524105994e3f84104819b09aa228c9cc854f2192041407380010daa28e435a82c705ce3ee453c45b19fce1c0c0b945af8d7a1eba2d3c25f0b4d16ae3728a950d45169e0008a388b47255416589728b3f04142a5459d88f619f22ccc0fd1c1e3a8c17a84e71981144e3bf87dd0b26144c41d915e8b2f0104039941301e633da29cc1e50a72078a21ac43508e516366ea8ad28af3054c2e04577a81e2552235c6fd08d515ae295876c8ad334b42898d348aaf50944db453b8e0247f4167453983fa3db2096c12d0e0d14ce75093c309f114be12b8fbc80d7189c7de84d500d5145e2ce85f309b113c62f9859689b315543e044d7896e1ada266c9f102822e42259cb8d028227ba258ca15028226e2255cbc9277d12866428544886b0d4421a421d932e08744ee449b8e6e37ac0bc448586a234f221bc379086d11d60a98ff288e3097c9f8446b8e021c14983446985c62a240a98584889729d43408a70887b471452c443986ee10447dd443784d22322212c3772435107e38c841108a110665fb86b70a4a00e2207d41b01b5081e0538206880f1c142be4405990e1ec202dc0a704e601ec0a9805a87eb00c41bc82971ee90f7e2be88c10b090f4626984f8878b06bc1f943c389a600da1dcc0eb0ce50ed6134827313be226a1d8ce7d104101a60d98068874f150c70143a58ac217fc9d543a1899e147c27c439d82a648d21cdc2cf18250e669209266872f039c5419396872b45d435982e9006d0e4e05f92fc872337542fe8e6e86e70dcc564438f86fe226a1c6c2e1077e02ac05282ef01122a044ff88370ece02fc26786b487030d7412b834886eb185c964437385d227fa1b8c75100ed0d267dd8dfd22e10cf63168b16865f097c17f431d8c2e0c72195c5ff09b61ae218ec25f0c850c3612f878685f71b843e2429d8c620a720dfc631037d0bc62b385ee85df18cc61542e38ac615f20bac37b02e90ace0a68668823f018408f424d8002093214ec37d0d0d0a2e38c93f884ff023421c427980aa231201fc499007d09de0f483c284e30b84a168727003a00847f9826b0e0649dc7f3426b82e6279426f42638a72184212ec38121c109468568ef30d764f3a11dc5531db508de3588aa10e7508463808ad70b05081e00e815311c506fe1bc87b8833f495474183c4832b0ba455941658412039a0b0c4f107dd056e24284af005d055e5418500829f053c383415185de2cf40709358829f0954167414b85c64dda09ed42f017d04ce20c840e81bb0a2c01740c7935212fc4c640bf8daa1b4c073409d80ae0c32036c2c7096e3cd2034c4d5194e17ac380872d2259018e0318ab10e222aea031c7130e2a2e92024cff316e9009650e809316c100664f682211619002e4ee859d13c50006000802506e2225c0008717004a0dc4761800b0092145c0a88063003229841358cc90051018e01280010e2e0dc40058ec30092145c383814b02aa0d242b58f6921c2018c80093b9277e172405b94410961018e03180290049018e01283710cea0002024c00b00c6000438b809d0b92012401280dd27720dc480082711d860d2406380bf00da0e9c09991b705b201a40734133874e104c46f80698dae01a205fc58d17c602dc05f943500aa23d454f8b890e45031e000804927720d24012800b00c61c5c04e85c906e209c42c68be3026a3b0c25087071286015405f84b108b6031a06ec415107d031e2a8828d018e15d41f78aa516f6265c5eb83f70b3102fe05b84ff062e140426689108093002c000871700c602742c6802506e2012413c8277017e23d498140498692000438b800b00c602742c68135004a0dc402480bf2606066c10881cd04423382063c19b0aa215d457f899710ee277205fc34900021c5c0058063013a0a342e482310b1a3b8c09a802506e2) (ReplayFast.packedGroup 6 0x34ac0658cf30f7a044469881c302d633a41d8810901fe3494630804709de3cac70187650ff6216469c87391a52107418f88bf15da38cc30585071a66129c69643b182d633a40e18d2b0202032c679824b0f7a04446988bef01a2165c0208f570e9e3974630878b06a7040c692841d1ba634a42e8881f049b069408e8cb682d7070c69581111a6205ac5f780d11eae0d3a0b5c1c31a5604040658cf304961c0c37f87bd022234c407480cf021203fc6928c61008e13bc795816b0ec61d943e187fb10b234e439c8d29083a0c7c1a985310e6e1ffc752424b83da07ac694881f196d04960e584ea820f198467440d18196040438186ff019e1cdc39f40cb9a56032c06980d1148a3494067886918c2041c5f781010dfe1c143de81111a6203a4277867519d2092c7ab884d03920bd417e8c951a2e049402c87f9049a10a431c91228497033c06880d310d231840838bef0196291469281010e061bfc3828737196e060c64a8dd3024a0ec417a82fd05f2345c691824b0ff236bc1758c6b0b890ec60888d3109de0ec233ac0cf01a2034c4348c61022234c427780cb148a34940838bef02d6204c3ad87e91ba60a3c0d3c5d1034d05ae08087030dfe1c1406882f505f205aa0d3d1791a5d05ae5f88d2282030d3c0d380cb01a620f4068867519e62914692816b17de040469987bd022234c43658829109a1d6417a82fd05f21fec68b8d231dee3edc69c86ad107e141469746cb82d62fbc0808d330316064464a80cf1de119d60808d33022217863058d3089d71eac64a416b820234cc0888d31020e044e3058cf2820320f40888d3101d205ac69680650a0e040463081130212349469584ef09d634a469b86e30b3a1fdc72682470e72195a275c10719e6042469280810f7a044469880e9063e07b441d8ea28227040463081111a6205ac6968507107a034c06880cb17de044c6798a451a4a20fc0808c61034f044469884ef1a55044e6308bef007604443de82130eda044c2ef875f0f1e1e6c3f6834510521d3c04081111a62141c03280e91ba617442f084eb1a5e178c67481c703d208ac0d38bd11011178607480cf22aa025c42b87c6820320f43de80ff02022fbc67985df1d260444698883d02d6040467981031a4a1d3c3ab88070f86178469b8e891a521ce469c86570d9517860818d25022220ec69845df99e61e1c5f7416b82d60d3e4158c6082d7034c41e8d371a561ef40888d3101d213bc1a78d25021a04246798bef0ece0f1c69c816b0e6623da1e3c50b0ce905ae69581111a6213bc0488d37107a033c7b7866d0bbe13ec6e987390ba2178422b83c719d22d8486d8a9704ee05ac65b476799e61fdc3fa87530eba20343b345df8a022a821a7c83d1a56044469884ef0122034c69b87bd068a1b8c33484a717de044c41f8db9069e142c6978d391d42177c7b7483f8f7a044469880e91a6e20843718e9a907b04446988d350c1233cc083810d05850ec63de83b110251db603782130f7a033c3a9876c90771b8c69b482b820603fc16148198ea62082406c06f0f7a033c4148ef10e7d200687f8ce88fff018465b47c7992a1eac69747bd822234c469b84911a551ee63b487b383d207ac3d7cce90f5b43fc65b4499893234da3d5c1c3038e33a409191648223042c08882c28f4b07bc0f68d350f231ce469447878e7e06347428c948edb20a439f818d1de232523b3d15519291d2e1918785253d1d160f182c7249d1c8e0d98c028e3b0fe4325471580d200a2259d1f714e904f609e86da884b16fc5888abf07f22ba20cecb0f033a2b9c1c889ef080e2e34110800114e212cc21243db8442109c1ed9218884b37cc84d874b07ee109455d46f38aca226a203cb0f072227bc38a8bb1080e166c9368ba4880f0e444f7871517622c3c0ce8ae71be60fdc203819b0de5101e20383ee8e2b2c3c2b0839113de3ffc2cd92f510d914be29791ea8cb34c740e94391833a2b9c1c88b0f178a288c1a5865917760004538906f065e108436ac2c707ee4b4a1c8c6d5000229c40ce8ae7277e12dc38a8bc3071a10e41c84715800229c432c8bbb033a2b9c5878fad058e4cb438e46d5978a2c3c5b68ba5228e26ca32cc72316da19640ce8ae70daa1c541638bc30e8a2ec40d9843b0c9d1d1625f91a10d4d1c8e32c819d15ce1b540148b0f1272000453886670e3b0f5c55d4659833a2b9c36a86588e2b1c7458792930e291c760ce8ae70daa2d440144715833a2b9c8db83ed14e21c0c1bb920b15751b565e28b0f241a288c1a586d5042a1aec38a8a3516d91c5636a82150d760674573920d14462f1458782ef0e5e4c844ff852d27391b561638b0f178a4834511862713210e4612b8ef515750b46211842104260d1480493411ff90676587800114e20b440ce8abb07f20e420cec19d05a327bc0008a7106c21b520cec715000229c41b08b0f033a399c1688386833b2c3c0008a71033a0e461c88422833b06745e18b6d000229c41b08bc5070e04d41fb871d0e8a034411a800114e20d841c381350e451d165e28b6d033a1c545e1800114e20d841c3813507ee1c74733825712721c9c07390eb0e4707940ef809103363ecc7dc869f058e1c8a393c0a1282a224a38ec71901c2038c36d92450e751aae733825708424fec791419d833a0fdc0008a711cce095c64587448c97)))) (q (q (ReplayFast.packedGroup 6 0xdb4122416b812a3c44679410180360254679810121ea129c0008d3304f232540c28f11196d040600d809519e6040464a8c8d003602546798101192a38c417a81db17de34ac02080f700be032c65b8dab1a6a34dc28481f9045a07f41008ce91a52020c0b58d25063e2a8a0b5c30902bf0ca4a39410197de34ac24980f7012a33cc0c18cb7237643fc0198ce91a6e040479c8ea11ed634d46978d390ba613a48bc8aa7078d040604a8cf317de060c65b81ff02fa34ac08091bb0066057c00d8089019611b40ba816791aa0b0a0afc17d08d6124c239901b005d006e00d8d2a82230cd42928ed880df03c4423809680a734cc0c58191277a325200dc01b0057124469b401b98c213bc023852d00a601bc0888167011e34bc27d842d08a600042b6802b003621bc0af813f1929059e1a28bef00be13bc078809519e606040b387510ea61d74795881303860bd475b8aad03ce34a487b93d305fd04460298bef18c203563ed811080df014c5f78d2518c22064277875f0fda1fdc409913d10b20bd417c8d171a72348c124848b06760bb4697869d1931014e630806f00a6014468b8c951a6e18fc277804701aa1e8c3eb917702d6116206ac09519e61d7c79581c303920a446744099a37632da037c0cb00fe3184277804701e234dc04c82b51a2e18fc0378d390dba0f1c3fb8e4d0fae200c24184590d3634b42dc84a71a6501be04a8cf31a6e008c065807f0132318415a8d1701aa33a431f800100de13bc023852d159a34d40c487a30fae45dc22c8015085615b41338d2d027e129c64a8f7115b906263af8f2b039218140cc41818a16142469c8acd1a69035604a8cf303fa34dc31f84ef008e0354795875f1d6e1e8c3eb81d522ee116464a816b802a04fc13340d5812a33cc0fe80cb1d81026669b800118c213bc078809519e6032c69282bd0dc6026467481fd01aa14fc3fa875d1d823caa06ac52d0a0e14142848d2d1a5e34d421985010d710266371802309de03c404a8cf3019602643df88590a7e34bc69c85030a1200e469a8d290646152419d81c30f26348a04cc4ef008e03c43fb87f50fae1d7479580990386072417a82f9192a348c0ae85c10ada18e422c4095819602545f780d5196e06240c08d33192a003c028880b1a5a34ac698842b08f6000407d8d3702d633a408e81a718c2071c2778f2b024209dc0cf86090eca3d7c69287fb0f7d069e06a8cb70302325404a8bef00a2032c0c48d331a56202c698800f1a5a10ac23d800101f605ac674811d0106141c0f58061002e067c0c681971df9067e06a8cb70302325404a8bef00a2032c0c48d331a56202c698800f1a5a10ac23d800101f605ac674811d010634dc03082b51a2e01348bb87d30fba1cf434b8247047e0904388858f0df1005e69b80cb09ce02cc17a8197056a414c00b8d171a461134227823d04c9065e69b8d25057a1b8c2cc830b11c9005e15a90531a2e348c026863f047a005a0c6c0831a6e349415e86e30b3214fc18f831b0fea34a4691878d04920c2c7898de482d7048c0ac815f038607642b68c61024313bc33940d5a1fe02545f780cb19d2035464a81c50232063c6998d2b024200ac00e807f08f212a42538d311a6e34b407d842b0256058e69680650a0e032c1068fb10286058c33789651a52389c69141639a5a34e432b90170dba4b2a095c0cb0242007403f84a9024b03a469841219d0634d409084a9021104867418d35192a032c695804b19d20714109904321ea01fc63081dd004203b43498d2f1a6e345c7418d2b0c7e05e40bd8dc501c611ac6968e4908fe3ef44e940d5824202545f780011d9204d40b18f3102f649ec2be859b032d025604a806f0426063464a873f02421dc40bd40d18d2634ba04ac06f0426177c69a818d192a1cfc07987050dfe1c0c0688c61007605ac1cf83bb06ee0de41b78d291a56067c06a8d2d0ad22924400803b1a6a07bc07981c70d2634bc694803b1a6a017c09580951a460ca4092409581020bac29a82f51a72025419687e081ab04840bc90ff01aa33a40e386931a5e10cc75087f90cee345c29a82d31a45067e695803b00de11e485f84931b8a34c479390ff1a5e0d4467481c30d2505ae0378213031a3254771873e825734ac2158ec508bd04463ac882081a301bc10985df031a325439f80f300be0344771820519d2020c1058d2901c201540448d3503de04841cf837706f20dbc54281590852070c63f81111a460ca41ec812515b6174c69784331a5a15a485f8748824b0f640418e870f91044692982ea8197032c41e41098c1234c2080c12b237503a63048d3481a31cfc0958178819704043de81111a62032c679824b1a5603a45f780d10b2e01043a787510f161d740928ce902123cac72e835318c10426084834e824b34ac3de8111019603a40688bef0b2e1d3c3f4816b020234c4067812f037646f40d341099a561ef408880cb01d203445f785970e9e1fa40b58cf3020234c406781c7024a33a4697812f037603fe2e8917881d305ac0658cf30202033c07f8c6101d2071c0e58ce9192a20bc0288c0e81d334ac0888d3101fe318427781091a4a1ef479587650ff6216469c8739022234c407f8c611a563cac3b0879d021234940b58101019633cc12587030dfe03a40678d29083a27141158737033e32dc0b489bc82d7) (q (ReplayFast.packedGroup 6 0x2fbc0078c9500860b0469980130ada04840a2806f1a5a129c2e3406f9e561d7c3eb8e4d0eb613bc040806500de10ac12384550e7a0b4e12d91b88243003c64a811702321eba009cf2b0ebe1ddc07880430242004c0a342c19e561d7c3bb80f10ae23c6c009812080df141c277847b00dd0af6040800f192a006c065811703f238e45f283190f022bf43ae915519e502560078c9519d207245f7801b019634ac7ab80951a610a4e0078c9527761e043ae915509da34aa13cc4f704f231843af875d010203b43bb8783057a33a483c8292857b003c64a84a9003645648a94293852608242f18476852734b4032800f192a006c0658d350ad207bc124876917ca0c6465b8205164501c6007807119290a460078c95038a046400d8d331e3634aa13cc00f192a139c27b915518c1009e0658b230a32003c64a878f1dce009c6928a5306661b32013c00f192a04640f4878f034a17440658b2304ee34e400d824d1a520ce413c8d33004e34b421984a316ce40843168f60804f07a404180650a2a009a13cc5190c0e180c69a427780360cd41a08d25049a34a2132c00f192a09945f780f304cf13246954265801e32dc64a8119003634ac78d87730efe4f5483c8d2c849b03e4763424b902a295478d42498b261eb202ec05d058509162538f3a84833a849f58930847f34cc117c4951a6d08b60208192845720a40758f548307286421e400f8306003c69941d58a3a0104696802300c2006c06580f303d644947458cb50e9e195c3c588090e720c6469480e707f608248128ce8801f003c14641a797de006c03b419f819608d20cccd33032f181469840ff8a4e0a3c1048d2f01fe180a0c1c00f0b91014e34b804709de103a007c00f1a66014c08ecd310196182c3028cf30203217c69a400f80a634c42b6801b019615ec695810109ce04745f7800f1a5a34dc0c1819102f6091a0c8c42b0fbe39343d087f722ee345c15a8d2501fa1b8c2ce417b82f650444d74183947e47a497f417b8d0626b208ec11d003603dc02094130ea21d643d087fb01b6114c22c8d2d085210b46978d37011e3a841e3863f1a72345c7b8866d0ff10476065847b092634b40078bee820304040298d310036262429b89a08203166c0298d31003617340808fcb1319040669581011a5a10ac283806508f2006c06584ef09d23184044846300aa10240598cf3038607640a68ce9010607a40bd8bef002e065c69b8281023a0ad465b8d171dc618fc0a189ae82f707a400d94130e9e1e2c3048d351d0a32dc2c785d722cd040623c8d2b0af615b400d80cb094e2fbc69b80412826008c3a787510f161e8408084ef09d23184697846300aa10245b5843325023a8467981c303b205342e8833d19d246047a981e90499040600d898d08b21a344c540538036014c0bd8d2f03063ffc08081911a66032c2be846b0a96368428d891d196d06464cf8998820334cc00d80cb1a6e3d449f5854b0202147428d8d350b0e34b20c1cd2b02f634bc21680530ada006c4058bef1a6e00fc68b81911ea2060a0c8cd2f0036115c4c689b509da12fc63089a91f9a17fc2cf41839a6e34bc9f58b65058613b404e8c6082f7014c0bac0cb012b14642a540798c0e33ca029c4e700a633cc03c8094824f34b4068c51b0a990256699801b1a564e3c2be86fd0e021c14093846b02f632dc04a80d117de01442528b1f1a6e34b433d858b020326744cd89a281a3150423c8d3309ce15b402081930ea21e8406d84531a5a10b447b8d2f169249cc3569400812b34cc00d88270b2234b4240898080f315b44058bef1a56126407980790082006c03987510f42036c2298d2d08523c9a03cc041003611e425180731a5a1d443d080da80a7139c2b6801b00a611e4695938f277a32dc04a84a909462fbc69b8d2d0082036c3e987db0fba144c3ac84831a6a01e469c8acd1a4902569de8cb7026a006c699857d1ffe11ac6dd84651a6a33a42c487ef12ce00043c0823112b21e340e190732049014e91385191852374200dc09519e6060c5f78053012a33cc11881c3012a33cc00d8d31020231840c18bef007603ac0ba81d519d234ac06884790946208469b82c31a5a1d3c3a8842b0fba1d7480b80971a72139c60440d1820231840c18bef007603ac00d8d31019636d42a68d350a3203420bac09519e6006c698818317de05d464a4183803634c40c184a91016062e2ed85ce83133d8c03f4183803634c40c18c95104e014425280011a6e34b4011889f03120a4c6994189812a33cc0ea8ce91a5610ac0328d33020231840238081003634c45778fff047236ec9de8d35196e205408e8886830704d404a8cf31a66061465b8db7020243fc0f1416b813a0b02080c01b1a620254679810103b632540b58bef02eb060c4188cb682d70254679810103ae076c64a801b1a6243d42548d33030a3b3465b4101812a33cc065822f02022fbc04a8cf303fe32dc0c18e811929040600d8d31012a33cc87a804f0952000469983df02ba36dc64a8185196d006e00d8095046233ca00dc01b012a33cc06581db192a04045f781831d5232da080c1011a5a0194065801b012a33cc0ed8c9502d632dc695842b009e075c67481f1010643d423c85070232005c0258d37038608d473282011a6a34a42c986970fbe1e343d08741204a3d1c8bb84550c3a) (ReplayFast.packedGroup 6 0x3dca09874f0f1601fc0298d2d0a4210cc7508d3700ba32dc04a80e706462bf40f382011a6a33a48338d290a1225741968329080634e435681a90ba2139204ac0cb0036023c698801700a634b42908ea100ba32dc6958bef28261d4c0708d3117de03dc02f80cb02ce34a40fb82c30302294c87b8d2280bb07fc0be805d1db1014e00d8d2b002e2fbca0987590ff61d3c3ee875301ee017c03c8c610196091c04a8cb72376014c0ff817d003a33a4041809903ea07cc69a8d29082e0c8a04cc5071a56023c065876b0632039c2928d390cfa1b141908d230b3a34942739052812b141c03f801b1a56005c5f794130e9e1dfc3a980f700be032c8af8d35051e0c8c6748319010607c43b5407f801e325408a81170131005e03c8c611a56005404780cb009e01fc23c84a71a5a34dc032842b0a0e005c0c8812108c2195c2928039012a34a43bf80b11a4a03f4371831f0f8a0bd487187a719d2070c0f9818c8163023c00d80cb02222b3465b915f1a690256215800f192a012c3e987f322ee115468b8681056a167407e8d24802f0054065807918c2013c03f84a71a5a141c695842b00ca34dc23c808f001e325427380b10ffa070c67480830232005c05c81f503e234d40b18cb680f300540078c9500f233a40e480130166025423c8dc5217d02560078015192a01e467481c9002602cc5f78d2b0096006c11584e7012902ce254818a80f334ac0078c950036014c65b81170b2a34d403c80b31a5a15a48af85930f121f9c79e80b588fe34da059d46f002901e600a8053196e165469a81f9001e325408b8061010234ac025801b019634c407880790a1234b42908dc515fa11e425383191c1a069a03cc47b0a0e01be8af85930f121f9c79e4053825246ea00acd2b00f2070c05984330a4201bc67480151a6a07d40078c950232014c6308d3300363c6c3b9878b034a174405a84de80f3014c6308079009e005469a8d33019602c405ac4f7032d02ce0298c6100f2013c00a8d351a66003c64a80cb1a5a161c05980b109ce13dc6988d2b0d2e506c11240b3802a34d46998d2d001e32540378ce90232006c0e1824b1a5501e600a8d35096e0be202bc51909ee152a013c0cb0465005603c805318c20054056800f192a01bc67480cb004e07146d58cf2804f014c6308079002a02b469580cb004e33cc2a48322802b003c64a8d3300a6318403c8d2b0ae2012c27b8d31091e1614273806f19d2046400d80cb00ae02bc0e18f1b004e1dcc3bd877d0ef233cc731878b0f861f6c3aa832308b2114ca0983190c7200545f780b3056a17046928d231a6e03f445586e308460d52059c00f00a6318403c85851a56032c64a806f19d2046427384f71a62015c05781c3003634cc78d804b091e15c43be87db08b2345c31f8d3680af003c64a8d330ae2012c247801b009e015c5f78d1728261d443d08e1b08b2052412f895080f3148c0078c9500de33a408c805318c234cc00d80cb1a5601e405a80b31982070c0108bef1e36132426f8773017217447964079801e3254695804b0a4601bc67481190106014c6308d330036032c17a80790042013c02b84df11122fbc68b85d10d3a017c24b866119e60c8c18c82db1a4608f416a87b70ea61d0ca098073085634c407a8d2c80f334ac5508523001e32540378ce90232014c6308d330036032c05881c31e361dcc3c5802719e601e42718805087617440d281f103e632dc69483c102ed009e0078c951a6601bc674811900363c6c3bb860b1a62009c106826480f31a740e18ce9001e032c0ef832305b6348c7a487311a5101be0298c611a66023c065806f1a6201e469a85230bc6082407383191a56123c07581c3237a06f400e8033025e02c4057849d1f76139c17a866f066634e4692850b05f503ae0378d311a66014c63080791a6a148c2f18d2b091e003c64a857100960824065808f01ce006c0758cb7022e3c6c3b9877d1cc61f743ed88511a5a2dac49884e708a600540c488b103ae044a0c4c69d06320f5417382d71a4503ae03c8d350412178c291808f019604a40e08f53081a4baa03cc19900df032c0298c6100de34d427b84b700f23e1c17c40798196014c630806f1a6a34cc0eb807880df13dc04785e304121ae419b8033004218cc70380b3017e3efa029c05319e605ac69a806f00a633cc0b58d35001e32540e580131a66099410680270eee0a42013c79b004d014e699800f192a014c5f780eb031233a40e48266831312dc02982f90b2a34d2037c28f19d1014e02984331b4e014c69585211a66003c64a8d31002613bc0e181c919d236dc65b806f284634d2037c0f10a12162415e40539a5634b4699806f031232dc2c5800f192a15c423e80530615062606581ff031101be6968d33001e325400d847900de14b46958d370ae20c2c65b8aa91a6a161c40a87df0fc6386c3ea91530b8633a40a19012861734b40078c950426184440b8dcd102901be699800f192a34c400981c919d21654037416b8c0e34ca07ac4f71b8a12945f780f502d6349217ccd331a5e0be40cb4107801e32540ff8205020e33ca17ccd3317de032c28c854b001e325401e801b0196139c27b8c611a56125c11581c30396072467991c119d10bae6d085e885830464400406f8c0a34d2009cd311a5600ac6988d2b1e561d7c3bb801b1eae))) (q (ReplayFast.packedGroup 6 0x43cc69b8b2f028605fa009c00f192a34cc2b880151a5e006c65b811721ea027463040119a6608bc69540099a56005c699822f002234e40298d2903da005c6998d35002a34bc043800f192a032c0048bef007a03cc03f832912ca082467481c504cd00260088d3900a634a400b8d331a6a0054697800f192a032c04c800900260c7c1948d2512ca0ad41048d1719d204640e28d371a5618fc216866514e61f6c3be4009802e34cc00a8d2f001e32540308009196e02bc6988d2b0ae213a405a40af80ca34b4699800f192a12947938d2b21e615c446e4099802e34cc0078c95003603e46928d37056a345c3288d2b0c7e16142b88992802734d40088d390a56014c69481ed002e34cc00a8d2f010e003c64a80cb0ed21dbc404875d0f861e5c0098c610112013c04c81c3038a02bc67482f50412039c19a8ee11a4902660f680151a5e021c3b4875d10121e5c0098c610ed61f5c00d824d1a4a34dc04c8d2a802707b40078c950036072c0098f93049a0bd40068d2480230044695407f80be38340c9401180a634a419681ed002e34cc00a8d2f010e003c64a857100fe2fbc00880610012019465b8d2d016202d42748d310b0a129446e40b5802a34bc216800f192a012c00d84530fa61f643f48779098a051c2e881c3038a48bc67440b1802e08fa04ec4ed1e65004600b8d33045e00546978087002e34cc0298d2903da0cb403f8bef001e32542b8801101f603b407c8d3118c2349469b80990fa61f742418d2d094a0ad468b86510b0a208a04cc0151a5e10b40078c950ae2012c53984530c7e139c04e8d1680230054697808703da0cb403f8bef085a003c64a85710096006c3b587691f4e1ddc3eb8e510f2e114c27384ed18c2013c7c38cc103860bd41268f1b1a4a004482982891a4501fe02f849701e638341164053802e34cc69a80151a5e003c64a80cb041e014c28e890d1a4634ac0258571085a01fc5f7805f092e03cc116874f0ea21d4c3f487a108a613b463080890cde34e433e8e9703d207ac2e88ce9196e0704094840d1ea501fe0078c95002e34cc69585711a6a0054697801b019601fc69c8dbf0cde318404584ed1e66025608c8ce880ff003c64a8d2b009634d410780cb00a614744868d23002e084c00a8d2f064e01fc31d808b011233a40ee887b18c2206c2768e3280ff34946918327002a34bc34f86bb001e32546998d2b0ae234dc24a86df00fe34b425285850d6a2caa03fc4830caa353a029c0170bc234ca00bc0531a6a005c69680b51a55014e0298d348027003c64a81cb0025014e02980151a5e005c696842f0a1a34ac04a8461013201fc07980f91a4a186c33c407f8132147400a8d2f002e34b4286842f00a634ac03f87990f02003c64a8065010e006c06587b30ed20c640588cb7022e05b405c808901ce1a1c1048d2919d20ffc72d40b98196026428e801500a613fc2a340b1841a390a04cc0151a5e005c696850d085e014c695807f0fea02542308065010e34c407d84e910961ee4329800f192a012c00a8d2f06321b1469c852b0db61a74017863921dd025602980151a5e005c696842f0fbe01fe3d0800f192a012c00a8d2f019601fc698851d0a8e139c03c407f8f4213a403cc45500bb18e4017405388f2005469780171a5a14340328087001e325400d80cb1a56014c28e84a917de34dc0798cb51d16008c32b874f0f4a202418c80e7041208346748cb7038a0752029c0171a5600546978d3109d203ec23c8d2d1a6e12bc0298ce9041201742ce87f70fea39343f5824722f2195c2e88ab880bb008c06586e30dba34944878d3880a7008c00a8d2f1a6213a407d800f192a012c217850d00ca021c00d80cb023207140098c6100ba1efc1e380531a4a34e468b83350cde3ddc31f8d290fa643bc713873d0d3a348c11c830905d901760e281e9023213a4025842f00ca021c3fb87f51c9a1ddc3eb87430f1a2094123814508aa0d8c30e81a50ab64942029c0151a5e1efc15a8d24802f00546978087001e325400d80cb1a56012c21680171a6203ec28284e90b9a11e42538bef1a6e504c891874f0eb218fc3c587e90ff6345c26380ff0f7e1a746748d2508de04640f48ee71d1a132c1668d22802f149c7204015801e325400a801719e6014c63081cb002651bc0298c61002e33cc0078c950396004c695804b002a006c0ba84e704f22fbc85f822a80a7014c27b8d31002e33cc074805d1a5a005c6798015001e32546e2824108f2129c7508ce917de19842e893eb16cd017600b8cf300a613dc69884e7001e3254695801b00fe33a4041811903d2071404a809900f2017404780cb0632039c1078d29065a0ca418f8d391a4a1ab418481fb05d90266007801700fe077a04ac47b0a0e10ac03280fb009620243b58ea31c4a1dcc3e98e4d028a1154169824680ff0a3c03cc05309ee34c400b80e919e5017602984f71a62005c679852301d1014e02e81751a62005c6798015001e325402980791a5a2dac6e290df0ba2129c674866117dd01e603c8bef1f0e017400b800f051e077a03cc1751a6234ac02e85f1002e33cc0078c95096e006ca09874f0fba1e2c34b828f19d204640f481c51b02069202ec01719e605d40924057825632da029cd2b08f211ec6e28d2c802f032c03c8c6100ae34ac047801b019634c400b8bef00be) (q (ReplayFast.packedGroup 6 0x256438693810e3d01ce06389b480e326a45c085b7168501be0008a4c80d70ddc0b040658d9228e2030c0e3019e03841018afd1c91017e32b893a80bb169c55b40578c72014c41c90c104e609a4673870e80a70b64387404f9dc636842c1404b820a2ad201fc06b018100f60cd93248073015409181d902b100ae05687451071009e01a80210509006e534844a802f029c189401586960b2c22b86e705fe1c8437586bf0d821bb4378915b0d4e0c041f1804518f1004e8098fb105d500463388404801f32cc5f5818719dd0026695801708f2003c64a801317de00f400d8371001e32540088d330ae2006c0098bef002a34bc2168017007a11e469b803f1a2e002467980cb0f42386c22984e709da318495181c303ae025478d4011802e11e40078c9500262fbc01e8011001233cc00a8d2f010e006c06584a31a6234dc69580f7282613a4011842d22461d3c3ac863f0fd21fec68b884922f21efc1e3869d0ba2349469c846f1bba14a401c8d351a5217d40af4017802e34ac009849917dd005e0078c9500262fbc01e801b00ee005469780171a5610b40078c9500262fbc01e87510f4201e200bc0171a62004406584e71e49005e00a8d2f1a5610b40098bef003603dc24984e900ba448a009c0171a66004c08e4017802634c400880150036129c87a8d2b11d213ec015897e8027003c059800f192a34cc69585710022129469b84950b0a115c5974011801233cc00881ff033d0046696800919e6032c65b80110b260402008c0130022003c64a8cb7022e00546978d2d085e1434032800919e6021c00b882500961e043f5875d10ae131c2e8869d004e34d42e98ce9009e070c0eb8c610086025c077809b0e82349417a823905924d7c691404f801233cc0fe8479037600746e74027996e004402587810eba1e3402780270386015c0298ce880af070c0048cf3001e325404581d7159a3184692804301de025a029c00919e6080c06589651a46003c64a81171e8e1e42027cd2d002a34bc217850d196e004400b805308cd009e0048cf30406009a025c0151a5e34b465b8011002e10bc2868467001e325408b801b0196457c3f794171a6a33a4694808b0cde014a00bc00f192a045c00a8d2f085e143400d80cb0fbe1f8c3f58dcb098e05c48af87ef282e0e7c69a8ce91a52022c33790112179004e0078c9517de00f40088cb7022e00546978d2d0a1a0024679801b1a5642fc0378d35002634c46dd85d110ae1fb43a98076802700246798203002a34bc286801b282603dc3a78759196a1fa43fd884922f2212c35e85d1157234e2008c0111a62139c0048b5719e5004600a8d2f09d234aa004c009021200240f780151a5e003c64a801b1a56012c0088013002e11e425484a317de34b407980730ea617f200bc013002234ac00480151a5e003c64a806100ae005c63080ed09da45543af875b0eba17cc3c1816f00e24eec02f8d2d196e2fbc28d82050489005e009807f1a5a005c8c290be802f00440078c951a56012c00481ef002a34bc00d80170bfa39343a9804e80af015c00880151a5e34ac216800f192a012c004850f03de006c03f8d2d002e17f40388e4d0ea61fac2628445009f01cc412804f17dd01fe06580d080e3004400a8d2f0012143c0f7808700ca005c3b4406180ae00546978d2b085a00240078c9519d2174c40887950fe2127c276844518c2198487a8bee80af004c00880151a5e34ac216800f192a012c004850f03de021c06585450a9a139c28d8d2d00ca005c3b587690fae1d742299155217e46146304017802603b40798c61230a2fba009cd330c0e0022008c01117de002400980170196013c2c08d2c809f00242f8800f0b0e09242c980571a65005e25284a91a5a161c699401181760c640078c951a56012c00a8d2f0012143c00d801100c211e4039874f00e234b465a8513196e005c0278d371a4a008c05e865680e311e40078c950196128c28d8d331a6e205c0118cb7009e039a030cd2b093234ac00480cb024e006c0078c95009602ec039874f06320054697850f0196116c65a85130ca632dc02780530a3e04f401740538cae34da027c0151a5e08145ea8106802702ec695801317de013c24c8628809f003c64a8d2b0096005469780090a1e006c23c80730e9e1f7479e8d2d094605aa009c009002612a40b54013802632dc0078c950582004c65b80171a4a013c69183270c3634e2027c013196e005c69283191a56002400a8d2f001e325400d808d0c3634e41968d290416391c696804f049634cc8c28c6109da34dc8aa8fa10905013e0078c950386072ca158c60802f032c18f831b064234a46918d39011a3bb2009c0c3063200546978d2b085a003c64a804b0012143c0f780870036045c9dd87470f021fac0088bef0526318400b80131a49005e0278239002a34bc15a8d17047a348c184905305da139c34e84c68027002406583211a72147c303854d095234ca008cdcb0eaa01c2004cd2b1a6a005c00a8d2f0012141469885111a720044699800f192a004c5f7803d03261d543ce87510f421d3c73180c50a06032c2b8842d08a6139c27684bb09723184330808919d208244b280e7017a348c13b8d25038640649518d16802734d400b80151a5e00242868d2d0a0a34c40088d33001e32542528d2b0ae2004c1068f270066) (ReplayFast.packedGroup 6 0x268c14685c9033a154c30b87111db604140348191929e08c40ae91d682f718e400080770d3a06440c9810502f604c412b8577032b04d40154193800201dc150802907ae25ba0c8c001129e055c44c8159039a04c499985ee831f4ee40ce418d8aee399a0acc15d0462055c0ac418b813616120c3c98d135e01cc0c2c185132d01ce4da89a301363ffc0394185a362268a0c0c5490f0901d632886491ea22a4c8b9809500e9021e26783a10d610206040808588ae020e0938724810323640428853010602040e7821b108502160428925010639e448b4085810a22840c388bb22820fdc46c8df7108502160c2818110c6021c042818b127a3eb48f4892c8317469c45d835f241a1c8c4968925181624243899005070e15442aa81350b0623fa0c0c083010a060417a80291dea4ab412b8fbd125906267f382e106fe0fc420a80b8830f469c0c2c001110506067dc88ba82ff1c042b285610ac605b41358207006d05f627c85010152058a0bdc38b1cce25cc09f8ad882ef27641108af882eb02b4250912a82e317bc1188d0b0b7e055a0b7c6bb079505b601a863502d90586046816082db0b7c0b0416b806e2a049f44167948a07820b1c08f0785058635988a90d6d057e733807682b32264644415799ca23ca04cc69101310526589921913e5051e0148899213505162c2857d220a0b3a028c58500a20f7a06ec4ad01b904f62d28904826301dc6ea8104825f19dc785412b8622476415f4127851a166c22b800114f64e02092d34f0c19048609a81170002006c09f811d024a04840938185025e0674340812b174104be08b81350002006c09f8121024a049c0c2811d17523fcc9128bb6824f04740938ba1022e16a4095cff3244a2eba093c11d033a1a045d48711022e2ea47f98bb70b5217cc6c18df50baa13c2092c9850d1a3f4c5a64121822e000400d813f023a04d40c7812102861c2a090c585000e3fcc02b411d970a2e2ca05411782f626c44d581158d1a067206cc0d9141e15aa089ce6f038a3752088c1af05de30344ff81098e5e1aca024c049117201641ef410781362bba082c9731fa625c2080c6bd215e485c70b86e50aa6156c24490f08133026401789870ca2095c31e81431dea258a07fd2a122e103f67f8871481f718c40d840638d16018a07bc269053903d64af8a7480071b4400140f38dfa08da078d38f02ad03be17e921881d70854074c2c71af5038657b834b1415034688e84470c2a0942067cb9d0719032e8588076818f15847f990c90bf6076465340c59c2e1b9427486408183097c96340bb9b2a491a05ac873084e2c4a012c02513c5010656f897302d229e201dc03b008231c2059c5ff0a4a3f32058c89514e9015e058809b00ae089c585405781622edc2cd80b50162015c04d80b30002299c50f80bb124e399c1c28ef507162b8c1ae8ab5026a00a452b932d1a7a0e9c11a839d032902ee12b825f0ca22eba059c00114ce287c4f4813b03a60004533931d1615015e0588bb70002299c5cc809b0b3615b405a8b0b017602cc02b89e9090a04ec95b926680af139c5cc8927000211e40e191e9225602b44688baf095210a402b87cf266238fc55a83d302d230fc66183b917b102ce5338b9901362b8c1b087b5156a030c8f4912b277e0e9c4688baf0a82030412b91b90165030605688392466484205dc00114ce2c2c49380bb15c60d843da8ab5086e0304061d09713d103061038b411ba902ee605838d080e095c8dc920d175d02d68508b62816302ec05a80010136166c309860f0a5a17cc5d48a65214202c48958b60817702d42cd860f0be62ea450e915b160d02d6000809b016a089c52040b58136166c11380b519ca2c4c58385f3095642a457c40b58136089c672859b0176030405a8b06818300a412b8fbd1fba2c3205dc0bb04ae399c56240bb8ca22c345039093158902e605f81308167096420340578356015a058c0b3027637fc0e6909d0162066c9989225156102ce91289e28163489456f405d80ba2802039c69d135201cc6c1409b813602c44c689b70b3602ec85440b1813a026c42280b10c5626ba058c09d0162000403b809b1346166c31c80b3135212ac2bb80b5871604d449940b380fe02d401480b2816b18049df912b015a178c72a81e0816701dc4b983610ac218e42bb92fa8163027404d80b312e6467405840b3813602cc4da809d038626dc2cd80b9096e03044d480b50131030605d809b1b02268a05cc09b1f9a02c2059c0bb0136268c2cd869d016612dc7e689a900e6156c3e040b3817202ec04d89b70b3602ca05cc09d013626dc8618391000201dc34e80b9218e0fdc4d78fad12fa03044b9864b0b45030604e809b1346467401484ab135102e686180b9072102ee04d89b70b3602740e185f1134617cc4d4800100ee46744b980b5136a3f3425b91810336430c737839107ee02e68638717135e068439d40b59f9a12dc8c0819b0ac21a747f0898d21423ee42c18e6f1f6604d419280ed1dfe0e2a059d0a9131902c64d480af8136268c2ad85f30b36175c30684b70a5a13e42ab409d813626dc4d1859b013a26a42ad85f321521f044c6409d8136166c7f981350ac2253c436897c8137166c36c4099800201de03b8960812b15842f48ff325da495a03fd0c90ac23fcc01c8ca680f322bc7d7407788ae))))) (q (q (q (ReplayFast.packedGroup 6 0x62c5c0406980b6095c585920d175e01ac571813501860b1c076831704b609845b186ab1f720ff408c810500d227a2082c081012224840e181a50f1e1d0c29b844309e903b61a28d87156a4a744f4802b16c61a84340817a818748345d79401033a1a041878315068a1a8494e8b63015a27a2035d20d175e0b846059171265a0e341ab816d054a302c0ce8681071a2d8c17089270d8e2e0402b814504e1016e733806b05c22b8a004cb43002a0484004805b00d7399c77a8ae3265a2ad202dcbb523d22ebc493805b170231348f58b6313d2399c1c28ae306ba0b6452b870e80b7015c493806b00b62bbc16e931a80d72c2c4f4838b00d304ec034400981022ed40908b4323d22ebc30c8b0b1242249c17a826104b6030c1638b8f271a1a9c35d819d0e2e04145b184bd01da2e0402b8b99022627a409b87410f5243ec004829f23b22ad41ea835f2136046c91640098e2e19dc0048701023e04d46ea85ef15c61044035411f80ae15fa089c05b15de1f44127867681db020436086bf10b6113436e86df239613d42108427027207b40768e24820b2ed430c8257020a16d4056827d0c7e03a409a91cb1701041638b89e9020a2e0491c920115c62ad4208829f00d5041602b81050b0903a602b82e324cd030e0908b4323d22ebc12b8bb5161603a45718361070e044c55a80c3033a1a0435e929b0dcd030e09a8ae306c2249c0df8069018604fc5c08057040e0eb2089c361070e04d41fc907110f2084c089819b03be27a2074c081176a04848f48baf04b6098430c8b0b05ea0f549968ab506be426c07481650d463eb435f86c11cee1edc3dd8e5f21f604a437783ab075e100408f82230fc904a630c812882cb2ed484d835f23d22ebc12d82610c320bd408d8129a45a2e6208dc081033a1c5c58589210dde046c21887430e821edc3f687a902522e3c35d86bf0d8243ec26283ab07ee100439d8e250be208a41314129848639dc19283aa81d31a0488f86bd218642bc372856f21e1005600a812901d22c2c7a88a1f00524c9c4f440e9943e2c2c00a8121175e4c3c50f825f01d24cb20afc44900d104a600a812102ca16fc38c943b06ee1044998815f0ca20ecc094938a82bf4c64584834b0892269200ac121002a057c50f8baf15c62c2c12f834b1dea31dc8dc8ab5030b2ed40bdd3ed03390056090815f02ca4c64584891915c2115c8b78bab195e00545d641659fa6285a0afc65104ae057c50f8ae316160d2c63b8f511769057e328825708ae18f2098c941013104860008a6708ae000453381210e1a296a090c0010e42299a082c13507b503de28e8164813325f4034c069136d01ce89a819c80d301a44da800100ee01cc4d780f7013225542bb834b018231dc4a78029020903de0398069030d02660008077024204d404c81051cce095c13e80f68133048409a8001013203de0c58898813301cc4d7800100ee01a44da85af033a03dc09081350c3221141eb85b505a209f44b7809907ee09cc12c8ac8824301cc4d7800100ee01a44da8131213625bc2d7819d022f1c6c14f93f880e747a403940afa186063a039c069136a25541a58073020a4a6463b407392aa0d2c000807725322f4c36a82fe80d301a44d4800100ee01cc0908105136e057c0578fbd04ae0e141ae920d12aa2f4c8068d7a815f06744c68001136e21144d7811723721b1c12b8577132e02bc138817f0af9057e0348073024204144db815f135e4f9c3168b6b1f7a3cd40b98257058e35ec4aa415f8c5a000403b806900e626dc09081050c724f9c5b5817312aa15dc5e986d51af50486090800100ee061403480731cce15dc12b93fd0f9625ba090c00100ee01a4039898d030a26bc6ea81351352067409086c7132e02bc2c2407382be253c039810500d226a4000807702ae22946ff8997026a062a0afc073020a000403b817b015a057c12b8dd51ffa04d429c415f80e60414000815e82f701cc082800100ee06340398185020901ce03989b682b306ac11a407380e601a44d4800102b2265c0bd819112aa02b48608839068a4ac488d4191a06a0fdc1f883ed03361c0c26b8faa82f7000416382e112aa0d2c17f82571f7a15da0acc07302b226bc31391e90c9e255412b834b131e0d2c51f93290429056600080770c7205644aa857706960cbc8dc82c7280206720acc07305c220e41778257000201dc42286f3071101ce0008077129e01cc4cb89b702b206747a889af018246e44aa825715360d220acc159218e26ba0acc9b70002253c03b80c118162552039c94f000201dc03989af257225540a3d1f1070247aa039c0010a5e01da034c00100ee06640828073032e265c146814700d217240c8414780e6065c14689970332041400080770326253c8f886f723fd01ce0ac8073033e000403b815903320414382835d06ee0e1c1c2896f026a226412b8147223206b4393823482b326340cc8105000205ec0cf837f06ee17bc0ac81b3051a156437089b6833f265c0008077051a17240c88199020a000403b82a1124624ac4b7417b833204140bd89af0c4e00044228561182e06845408acb01364bc40cf41a19a7a31ac1a8419f800201dc38c909b12dd06660bd89af000201dc94c8e66830b0004317807682f705ec4c68197030905ee0bd819781363ffa0bdc00100ee265c0bd89b51486) (ReplayFast.packedGroup 6 0x160a0c4c50109fe12a49394139803e008431b4115a71e08440c783d122ea0bbc40e813880bf1cb402f40eb8d1200ba068c29f12b50026042800880e31d740754009801204545d78bb70d1e01c45b1844721a603445da4115822a09d40c58bb7022a4ee40ce82750d7a3364163830f068a1b9c3448008822b00045338a1f022a2b8c5db81890c5e2ed208ac1150052287c5db8b0b00e200545b141858a8250a2038c115001211e40388185176e14f40c88a1f23d22ebc34786eb068a3ff4860827304fe4c4a0c8c009022a2edc29e8b0b00e20d2c7fd8baf147e4d9a0c2cbb70002299c5718009022a06445d7868f032e287c585871d156a066412b91b9190e06120ccc1951ba9065e0048191175e1a3c00083e114cd06460388009022a47a451f8a1f26ce2c2a038c00114ce02645c0813f001211e403891cc807b0ea401e8876831b4d34802418b9f7a2ed203cc3ed07e20d740cd8079070904560c6818b0b7e2c2c5db8009022a477a0c6c9e7138e002429e9353128d062e0418bb701062c2c004853d13d2088430981158b4a2e62076c681022903862b88dd4818b043c53f40bb89da2d92057c0ad286101ce14188d080df0ddc20880ec80d31864062402f810a01bc017866900d202ec9068b5300e6337c0574073a8722cbc0c5862880d319a457b8a0b153a282c33480e10322095c7de8b5300d2062456940698cd2282c05d80e1031a04d40c882571f7a2d4c03489d72232337c8618072832319a457b8e67206a0bfc36a8ad2831b0e2c2c6806913ae095c05d8b2121360e1c54786f705424cc45a1819b1b363ef45a940bb8cd201a44eb8af711da02ec569802f23d2282c070915b0426063409a909b07162a3c12b8666831b07940ef9119012206bc18282570c8d02ee01788cd033a06345a98e6704ae02ea0c7c64f04f609b44ef8b32831b00bc8f48a0b288e19a205dcfbd005d01a6034866915a6061c547818d141610e49968b53058e02ec9c6819c817719a40e18ad3005e061c547818d14164cc42088719265a10e45a980bb05ba0b1c1bb88ed203614ec59781410da502ee35d86bd0e76067431280ba831b2bdc99386688313399c12b944700e5061e84e80988227187c0894143a41e00043d88085028505ee24382848147028c90381e0827302fc09bc6ad06c904c61be8c04823b496c1e6410b9b6217bc162400d8146058c15284fd001a042c15f40b985c2047418a89c306b209cc05c85b1011e062205cc2e1023a0c5413989c306b2022c05c411d811202840538189017306bc0d580b88203496c9d640f98c4e0ddc52b943b0002199c04380e70146481c88d404b80960a347da404b8df604dc0bd80f9030e012c080811d02621bec09c8649174104e638b8a2f033904c63248bbe823b0404098804b02f603e40c381370e2e0674384811d23de2e9a08ec717033a1a0430b835f0e1220d421f8553143a47c42da89e2820304c409b804b06be05ec07c81870e2e067437d8b7b172219245c3811d237209840804131972604dc098804b82f603e42e88137051a1c64552804b0e2e067430f87191562154c384818f027103e609b871901f22a940c68a96831f333476d8a78831b1c640c68ab70df6193412b8f070131063638c91b1156103e60c6813706be063c0c58b8716ba0a3438b819d026e50245c985370c2e23ec38482870d8a1b0c80290a12152190c88f86a10abe15742fc804d04b603e404041658df61bfc0b2418f8e2e067437d818f16ba2e4c29b819117221af48f18a15264204120c8c1b9026d063e0bd818d026e0a347a8855306be1c5c0ce86fb215e193412b8a8d13e233347338ae8831b04dc1af8717033a0a3437d8b7b16c206342268ba1031e15bc3268257245506367c5809882f704dc38b819d051a1c6496e817b031a2dec558835f0ae6063e5b0844d17423d448578ba6831b05ec146818d17022d742f990a9172505ee09b8717033a1c640c7817b0326064496e92c91561064638b819d031e05ec0c9828d0e32064455a85f309b22a920c9c6170c3e2efa0c8c13725ba0d7c38486f8831f4b7409b8717033a1c6438486fb031e2a941af8649200a2e1a0c7d2dd026e1c5c0ce87190e1206345588835174247a402d8b06831b04dc0c5d10b013104de38b819d0002299452c80f502f629b48d88a51026e27dc21f87b1030e145c53341878df61bf489687331fc105b62f9903d0d52033209bc717033a00045328a6d110a1c6451c870902da16bc8dc87b104ae04da0bdc6fb0c9105b651e83670aa640120b2cfbb0e6a3efa0a1cba7099a401a025c04b157d04e65588a8d137d04de37d86ff22e20b8441b89e5148d04a65d48a1d23da2e82093cbc116fa400a090c0570b91047e572825f1479046e29281198002097427240ef81de0e2a089c7110475041657f808316fd03b651693f48107050c041408181023892064c081019103ae04087688187020471b40c1979a0262035c231043d01a66ea813b0131016e02d8f511741016e5d48a1d22b6084c1a580c104be278c1c58305026a02440f240158a6e4c847de86bb04ae03aa004c009176e3f4c5cb4009802a47a4004805b1fa62e5202dc127233100265a180150242002402d825700d62b8c1b08387161648345d7805b04ae01ac571813501860b1c076831700d202b44f4813b0282)) (q (ReplayFast.packedGroup 6 0x2202acb5b1595014e0d9839880a306ac02990c0809f179c0044041a302002201ec34717a100ee10d813b0cb100e604c800114da00ec4f6813b0082026401d8039000229b44f6813b007a2c3201cc099000229b401d803880931c64037403b8076002404c8b0d044e38045d04047833605aa01dc03b15ca0124023403b961a06cc01d805107ee013c48392490919013e0288415082624bc01d82a1156e00040278a6c80a324bc01d82a1156e06cc0008a6d12a60fc438288c71fbe06b4027c5ff01ce02844958fee809315842c1813502aa37545364047935e2e1c0008fdb14d901066ea8ae4807700a405c8a21161a2f041a58449135d00667e98019214100d67338dd504ae0652009c085160d003e04185bf0002004c090800f0132020c02780510bde01aa016c9bb147a4f2c532400f810616fc00780590b09003e0238055005a00d400782df076a20e2007c083008e055409a804f001e004c004804900762a4c04c85ef195e01040ce8ccb0b52017a02cc01300ad011e5498046808302640208dd5147228dc53240478106004c0078055006a055446885bf008e15f437e805900c2076c0ec8099009e002427c85ef043e129463d888b0036018c0ce81290112064c0b4835f193a3b5c66340618232370c08d80e501c6106a02cc0350026499a02ac01301064e3c02384688093004c04180478b7e0482007c013001e011c1d3938f0b0634f438085650092130402a80ad00520dcc397839480ab4e3c0f2926706e60ba420c4049874e02a491a815903c5011e007938f002605340a9804708d20b3c01b8049015a00a426983d1181a29da024c00f0026011c0a9814d010613fc0b185bf01d1011e0a9938f006a011c93382e9022204c2023c0ad03b204c4014403b810616fa007c0830b7e003c0008047010602647a8803a808f003c00080130106026401d80570091003e04c8083009e000400981210b0a0f7c0288059001d00ee5368039956e2e840d189ec801f16fc2f781570462340c02a800e802700ec01c80130ac23fcc8448475029a130c52740398076020c2df8fff013600047f981350ac242240098475029a293c1ae8387147a28e453287b51481004e04185bf1ffe026c000859b00263fcc2f781570462328c0238039230217c47028c4a80ab18fc0b8403b807647a454980550f4e021a02ac03b152647a47f99089000201d404185bf0a0206047ff80830bde055c023403b80fe020c2df8fff0ac2015401d84ff286214042f78061008e055c3e781b3015d01860308e548077020c2df819d00023fcc09a80890076426c00d403b9ffe026c04180010b7e067402a805f011205a4009856d09ce11e403e84b709f612a42518c4519aa334c5ef803b0129022602e8ac123722ada03ec08300fe00042df819d024e430c3d88bbf23da289202fc12914c901562b0807f00023fcc01c85ed1d4213448c086010112015404185bf033a42240ad807d072e027c0a680370bde0a5402f409f800200e48c080550e522bca03fc00100fd02262b08ff309ee17b40008038810f3fcc02a85611ffe422458f809f024612bc27b85ec80e70ddc01480ad0e320a8403940838106021c000808900fe015a043c0010112034403f938f030a0e9c04c8f510afa161423486fd0e02021c09a8297086e036c296835b01e20674099916121fe07fc10681e10e76024427b86bb0d6e0b1c06a801b1236467c5e08fc51619035600080d481e30a5c004800101f6129407882be81b702240c293ed05c631f2068c089000201fc090800101a212140288f0a81ab1b9409340d1a7da0222052ca650276278a04fc4a32831011e681856d09ce11e42808c530952128c0238be11a0a025606a80da8113034404f8157025e02540008088812b00047f9867f014a04ac04a82f282570294280854303120e947f98719271e18047428397148e0a6c20b812b1b5e0f3a052d1e91fe61c649c7800100720154052918116be2bcc3008e85053e501420b8396825f000406884850012499c0488145025d0346068814911a24e3c0688149128a002438c8001013e02640a881210afa16142348701026a0a5c12a80f184ae0e2c078414982420b8a068c719074e4e3c7ff8ff30ac211d40d68179072e0a6c20b83cf0e060de4542934709a2128c15940af874e4e3c056912b01d215042b080af035a0ed4908409f813e034489593bf24e60a8409040d180020ddc04f91e9028a1c642088ff31596034432f4145890a499c055812107bd027e04f8009000200a42429267012204be0ab8099025e05148ad8303029105166a48a1c825f380458340f194ca3b4c520409f800200a40ab8089811227dc07a8a41264e26ea044cfff1fe604d42cd8561013e0224589931d0291027e503886d13710226220915b161a47cc328408782f2000437e87050af615842b18565010e027c03d8051028a23441e48f7507ea19ac0148de5055602240118d5918de052a04fc57b0ac6027c38086fd1e160a7c097938f07b9027e03e85430969021e38086fd0002021c04f83a722f9021e2bd870102f2000404383df00aa03c4072829b22c22434a1340878e023fd404382cf01ce0a5c172942722c1051638287010dfa05e400082b700f601f415c82b100a245847fe8145010e3fd4486814e828b00a4709938f028905e677881790aca) (q (ReplayFast.packedGroup 6 0xb4004855100ea04940c1939f00ed00b6022802c807b139c022812901ea02740cd82f502fe04ac8ee82211f5e010c0d8929d007a0ff41a68ea50a6218442fb815a805f11ec01741e78a7a00ba0f0c5ad005d077e22e802e83b71a3c01740098bd200220e4c5eb001106ce2f6800883431354004416d89b60022096c4dd001103de2ff800881e706cc00440df8ace0022028c08b00a1033e00785ba819b022c07b40ab86f604b202bcff50729015638080f2808f02648e28fd8808b015402281c900ae027409581810306470c90a852d0be24d1c9458501012202ac0238fae80af015402281c9024a3fc409a815b03060332022c009008a049402a815b030617cc0b6809d0c1a14b45e4929e808b015402280f480ab015c03f814b00aa002425f80619b06056a02ac0cf23d200e40a580f500aa065c407405580c2037c35d814b01ea015c2b081a100aa50e20d0c12b013a496498f40558ac21c5c8488055233a2a6444440df80ae01fc8f480391c2e033e07a814b0a6e015c03f84b7097e0024067818302564c7c04e91ab0be2056c8358098819f052c02b807f097e002425b80f514263f34063c09d0be204ac034c22101bd018607a814b00ae01fc8f48039033a006c034405780c2015c35d8c0b241a01be0a580f500360ef2030c0f5181606748f4838d173a00e202bc0f500c2302c0ce88f91f7e00e438080cf01ea052c90b8685032e00bc02b857c808b003c037403f8342011407a81db0012031c0c1803f0a9e223400d852d0e0222d437241db81ea076c037c06f005d076e00781250aaa056c0c18b1a8343011417a8cae80df14f432d815a808b076c07a807f0d821afc17a81a10252139c0bf812b06960bfc1808045206a4c9c8ad83fd045201ba0edc2f5034201fc07a812b171e00e41a586a50c2a27e20ebd1350339075629b814a836f17342344173a18e0672081c1832151030e09793210d761a7435e819d01862cc4081882d05da4cb2061c12f26421af40ce86c10d7e1a7435d834b02e60e7c416932d22b64d7c6f182170452030c6934173825e040e04492ad1dea01ae955803880d31af4034406185c201848b883bf1f3e040c391806b072602fc209832b01cd01ae20a806a80c305940db8ff502e6018426e838e836f0b8438186331a320fcc0db889a80f30e0c0c382211be6109c1fb834500f20b1c170807f271a06749dc8039171e012c34a41cfa3d200e20bbc1770289072e84d814e82ef04e490f910107ee05da0e4c00f287107060978221022106fe2ad815a837b0d841af80e88377027c84d80d481833d4c06041b586fe0f120bbc177084605120d8c423025506b60a88fdb029502168ce80088073021401c402d810a00b2052c0850149047e042811e8353021448d405b810a016a060c0850181019604280648133021404c4177810a05da02ec08500b900960428024816302140584057810a015a0abc08502ad02d604280b4834f021425841a5810a1b220d1c08509650676042819c83430214971419f810a2df205bc085016d0666042821c832f02148b44195810a0e8a0c9c085177906460428872831f021444c418b810a22020c4c085067d061e042886a830b02143104181810a22120bfc08510fd05e6042891282e302145bd4163810a2ea20b0c0851561057e0428ade82b702145324159810a2b120aac085162505460428b5c829f021454b414d810a28320a5c08514a105260428b60828b021457c4143810a2dc209cc08513b104ce04289f2825f02144dc412b810a2902094c0851479049e0428a38824b021452c4123810a29f2090c0851549046e0428a14823302145134111810a281a07ec08515a903ee0428a0281e3021457540e9810a29e2072c08515b1038e04288bc81b7021445b40d5810a2802068c085158102ce04289ce815f02144e040a9810a287204fc08513ed027604289ba812f02144f14089810a26fa043c08513b9020e0428b9280ff02145888083010e0ddc20883ef12ae02140448087000201fc4f8809702862e9c041841106ee0fb416e83ef178e088438c893f013a003c5b7853710ea00240db8acb02722c0a04ec085178e01fc4f88ba7005e14f42d291c2810f021455f807f13e200040c387b08107021400087b115d20d8403f89f102862e9c1c3813502764f2c004809d1fed01fe042807f144a2c4400087b101062ba41b0838504be025c01c407f810a2c4400087b101062ba41b0838500fe095c5c88097033200e40438b6e80ff02145d38bc7162200043d8808315d20d8403f8385070e0fdc2128257026a1c640cc8b6f0a6e04942f885f30e7600240598bec8107020c042893f036600a404f87cf091a0784402816b120e028417886010e624ecc073409f810a0a845e38ba70366084c04f8ff301fa21748508b6e813f021455f81351dd2401c5c891810c021cb404c8aa90bde3db45bb4087a3622e9a041c085001200a45e380010f622c440438abf06be0f5c1c38b6f026a02540414097a3d2022204ac19b03c6077c04882131f66174c06f4089810a28945e3834b02bd021e04282a100124cc40cd80839cf22e9a03fc08515d22f1c81a86ab144901f691e800880eb1584004407186ee1c1a037c071012d01ae0da83f080c71c1c4f28173269201860b982e10bc9017e2b085630e0205840bf40599fe6) (ReplayFast.packedGroup 6 0x56a02bc19d000200e4037837501aa01740688d7b0245014e246874d1b6217bc15d401d809a012c001800900520ba4463808d1f3a1abc39d841507ca438400e84cf0146039a00ec067017a04046e34003809a012c004802928021dd425b8053030a175c2f8800312ea0f94870400380120134029818500521dd425b8f3f2802012c03885dd03360ba4367862d00062a0402b8a570239000e00e80030bae17742f8819b12ea1234062817c80e317640334053801200a4038940105d2231c3ba8f3f009a005c07981a1025a172c05b803700f6042c246403786e600dc398807c809b005c004802900020134a0087751ea212dc004802900a6018401c82c70102097c197808506963bd40684085a55a048a040c009096e00a40298d83015101360048029002e0674026808101aa0d7c38981b9031a00e2040c04d001200a400b80810072022c04280d1024600540a7408b801e0452042c04d002e020401c8009043102060ce80090052014c12f80738c2e46e40688b4f02c5014e9b780f300ea06cc0988fd5025a2aca026c0010256005c0938009013e00a40ad80530e621cbc042855b0be6006c1298fe280370674389800101ea0d2c0bf80390036401490b91b90bae109c514836b06d210b402685110452085c362808080a70024014800126de005c0ad805302620fbc3828fd500e200e40bd931302b6049c007810701ae17bc0b4887c80e300247a8802880a7066c73c80f2802f00240148001266210440cd80f300a6005c02ace7902b5014e3ba828f12e9005e99880f3001200a499682e92876005c0d7871906ee0e6c163819b08220a2c22882b1055215e47de8fd50aa201542ee86bb00e204640c481a90dc9005e00480291ea24cc40cd80f30e3200242088377002e48ec6f48551000200a402985dd0d7625d499682c700de01c473c80a880e300e40ce831d233e02ec7a74053a8760ddc52b80bf026e4cb200bc00100124cc4079932d118e0b1c0cd80290be21cb400b80f9007240f408d810501064cdc09240178002104438c8055207a01c408d8083024a189c316803901da0f82004c009002e4cb416e82c7266203cc0cd943b0172028435d923b0be2034c02980a703b21302029d1e90172002438c83772662066c079932d058e005c05086bb247617c406982dd035e295ca1d84110d3a014c01090e11ed22bbc15184c10566126c9b885b305160aa418b4053801250ec208932d05ba2b2499881af113600249988017265a0b1c05086bb247603cc05c819b0be2034c0a98539062d005e00480b90d3a01ca004c017001202b43958053011606bc1f483e703d5014e00487cf002e1054209805326de481c0734053801243ac3e74009802e1cc405c869d000201148f4805300a203cc00481b100fa037c047816b09c202f6875848c80a300e430c805102c605240b8844d26d1014e00b83f723d200e405c86190002011417a83d5010a0304028801302c605e40b0814908420d3477a84bf0846385c11e82170d7e2652028c55b26c248b40a74017a6ea005c16382d900a20c1c1848053019a033c05e40d3a07a4ea40a840cf8172000402291e90072030407980f702cd033600b82c705b20144183830900a647a405c8001008a1bfc1f780cd01e502f605e873a80a74dd48f4803901721a7400080cf0096014c9fb873a80a7034c3e7805303c9034e086874a80a3005c06c8ffd032a0b649ba8051021e1d2c10180d31ee5043e087912a80a33ff405682dd26ea1f3c51d83eb00a22b2413f82832626012a087cffd015a0b649ba810f035601440ba41ab80020fbc0f186ff06fe1cec567881d001e40b20cac2d926ea03cc3e78487240e1d2c0f440d9802e0b1c05c8001008a47a401c80cd01e60fbc38281d0819b00e416380c18c323eb425f814f11fa052205ed1e9007202e430c888f002d02868f48039171e02e200bd37523d200e405c81b507e20fb49c2819b035603cc37f80bd21820c3c00b831304ae02843fe81d901821cec1ee819d207613040ca80ed200503062f8872d01820d0c07380d903dd030615482ab018102f61f686ff07e206ac9c281b526ea02f41568331054e0abc52382a510720c5436b80a70ffa0764060873a817b0fb438186ff07e203cc0d5937523d200e405c8357148e0d64066873b07ba149405e819d253e06fc2d78142819b066c2f880cd0a4615ac94f81ef833a06fc6fa8148817302e403f41eb90720a0c44d41e980fa002406f816a83a32ecc0d941bf897e074435e80b0836303cc0e44197897e01fa09dc0d50126053a081d09b01a1032e0a5813b0271031e30c864521a6076c0cf40b19b06058a04ec345016901de0ad812501960272016c02d013e0274110915b01e900b604e80f5007a052c09580b1263e00b408180770336002203bc12b01ea00f40a5809d008a04a403b80b1263e00b408188791f5e049c04887191be64a7402783f7068a04b439d897b062502c607a803d018e052a03bc09d01ea00f40a587b1016206c40cb8077008506c60228129037e2a420cbc09d01ea04ac01e814b263e166c9dc80390206013c25b880f0afa065a081c075030502c63d880f5007a052c0ce938d01620b1c29b83bd0dd22d4400d407780ea17c492c90a8808703d42f88102807b0274095815b007a17c490a8183001e04f201ec03d013a)))) (q (q (ReplayFast.packedGroup 6 0x24cc2cd89cd00be15fa002c01f000200240018037000a046409980b502aa062c0774005803e00140008009000600dc0138029002a01fc01280230e32104495480ed0072189c05583b2802b001400f80090d3a24a400a801a8053007c0028003004e1a841de83450d7608c40ab8084804b01ac0144005803e000c0ab8025001200040028027013216a401b90a100c900a603c81bb0716426c026805c802b002400f8003006e009c00a80a90382035484d813500dd005600a801f000600dc014812300f6426a014c01f000600dc013853700124c9c0614027803e000c0048143029a011409c40258012007c02485ee80370004004801f000600dc013801b0066048a00dc01f0006000401b80092136068c0d381870a6e01c40614015805200940048031025e04e404b90a500fe01040598015003501065e487748063000c00f4029804a007c0018132804b00240e18025006e014c020802906960514009803110ea39e401c81c5229500a6088814d005202a2020c0410311014e004814300ca065c05840418a6e0d2c0a240258012070c05a80250a6e01140c440258386002405a8041004a21d40e38e788083070c00480370dd21aec020814d008b4c9c0a240418002070c27984b7097e01fc0028fe310ea00e418681c0806f00040294031809a065c9914021a216026200fc0fd001203ec000812901e214dc00f81bd01d20e1412b811f037201fc0eb86bd271a0bdc374401f81e214dc06d839f02b240d4990915b065a07b420582290f9a03242888d1302be168402d80948033088405740098042002407e807f01e214dc00c819d119603b40e7401980fe03c429b80e30e2e4ee401c801f003200c200fc619003d00c60ac844d013a039200fc4f50c8a024412b831705e60d1400f8031053205bc3744019897e360c0af400980120004022807f003200dc0209331265a066c16386d3022e067435e813303220732020c001008a040c0398001008a002403c807d2136053c85291dd00d2066c2f8804080fb0004022909b024500de004806b006d01ee09a805880df14dc850887500f901ae000809902ae062c8a180a4806f0024000803680a304f430940378196026200cc009000201fc00c818f265a0b1c998819b082200240008045009605dc1c3807b0da61bd48e586bb0d4e13b4274873b1f8600da00cc0090002011403f8051004e006425b806b00dd01e684d808880d700240008045034601e40d2880f2186021c77a844d00d6067200cc0090002011404081a300f2069429b80371dea095c027804506be00240438551215e025c005819d236244d400c408180020114037c06f200e01ce84d816080df426c090405180020114004807f00a212fc0378177004d0146000804500a200e49a18073251a1a8a039c0090002011486380810d7a0672028c6391f5a0b1c9968050804f01bc0e54021811e02840108003000201146058027007201cc076808c80e7000c0008045026605540a380828043000c0008045181606740b2843904e2095c03980210071028604780fd01e2057c00bc017076d024e2268c1b101e1e7c0ce408fa41a00e404780fd02b203c404e809301c9027603a80958afa166c478809a812746c40af408f8072000400180450872302c04680ed013a03fc068408d800210e402280390ce2095c8b88271068a0274046909b0d42053a046c6a100dd022e11881571a0d02166858d0d0dbe33fa040c0d10346426a03ec07525dd01ee04391dd020901c61c1909b264e061a037c151028204e2036c1e70231019e0f380f4807f097c01f406582860e0c08c8f510072097c73380f1000604cc0c880930316074a031d0930231016e2a8905f00e9015e01f809e805b027c1ea803e801b0494273804b008603d4006802d00fa060c941803900ae027c81a86992641015e0c0828080ab03d4092855500ae04d404a805480af04940c185748037006c01c4053805a04aa026cfbd04ae4c8c03692a4806f17c4005860c80670224032813b243100a62f98068804f0594010c62700c627ec7de401d835a026200dc34b01da1a8200bc5a9013100360ea80f4800b016c0094003801200a40268003000a03cc098800d002e06840b68ea1011e00dc246874d090e2e7c7de85c901b9005e07981b103661cc493f400d81be04b40d94005801201340c280030096005c014801d096e006c382870306fa1ac435b88330d760b1c0108057001a001427f4021801200a400e84b700361c0c35b837f0041006e0048029003a12dc02681850006005c01383ef07ee1cbc0ce80011fc61ac401c8615006601bc03391b900ba0dd400d809e806704440aa91ed0255009e0cd8e7900260024014800100b5007600e8009009a061401485dd03360fc41f98703021100760468009009a061401485d70be217740cd801d00a600cc31986b107660032010c08d0765003635d80210066002401482e9118e0234163804d030a000c0ce8001002e00e402b8027001a02fc52b835d200a1c4c02e91b901a1014e0268009030a17740cd801700063614463808d00e22a04243805280e300040268009030a175c2f885dd03360074001819d002e00a41f783f70e5e3f8c358861500ce048c964812a80cf00e40ce806f2372019c02e92c9013d01be06880f5033e3bd2033c0ed276218246c4405b80b6) (q (ReplayFast.packedGroup 5 0x2c00c801d122a01fa00ec00500020034004800f0072186400e813d0be624cc2da860d026a064c6ea8066803b001400dc009002b003c00a4019801a0024002800f007232bc008807f00324b44036813d1462005400440198326076c031401781e200640f38050801700040068009000a003c01c809903c22454005803d02ae08c42e68d150326076c0c58dd480170024002800f0002004403f815704621734063800b0c7e3452008c0050002015a006c009000a003c0068915001a000400280030012003c01c819d000e10d4008815b02c646e41f08257071a02a2008c099001200140078016801b026400280030012003c000803900fe00340ce8007086a004400bc1df03c244ba008c619000a058c35e85aa801b02640008003001a107c008816102b6029484d40118012003404c80050006003c0f085cd0115003608b85ee8017004473381928013002c000800900ed002e00280030002002c004812880170004004812b024a002c023852d2255002e000802c80130264004813f051a4732004c17101320024010808323d2046c57d81048013026401c910b0b920a340008009031e05740cc8231191d00260028001000603946ea8e67026a095c01f802b0235001600d800d0016002400280170132375409a801d0b520eda00ec53700264d3c7ec4017803600240068001002e056a00dc00b001a0024000800500ea14dc02c857d026a166c04d8fd91baa04aa00ac0752625003600280010296002c0068361029204e41c3813527960162006c001000a002c0a58149013216a49eb893300b1002e00580010039002e00a80090a6e00140068361070e04d400d81711cf20edc9e5887503364cd4005401b800a00347338257002a002429b801f003601fa00fd3a3097e113486181d70071006e317809300710056002800d003604147338257002646c400a401b800a00341b080010036063c1c3401b8012006c2f8828d2151006e0048537000a00341b0801b070e04d400f819b039212dc99c8fb2803f00140068e6704ae012c0048e6f1f720fdc163873b0d764c84374929b0235006e0048537000a00341b0804b070e399c09a82570036066c7378fb907ee0b1c39d86bb26421ba41a2841d061e188c850401b839212dc7d9880f0122038437081dc801b00040a5812b024a006c006855302b5006e00d800100c1006e0008037029612dc02a80010256052c021800d0aa2013a004c001000a050c07a8361070a095c004808302c62734942801580723ef489a807f02260672004c009000203d4002836100f60e1a004c00101ea00141b08387026a050c0b180b1279612fc099807f00ca) (ReplayFast.packedGroup 3 0x456c01d80f4800f00e40048001000a003c005819d000e185c006801903be056c0b180170c82197401786e48033002c0048005001e001c29980190b7a35d200cc009001e173200bc361031900360048005001e002c0038019033a00340af81df0e2200e430b866301e2001435d86bd00fe272c004815f01c6056400781b7002d006601c800b001200140078007001a004400c83e101f5006601c800d0016067400880190e220d8430b8009269a1be200cc16323da02a2005c00d000200e4005801302b6057c0b18019195e02a4238807e8033057c000815b00323754052809880330014000803502b5002e0048005001e))) (q (ReplayFast.packedGroup 2 0x240548007160a166c936400b801a0044001800b0265004600380170022095c89a8fbd033a28ac03f40178012003c00380eb02e500461a583051b1202442968500801b003407d8017013d0036008800d002f0d840038009070e2bd4733400d82be00140788bc90696001c27f809125320c12005c0990436) (q (ReplayFast.packedGroup 1 0x14ec98940018002000c0058145001200340aa800f002635f40f38a30801b000c004800b002a0512005c4e70009000e002801b000a0034001800b025e) (ReplayFast.packedGroup 0 0x48001001e0012000c00700020024002938f04de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37036 : (runProg 6 (evenMask 217) (s37036,get4 s37036 0) p37036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h64 h76 h84 h96 h98 h107 h112 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37036 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z739 71),(R Z5220 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1559,(R Z6858 u98 98),Z1559,Z1559⟩,(R u127 Z2443 127)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4306 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z909,Z5444,Z909,Z909⟩,⟨Z1822,(R Z7058 u28 28),Z1822,Z1822⟩,Z2667⟩,⟨⟨(R u71 Z362 71),(R Z4584 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5619 u96 96) u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z7440,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,(R u121 Z2961 121)⟩,⟨⟨Z547,(R (R Z4840 u76 76) u107 107),Z547,Z547⟩,⟨Z1282,(R Z5766 u124 124),Z1282,Z1282⟩,(R (R Z2186 u98 98) u122 122),Z3424⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3986 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u48 Z774 48),(R Z5301 u124 124),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6891 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2524 57)⟩,⟨⟨Z287,(R Z4363 u124 124),Z287,Z287⟩,⟨Z958,Z5469,Z958,Z958⟩,⟨Z1838,Z7191,Z1838,Z1838⟩,Z2738⟩,⟨⟨(R u65 Z415 65),(R Z4641 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),(R Z5661 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R Z7562 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z618,(R (R (R Z4873 u76 76) u107 107) u120 120),Z618,Z618⟩,⟨Z1352,(R (R Z5805 u107 107) u124 124),Z1352,Z1352⟩,Z2245,Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4042 u76 76) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z821 1),(R (R Z5350 u96 96) u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1717,Z6911,Z1717,Z1717⟩,(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨⟨(R u7 Z309 7),(R Z4428 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5506 u120 120) u124 124),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1885,Z7244,Z1885,Z1885⟩,Z2829⟩,⟨⟨Z459,(R (R Z4722 u120 120) u124 124),Z459,Z459⟩,⟨(R u71 Z1175 71),(R Z5684 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2057,(R Z7663 u98 98),Z2057,Z2057⟩,Z3319⟩,⟨⟨Z651,(R Z4977 u124 124),Z651,Z651⟩,⟨Z1386,(R (R Z5860 u120 120) u124 124),Z1386,Z1386⟩,Z2262,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4246 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,(R Z5386 u107 107),Z884,Z884⟩,⟨Z1788,(R Z6961 u28 28),Z1788,Z1788⟩,Z2633⟩,⟨⟨(R u71 Z330 71),(R Z4478 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1058,Z5560,Z1058,Z1058⟩,⟨Z1920,(R Z7297 u28 28),Z1920,Z1920⟩,Z2888⟩,⟨⟨(R Z492 u76 76),(R (R Z4797 u76 76) u124 124),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u57 Z1242 57),(R (R Z5723 u107 107) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),(R Z7798 u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3376⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5026 u107 107) u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6783 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2334,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3818,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z746 71),(R Z5255 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1578 u63 63),Z6865,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u48 Z2463 48)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4321,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z935,Z5449,Z935,Z935⟩,⟨Z1826,(R Z7072 u28 28),Z1826,Z1826⟩,Z2672⟩,⟨⟨(R u71 Z366 71),(R Z4603 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1105,(R Z5626 u96 96),Z1105,Z1105⟩,⟨(R u7 Z1986 7),(R Z7450 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3018⟩,⟨⟨Z553,(R (R Z4850 u76 76) u107 107),Z553,Z553⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5779,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2196,Z3430⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3994 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u48 Z778 48),Z5315,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1659,Z6895,Z1659,Z1659⟩,(R u121 Z2541 121)⟩,⟨⟨Z291,Z4384,Z291,Z291⟩,⟨(R u84 Z998 84),(R Z5475 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1862,Z7198,Z1862,Z1862⟩,Z2757⟩,⟨⟨(R u65 Z424 65),(R Z4685 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),Z5667,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R Z7588 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨Z625,(R (R Z4881 u76 76) u124 124),Z625,Z625⟩,⟨Z1360,(R (R (R Z5814 u107 107) u120 120) u124 124),Z1360,Z1360⟩,(R u48 Z2249 48),Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4068,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),Z5358,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1725,(R Z6922 u28 28),Z1725,Z1725⟩,(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩,⟨⟨(R u7 Z317 7),(R Z4440 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1030,Z5522,Z1030,Z1030⟩,⟨Z1895,(R Z7252 u28 28),Z1895,Z1895⟩,Z2848⟩,⟨⟨Z464,(R Z4745 u76 76),Z464,Z464⟩,⟨Z1196,(R Z5695 u120 120),Z1196,Z1196⟩,⟨(R Z2079 u120 120),(R (R Z7743 u28 28) u98 98),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3326⟩,⟨⟨Z657,(R Z4985 u96 96),Z657,Z657⟩,⟨Z1390,Z6713,Z1390,Z1390⟩,(R (R (R (R Z2291 u76 76) u107 107) u112 112) u124 124),Z3608⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4258,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z891 84),Z5403,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1792,(R (R Z6993 u28 28) u98 98),Z1792,Z1792⟩,Z2652⟩,⟨⟨Z334,(R Z4506 u124 124),Z334,Z334⟩,⟨Z1067,(R Z5582 u124 124),Z1067,Z1067⟩,⟨Z1925,(R Z7322 u28 28),Z1925,Z1925⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z503,(R Z4807 u76 76),Z503,Z503⟩,⟨(R u57 Z1250 57),(R Z5741 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),(R Z7808 u98 98),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3384⟩,⟨⟨(R u7 Z707 7),(R Z5034 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1487,(R Z6791 u116 116),Z1487,Z1487⟩,(R (R Z2344 u110 110) u125 125),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z754,Z5269,Z754,Z754⟩,⟨(R u127 Z1592 127),(R Z6879 u116 116),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,⟨⟨Z247,Z4330,Z247,Z247⟩,⟨(R Z942 u20 20),Z5454,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1830,Z7079,Z1830,Z1830⟩,Z2680⟩,⟨⟨(R u71 Z370 71),(R (R Z4612 u107 107) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1125 u118 118),(R (R Z5648 u96 96) u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),(R Z7464 u98 98),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3032 57)⟩,⟨⟨Z561,(R Z4860 u76 76),Z561,Z561⟩,⟨Z1322,(R Z5784 u124 124),Z1322,Z1322⟩,Z2206,Z3446⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4010 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),Z5319,(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R u1 Z1677 1),(R Z6899 u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u121 Z2548 121)⟩,⟨⟨Z295,Z4404,Z295,Z295⟩,⟨(R u84 Z1004 84),(R (R Z5479 u107 107) u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1868 u98 98) u116 116),Z7204,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u65 Z431 65),Z4696,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),(R Z5672 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u48 Z2038 48),(R Z7592 u28 28),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨Z632,(R (R Z4895 u76 76) u120 120),Z632,Z632⟩,⟨Z1369,(R Z5830 u124 124),Z1369,Z1369⟩,(R u48 Z2253 48),Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4114 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z854 65),(R Z5371 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1731,Z6934,Z1731,Z1731⟩,(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩,⟨⟨(R u71 Z321 71),(R Z4456 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1041,(R Z5529 u120 120),Z1041,Z1041⟩,⟨Z1902,(R Z7256 u28 28),Z1902,Z1902⟩,Z2863⟩,⟨⟨Z483,(R Z4774 u76 76),Z483,Z483⟩,⟨(R Z1205 u20 20),(R Z5702 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2083,(R Z7753 u28 28),Z2083,Z2083⟩,Z3352⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4993 u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1422 84),Z6745,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2295,Z3613⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4276,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z901 84),(R Z5410 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1814,(R (R Z7014 u98 98) u116 116),Z1814,Z1814⟩,Z2658⟩,⟨⟨(R u7 Z338 7),(R Z4554 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1074,(R (R Z5589 u96 96) u107 107),Z1074,Z1074⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7407,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u57 Z2941 57)⟩,⟨⟨Z517,(R (R Z4817 u76 76) u107 107),Z517,Z517⟩,⟨(R u121 Z1268 121),(R (R Z5750 u120 120) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,Z7823,Z2151,Z2151⟩,Z3390⟩,⟨⟨(R u7 Z716 7),(R Z5052 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6835,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2401,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z769,(R Z5279 u107 107),Z769,Z769⟩,⟨(R u127 Z1598 127),Z6887,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u57 Z2512 57)⟩,⟨⟨Z270,Z4350,Z270,Z270⟩,⟨(R u84 Z947 84),(R Z5464 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1834,Z7158,Z1834,Z1834⟩,(R Z2691 u20 20)⟩,⟨⟨(R u1 Z392 1),Z4625,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1129,Z5655,Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z7508,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R Z4868 u76 76) u107 107),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R Z1338 u122 122),(R (R Z5794 u107 107) u124 124),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R Z2213 u171 171),Z3470⟩⟩,⟨⟨⟨Z35,(R Z4018 u76 76),Z35,Z35⟩,⟨Z811,(R Z5325 u124 124),Z811,Z811⟩,⟨(R u65 Z1703 65),Z6904,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2560⟩,⟨⟨(R u7 Z304 7),(R Z4414 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1013 84),Z5499,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1873,(R Z7225 u116 116),Z1873,Z1873⟩,(R Z2771 u125 125)⟩,⟨⟨Z450,(R Z4704 u124 124),Z450,Z450⟩,⟨(R u71 Z1169 71),(R (R Z5678 u107 107) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u48 Z2045 48),(R Z7596 u28 28),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u127 Z3257 127)⟩,⟨⟨Z646,(R Z4935 u124 124),Z646,Z646⟩,⟨Z1376,(R Z5854 u120 120),Z1376,Z1376⟩,Z2258,Z3522⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4204 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z869,(R Z5380 u124 124),Z869,Z869⟩,⟨Z1738,Z6940,Z1738,Z1738⟩,Z2623⟩,⟨⟨(R u71 Z326 71),(R (R Z4463 u96 96) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1051,(R Z5549 u124 124),Z1051,Z1051⟩,⟨Z1909,Z7287,Z1909,Z1909⟩,(R u127 Z2869 127)⟩,⟨⟨(R Z487 u76 76),(R (R Z4790 u76 76) u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1220 84),Z5713,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2093 57),(R (R Z7764 u28 28) u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3359⟩,⟨⟨Z683,(R Z5010 u124 124),Z683,Z683⟩,⟨Z1461,(R Z6754 u28 28),Z1461,Z1461⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3637⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4296,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z905 84),(R Z5429 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1818,Z7049,Z1818,Z1818⟩,(R Z2662 u116 116)⟩,⟨⟨(R u7 Z342 7),(R Z4580 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1079,(R (R Z5606 u96 96) u124 124),Z1079,Z1079⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z7421 u116 116),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4832 u76 76) u96 96),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u121 Z1276 121),(R (R Z5758 u107 107) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7844 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3417⟩,⟨⟨(R u7 Z723 7),Z5210,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1554,(R Z6845 u28 28),Z1554,Z1554⟩,(R u48 Z2408 48),Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3795,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z740 71),(R Z5233 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1564,(R Z6859 u98 98),Z1564,Z1564⟩,(R (R Z2449 u107 107) u112 112)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4307 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z910,(R Z5445 u107 107),Z910,Z910⟩,⟨Z1823,Z7059,Z1823,Z1823⟩,Z2668⟩,⟨⟨(R u71 Z363 71),(R Z4598 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5621 u96 96) u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1977,(R (R Z7445 u28 28) u98 98),Z1977,Z1977⟩,(R u121 Z2962 121)⟩,⟨⟨Z548,(R Z4843 u76 76),Z548,Z548⟩,⟨Z1288,Z5774,Z1288,Z1288⟩,(R (R (R Z2187 u98 98) u110 110) u122 122),Z3425⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3988 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z775,(R Z5305 u124 124),Z775,Z775⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6892,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2525 57)⟩,⟨⟨Z288,(R Z4364 u124 124),Z288,Z288⟩,⟨Z961,(R Z5470 u120 120),Z961,Z961⟩,⟨Z1849,(R Z7192 u28 28),Z1849,Z1849⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u65 Z418 65),(R Z4642 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),(R Z5663 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z7568 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z620,(R (R (R Z4874 u76 76) u107 107) u124 124),Z620,Z620⟩,⟨Z1353,(R (R Z5808 u107 107) u120 120),Z1353,Z1353⟩,Z2246,Z3491⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4043 u76 76) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z5353,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1718,Z6913,Z1718,Z1718⟩,(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨⟨(R u7 Z312 7),(R Z4430 u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5512 u96 96) u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1888,(R (R Z7249 u28 28) u98 98),Z1888,Z1888⟩,Z2831⟩,⟨⟨Z460,(R (R Z4724 u120 120) u124 124),Z460,Z460⟩,⟨Z1177,(R Z5685 u124 124),Z1177,Z1177⟩,⟨Z2069,(R Z7728 u116 116),Z2069,Z2069⟩,Z3321⟩,⟨⟨Z652,(R Z4979 u96 96),Z652,Z652⟩,⟨Z1387,(R Z5864 u124 124),Z1387,Z1387⟩,Z2266,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4247 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z885 u20 20),(R (R Z5387 u107 107) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1789,Z6976,Z1789,Z1789⟩,(R Z2634 u179 179)⟩,⟨⟨(R u71 Z331 71),(R Z4501 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1060,(R Z5564 u124 124),Z1060,Z1060⟩,⟨Z1921,Z7298,Z1921,Z1921⟩,Z2897⟩,⟨⟨Z493,(R Z4801 u76 76),Z493,Z493⟩,⟨(R u57 Z1244 57),(R Z5730 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2117 121),(R Z7799 u98 98),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3378⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5027 u107 107) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6786,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2336,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3821,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),(R Z5256 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1579 u63 63),(R Z6867 u116 116),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u48 Z2472 48)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4323,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z938 u20 20),Z5450,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1827,Z7073,Z1827,Z1827⟩,Z2674⟩,⟨⟨(R u71 Z367 71),(R (R Z4609 u107 107) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1108,(R (R Z5630 u96 96) u124 124),Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R (R Z7451 u28 28) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z555,(R (R Z4856 u76 76) u120 120),Z555,Z555⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5780 u120 120),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2198,Z3441⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3996 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z779,Z5316,Z779,Z779⟩,⟨(R u1 Z1663 1),Z6896,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2542 121)⟩,⟨⟨Z292,(R Z4386 u107 107),Z292,Z292⟩,⟨(R u84 Z999 84),(R Z5476 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1865 u98 98) u116 116),Z7199,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,Z2758⟩,⟨⟨(R u65 Z427 65),(R Z4686 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),Z5668,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R (R Z7589 u28 28) u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z628,(R Z4889 u76 76),Z628,Z628⟩,⟨(R (R Z1363 u28 28) u155 155),Z5823,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,Z2250,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4100,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),(R Z5360 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,Z6923,Z1726,Z1726⟩,(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨⟨(R u71 Z318 71),(R Z4446 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1032,(R Z5523 u107 107),Z1032,Z1032⟩,⟨Z1897,(R Z7253 u28 28),Z1897,Z1897⟩,(R Z2850 u63 63)⟩,⟨⟨Z472,(R Z4746 u76 76),Z472,Z472⟩,⟨Z1197,(R Z5696 u124 124),Z1197,Z1197⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z7744 u28 28) u98 98),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3327⟩,⟨⟨Z663,(R Z4986 u96 96),Z663,Z663⟩,⟨Z1391,Z6727,Z1391,Z1391⟩,(R (R (R Z2292 u76 76) u107 107) u124 124),Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4260,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z892 84),(R Z5405 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1794,(R Z6995 u28 28),Z1794,Z1794⟩,Z2655⟩,⟨⟨(R u7 Z335 7),(R Z4507 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1070,(R (R Z5584 u120 120) u124 124),Z1070,Z1070⟩,⟨Z1928,(R Z7341 u116 116),Z1928,Z1928⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z509,(R Z4808 u76 76),Z509,Z509⟩,⟨(R u57 Z1251 57),(R Z5744 u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2131 u107 107),(R (R Z7810 u98 98) u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3385⟩,⟨⟨(R u7 Z710 7),(R Z5044 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1490,(R Z6796 u28 28),Z1490,Z1490⟩,(R (R Z2345 u110 110) u125 125),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3825,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,Z5273,Z758,Z758⟩,⟨(R u127 Z1594 127),Z6884,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,⟨⟨Z267,Z4332,Z267,Z267⟩,⟨Z943,(R Z5455 u107 107),Z943,Z943⟩,⟨Z1831,(R Z7080 u116 116),Z1831,Z1831⟩,Z2683⟩,⟨⟨Z386,(R (R Z4613 u107 107) u124 124),Z386,Z386⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5650 u96 96) u120 120) u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),Z7470,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z564,(R Z4862 u76 76),Z564,Z564⟩,⟨Z1328,(R (R Z5786 u120 120) u124 124),Z1328,Z1328⟩,Z2207,Z3447⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4012 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z808 u96 96) u112 112),Z5322,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u65 Z1698 65),Z6900,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2550 121)⟩,⟨⟨Z296,Z4408,Z296,Z296⟩,⟨(R u84 Z1007 84),(R Z5485 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1869 u116 116),(R Z7205 u28 28),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z436,(R Z4701 u124 124),Z436,Z436⟩,⟨(R u71 Z1163 71),(R Z5674 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u48 Z2041 48),(R Z7593 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u127 Z3254 127)⟩,⟨⟨Z635,(R (R Z4896 u76 76) u124 124),Z635,Z635⟩,⟨Z1372,(R Z5832 u120 120),Z1372,Z1372⟩,(R u48 Z2254 48),Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4115 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z856 65),(R Z5373 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1734,(R Z6936 u28 28),Z1734,Z1734⟩,Z2613⟩,⟨⟨(R u71 Z322 71),(R (R Z4458 u96 96) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1044,(R Z5530 u124 124),Z1044,Z1044⟩,⟨Z1903,(R (R Z7270 u98 98) u116 116),Z1903,Z1903⟩,(R u127 Z2865 127)⟩,⟨⟨Z484,(R (R Z4775 u76 76) u107 107),Z484,Z484⟩,⟨Z1206,(R Z5703 u124 124),Z1206,Z1206⟩,⟨(R u57 Z2086 57),(R Z7754 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3353⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4996,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z6746 u116 116),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,Z2310,Z3632⟩⟩,⟨⟨⟨Z163,(R Z4278 u107 107),Z163,Z163⟩,⟨(R u84 Z902 84),(R Z5413 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1815 u107 107),(R Z7032 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2659⟩,⟨⟨(R u7 Z339 7),(R Z4556 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1075,(R Z5592 u96 96),Z1075,Z1075⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7413 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u57 Z2945 57)⟩,⟨⟨Z519,(R (R Z4824 u76 76) u124 124),Z519,Z519⟩,⟨(R u121 Z1270 121),(R Z5755 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7825 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3412⟩,⟨⟨(R u7 Z719 7),(R (R Z5054 u120 120) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z6840 u28 28) u98 98),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u48 Z2402 48),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3898,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z770,(R (R Z5282 u107 107) u120 120),Z770,Z770⟩,⟨(R Z1600 u96 96),Z6888,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u57 Z2515 57)⟩,⟨⟨Z272,(R Z4359 u120 120),Z272,Z272⟩,⟨(R u84 Z948 84),Z5465,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1835,(R Z7168 u116 116),Z1835,Z1835⟩,(R Z2692 u20 20)⟩,⟨⟨(R u1 Z396 1),Z4628,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1132 7),Z5657,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z7518,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z599,(R (R Z4870 u76 76) u107 107),Z599,Z599⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5802 u107 107),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2242,Z3471⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4028 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),(R Z5331 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z6905,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2563⟩,⟨⟨(R u7 Z305 7),(R Z4415 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1017 84),(R Z5501 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1874,Z7227,Z1874,Z1874⟩,Z2825⟩,⟨⟨Z452,(R Z4712 u120 120),Z452,Z452⟩,⟨(R u71 Z1171 71),Z5681,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2046,(R Z7628 u116 116),Z2046,Z2046⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z647,(R Z4950 u124 124),Z647,Z647⟩,⟨Z1379,(R Z5855 u124 124),Z1379,Z1379⟩,(R u48 Z2259 48),Z3524⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4218 u107 107),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z873,(R Z5382 u107 107),Z873,Z873⟩,⟨Z1765,Z6942,Z1765,Z1765⟩,Z2629⟩,⟨⟨(R u71 Z327 71),(R (R Z4464 u96 96) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1053,(R Z5551 u107 107),Z1053,Z1053⟩,⟨Z1911,(R Z7288 u116 116),Z1911,Z1911⟩,(R Z2874 u120 120)⟩,⟨⟨(R Z488 u76 76),(R Z4793 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5714 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u57 Z2095 57),(R (R Z7768 u28 28) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3372⟩,⟨⟨Z689,(R Z5012 u107 107),Z689,Z689⟩,⟨Z1464,Z6760,Z1464,Z1464⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3641⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4300,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z906 84),(R Z5433 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1819,(R Z7051 u116 116),Z1819,Z1819⟩,(R Z2663 u116 116)⟩,⟨⟨(R u7 Z343 7),(R Z4581 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1082,(R Z5609 u96 96),Z1082,Z1082⟩,⟨(R (R Z1973 u98 98) u118 118),Z7430,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4834 u76 76) u96 96),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u121 Z1277 121),(R (R Z5759 u107 107) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2166,Z3418⟩,⟨⟨(R u7 Z725 7),Z5211,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1555,(R (R Z6846 u28 28) u116 116),Z1555,Z1555⟩,Z2412,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z742 71),(R (R Z5238 u96 96) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1574,(R (R Z6861 u98 98) u116 116),Z1574,Z1574⟩,(R u48 Z2459 48)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4308 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z915,Z5446,Z915,Z915⟩,⟨Z1824,Z7064,Z1824,Z1824⟩,Z2669⟩,⟨⟨(R u71 Z364 71),(R Z4600 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z5622 u96 96) u107 107) u120 120),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1981 7),(R Z7446 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z550,(R (R Z4846 u76 76) u120 120),Z550,Z550⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5776 u120 120),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2188 u98 98) u110 110) u122 122),Z3427⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3990 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u48 Z776 48),(R Z5308 u124 124),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6893 u98 98),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u121 Z2535 121)⟩,⟨⟨Z289,(R Z4370 u96 96),Z289,Z289⟩,⟨Z969,(R Z5471 u124 124),Z969,Z969⟩,⟨Z1851,Z7195,Z1851,Z1851⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u65 Z421 65),(R Z4643 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),Z5664,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z7578 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z621,(R Z4877 u76 76),Z621,Z621⟩,⟨Z1358,(R (R Z5809 u107 107) u124 124),Z1358,Z1358⟩,(R u48 Z2247 48),Z3495⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4044 u76 76) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z833 u145 145),Z5355,(R Z833 u145 145),(R Z833 u145 145)⟩,⟨Z1723,(R Z6915 u116 116),Z1723,Z1723⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨(R u7 Z315 7),(R (R Z4434 u96 96) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5519 u96 96) u124 124),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1893,(R Z7250 u28 28),Z1893,Z1893⟩,Z2832⟩,⟨⟨Z461,(R Z4739 u76 76),Z461,Z461⟩,⟨Z1182,Z5693,Z1182,Z1182⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z7741 u28 28) u98 98),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3322⟩,⟨⟨Z653,(R (R Z4982 u96 96) u107 107),Z653,Z653⟩,⟨Z1388,(R (R Z5866 u120 120) u124 124),Z1388,Z1388⟩,(R (R (R Z2289 u107 107) u112 112) u124 124),Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4248 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z887 u20 20),(R (R Z5388 u107 107) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1790,Z6978,Z1790,Z1790⟩,(R Z2635 u179 179)⟩,⟨⟨(R u71 Z332 71),(R Z4503 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1062,(R Z5575 u124 124),Z1062,Z1062⟩,⟨Z1923,Z7301,Z1923,Z1923⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨Z499,(R Z4803 u76 76),Z499,Z499⟩,⟨(R u57 Z1245 57),Z5738,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2119 121),(R (R Z7801 u98 98) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3380⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5031,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1484,Z6789,Z1484,Z1484⟩,Z2339,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3822,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),(R Z5266 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1590,Z6874,Z1590,Z1590⟩,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4325,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z940 u20 20),(R Z5451 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1828,Z7076,Z1828,Z1828⟩,Z2677⟩,⟨⟨(R u71 Z368 71),(R (R Z4610 u107 107) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,(R (R Z5641 u96 96) u124 124),Z1114,Z1114⟩,⟨(R u7 Z1990 7),(R Z7452 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z557,(R (R Z4857 u76 76) u124 124),Z557,Z557⟩,⟨Z1316,(R Z5781 u124 124),Z1316,Z1316⟩,Z2200,Z3443⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4002 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z805 u76 76) u96 96),Z5317,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u1 Z1666 1),Z6897,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2544 121)⟩,⟨⟨Z293,Z4392,Z293,Z293⟩,⟨(R u84 Z1001 84),(R Z5477 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1866 u98 98),(R Z7200 u116 116),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2761⟩,⟨⟨(R u65 Z428 65),(R Z4687 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),(R Z5669 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R Z7590 u28 28),Z2030,Z2030⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨Z629,(R (R Z4891 u76 76) u120 120),Z629,Z629⟩,⟨(R (R Z1364 u28 28) u155 155),Z5824,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,Z2251,Z3503⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4104,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),(R Z5361 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,Z6928,Z1729,Z1729⟩,(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,⟨⟨(R u71 Z319 71),(R Z4448 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1034,Z5526,Z1034,Z1034⟩,⟨Z1899,(R Z7254 u28 28),Z1899,Z1899⟩,(R Z2851 u63 63)⟩,⟨⟨Z473,(R Z4747 u76 76),Z473,Z473⟩,⟨Z1202,(R Z5699 u120 120),Z1202,Z1202⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7750 u28 28),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3328⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4987 u96 96),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1392,(R Z6738 u28 28),Z1392,Z1392⟩,(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124),Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4262 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z894 84),(R Z5406 u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1797,(R Z6996 u28 28),Z1797,Z1797⟩,Z2656⟩,⟨⟨(R u7 Z336 7),(R Z4508 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1072,(R Z5587 u96 96),Z1072,Z1072⟩,⟨Z1931,(R (R Z7375 u98 98) u116 116),Z1931,Z1931⟩,(R u57 Z2939 57)⟩,⟨⟨Z514,(R (R Z4810 u76 76) u120 120),Z514,Z514⟩,⟨(R u57 Z1253 57),(R Z5745 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2136,(R (R Z7813 u98 98) u116 116),Z2136,Z2136⟩,Z3386⟩,⟨⟨(R u7 Z713 7),(R Z5045 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6802,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2346 u110 110) u125 125),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u48 Z765 48),(R Z5275 u124 124),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u127 Z1595 127),Z6885,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2507⟩,⟨⟨Z268,(R Z4334 u107 107),Z268,Z268⟩,⟨(R u84 Z944 84),Z5459,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1832,(R Z7097 u28 28),Z1832,Z1832⟩,(R Z2689 u20 20)⟩,⟨⟨Z387,(R (R Z4614 u107 107) u124 124),Z387,Z387⟩,⟨(R (R Z1127 u94 94) u118 118),Z5653,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),(R Z7484 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R (R Z4865 u76 76) u120 120),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5790 u107 107),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2208,Z3449⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4014 u76 76) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z5323,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u65 Z1700 65),Z6902,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2551 121)⟩,⟨⟨Z297,(R Z4412 u120 120),Z297,Z297⟩,⟨(R u84 Z1008 84),(R Z5486 u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1870 u98 98) u116 116),Z7211,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z440,(R Z4702 u124 124),Z440,Z440⟩,⟨(R u71 Z1165 71),(R Z5675 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2042,(R Z7594 u28 28),Z2042,Z2042⟩,(R u127 Z3255 127)⟩,⟨⟨Z641,(R (R Z4899 u76 76) u124 124),Z641,Z641⟩,⟨Z1373,(R Z5833 u124 124),Z1373,Z1373⟩,(R u48 Z2255 48),Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4116 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,Z5374,Z859,Z859⟩,⟨Z1735,Z6937,Z1735,Z1735⟩,Z2619⟩,⟨⟨(R u71 Z324 71),(R (R Z4460 u96 96) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1046,(R Z5540 u124 124),Z1046,Z1046⟩,⟨Z1905,(R Z7276 u116 116),Z1905,Z1905⟩,(R u127 Z2866 127)⟩,⟨⟨Z485,(R (R Z4782 u76 76) u124 124),Z485,Z485⟩,⟨(R Z1207 u20 20),(R (R Z5705 u120 120) u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2089 57),(R Z7755 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3355⟩,⟨⟨Z679,(R Z4999 u120 120),Z679,Z679⟩,⟨Z1447,Z6749,Z1447,Z1447⟩,Z2313,Z3633⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4284,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z903 84),(R (R Z5415 u120 120) u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1816 u107 107),Z7038,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R Z2660 u116 116)⟩,⟨⟨(R u7 Z340 7),Z4568,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1076,(R (R Z5595 u96 96) u120 120),Z1076,Z1076⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7416,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u57 Z2946 57)⟩,⟨⟨Z531,(R (R Z4826 u76 76) u96 96),Z531,Z531⟩,⟨(R u121 Z1271 121),(R Z5756 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7828 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3413⟩,⟨⟨(R u7 Z720 7),(R Z5199 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1499 u125 125),(R Z6841 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u48 Z2405 48),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3911,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u48 Z771 48),(R (R Z5283 u107 107) u124 124),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1614,Z6889,Z1614,Z1614⟩,(R u57 Z2516 57)⟩,⟨⟨Z285,(R Z4360 u120 120),Z285,Z285⟩,⟨(R u84 Z950 84),Z5467,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1836,(R Z7178 u28 28),Z1836,Z1836⟩,Z2719⟩,⟨⟨(R u1 Z398 1),Z4632,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),Z5658,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R (R Z7529 u28 28) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3079⟩,⟨⟨Z609,(R (R Z4871 u76 76) u107 107),Z609,Z609⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5803 u107 107),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u48 Z2243 48),Z3472⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4032 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),(R Z5338 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1706 u98 98),Z6906,(R Z1706 u98 98),(R Z1706 u98 98)⟩,Z2570⟩,⟨⟨(R u7 Z306 7),(R Z4416 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5503 u120 120),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1877,Z7234,Z1877,Z1877⟩,Z2826⟩,⟨⟨Z453,(R Z4715 u124 124),Z453,Z453⟩,⟨(R u71 Z1172 71),Z5682,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 Z2047 48),Z7639,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3317⟩,⟨⟨Z649,(R Z4953 u96 96),Z649,Z649⟩,⟨Z1384,(R Z5857 u120 120),Z1384,Z1384⟩,(R u48 Z2260 48),Z3545⟩⟩,⟨⟨⟨Z88,Z4236,Z88,Z88⟩,⟨Z881,(R Z5384 u107 107),Z881,Z881⟩,⟨Z1773,(R Z6944 u116 116),Z1773,Z1773⟩,Z2630⟩,⟨⟨(R u71 Z328 71),Z4473,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1054,(R Z5553 u107 107),Z1054,Z1054⟩,⟨Z1914,(R Z7292 u116 116),Z1914,Z1914⟩,Z2884⟩,⟨⟨(R Z489 u76 76),(R Z4795 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1235,(R Z5715 u124 124),Z1235,Z1235⟩,⟨(R u57 Z2097 57),(R Z7772 u98 98),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3373⟩,⟨⟨(R Z700 u110 110),(R Z5019 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6761,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3642⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4304 u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z907,(R (R Z5441 u96 96) u124 124),Z907,Z907⟩,⟨Z1820,Z7053,Z1820,Z1820⟩,(R Z2664 u116 116)⟩,⟨⟨(R u7 Z344 7),(R Z4582 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1088,(R Z5613 u96 96),Z1088,Z1088⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7432 u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4836 u76 76) u96 96) u124 124),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u121 Z1279 121),Z5762,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R Z2183 u98 98) u110 110) u122 122),Z3420⟩,⟨⟨(R u71 Z733 71),Z5212,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1556,(R Z6847 u28 28),Z1556,Z1556⟩,(R Z2427 u63 63),Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3800,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z745 71),(R (R Z5245 u96 96) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1577 u63 63),Z6864,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u48 Z2461 48)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4318 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,Z5448,Z917,Z917⟩,⟨Z1825,Z7070,Z1825,Z1825⟩,Z2671⟩,⟨⟨(R u71 Z365 71),(R Z4602 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1103,(R (R (R Z5623 u96 96) u107 107) u124 124),Z1103,Z1103⟩,⟨(R u7 Z1984 7),(R Z7449 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z551,(R (R Z4847 u76 76) u124 124),Z551,Z551⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5777 u124 124),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2194,Z3428⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3992 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u48 Z777 48),(R (R Z5310 u120 120) u124 124),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6894,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2538 121)⟩,⟨⟨Z290,(R Z4372 u96 96),Z290,Z290⟩,⟨(R u84 Z997 84),(R Z5473 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1853,Z7197,Z1853,Z1853⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u65 Z422 65),(R Z4644 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),Z5666,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z7583,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z623,(R Z4878 u76 76),Z623,Z623⟩,⟨Z1359,(R (R Z5812 u107 107) u124 124),Z1359,Z1359⟩,(R u48 Z2248 48),Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4060,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),Z5357,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,Z6920,Z1724,Z1724⟩,(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨⟨(R u7 Z316 7),(R Z4438 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1023,Z5521,Z1023,Z1023⟩,⟨Z1894,(R Z7251 u28 28),Z1894,Z1894⟩,(R Z2847 u63 63)⟩,⟨⟨Z462,(R Z4743 u76 76),Z462,Z462⟩,⟨Z1191,Z5694,Z1191,Z1191⟩,⟨(R Z2078 u112 112),(R (R Z7742 u28 28) u98 98),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3323⟩,⟨⟨Z654,(R Z4983 u96 96),Z654,Z654⟩,⟨Z1389,(R (R Z5869 u120 120) u124 124),Z1389,Z1389⟩,(R (R (R Z2290 u76 76) u107 107) u112 112),Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4254,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z888 u20 20),(R Z5395 u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1791,Z6988,Z1791,Z1791⟩,Z2651⟩,⟨⟨(R u71 Z333 71),(R Z4505 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1064,(R Z5579 u124 124),Z1064,Z1064⟩,⟨Z1924,Z7303,Z1924,Z1924⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z500,(R (R Z4804 u76 76) u107 107),Z500,Z500⟩,⟨(R u57 Z1248 57),(R Z5740 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R (R Z7806 u98 98) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3382⟩,⟨⟨Z705,(R Z5033 u120 120),Z705,Z705⟩,⟨Z1485,Z6790,Z1485,Z1485⟩,(R (R Z2342 u110 110) u125 125),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),(R Z5268 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1591,(R Z6876 u116 116),Z1591,Z1591⟩,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4327,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z941 u20 20),(R Z5452 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1829,Z7078,Z1829,Z1829⟩,Z2678⟩,⟨⟨(R u71 Z369 71),(R (R Z4611 u107 107) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5645 u96 96) u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),(R Z7461 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z559,(R (R Z4859 u76 76) u107 107),Z559,Z559⟩,⟨Z1317,(R Z5783 u120 120),Z1317,Z1317⟩,Z2204,Z3445⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4008 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z5318 u107 107),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u1 Z1672 1),Z6898,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2547 121)⟩,⟨⟨Z294,Z4400,Z294,Z294⟩,⟨(R u84 Z1002 84),(R (R Z5478 u107 107) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1867 u98 98) u116 116),Z7203,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,Z2764⟩,⟨⟨(R u65 Z430 65),(R Z4688 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),(R Z5670 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u48 Z2032 48),(R Z7591 u28 28),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z631,(R (R Z4892 u76 76) u124 124),Z631,Z631⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5826 u124 124),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,Z2252,Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4112 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z5363,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1730,Z6932,Z1730,Z1730⟩,(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨⟨(R u71 Z320 71),(R Z4450 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1038,Z5528,Z1038,Z1038⟩,⟨Z1900,(R (R Z7255 u28 28) u116 116),Z1900,Z1900⟩,(R u127 Z2862 127)⟩,⟨⟨Z476,(R (R Z4749 u76 76) u124 124),Z476,Z476⟩,⟨(R Z1203 u20 20),(R Z5700 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z7752 u28 28) u116 116),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3351⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z4989 u96 96) u124 124),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1393,Z6744,Z1393,Z1393⟩,(R (R (R Z2294 u76 76) u112 112) u124 124),Z3611⟩⟩,⟨⟨⟨Z141,Z4272,Z141,Z141⟩,⟨Z897,(R Z5409 u120 120),Z897,Z897⟩,⟨(R Z1813 u107 107),(R (R Z6999 u28 28) u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2657⟩,⟨⟨(R u7 Z337 7),(R Z4548 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1073,(R Z5588 u96 96),Z1073,Z1073⟩,⟨Z1937,(R Z7401 u28 28),Z1937,Z1937⟩,(R u57 Z2940 57)⟩,⟨⟨Z515,(R (R Z4811 u76 76) u124 124),Z515,Z515⟩,⟨(R u121 Z1265 121),(R Z5748 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2145,(R (R Z7815 u98 98) u116 116),Z2145,Z2145⟩,Z3388⟩,⟨⟨(R u7 Z714 7),(R Z5049 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6808 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2347 u125 125),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u48 Z768 48),(R Z5277 u107 107),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u127 Z1597 127),Z6886,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u57 Z2509 57)⟩,⟨⟨Z269,Z4338,Z269,Z269⟩,⟨(R u84 Z945 84),(R Z5462 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1833,(R Z7133 u28 28),Z1833,Z1833⟩,(R Z2690 u20 20)⟩,⟨⟨(R u1 Z389 1),(R (R Z4615 u107 107) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5654 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1997 7),(R Z7491 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R (R Z570 u28 28) u140 140),(R (R Z4866 u76 76) u124 124),(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5793 u107 107) u120 120),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R Z2212 u171 171),Z3469⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4016 u76 76) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5324 u120 120),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u65 Z1701 65),Z6903,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2556⟩,⟨⟨Z298,(R Z4413 u124 124),Z298,Z298⟩,⟨(R u84 Z1010 84),(R Z5497 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1871,(R Z7217 u28 28),Z1871,Z1871⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z446,(R Z4703 u124 124),Z446,Z446⟩,⟨(R u71 Z1167 71),(R (R Z5677 u107 107) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 Z2044 48),(R (R Z7595 u28 28) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u127 Z3256 127)⟩,⟨⟨Z644,(R (R (R Z4901 u76 76) u120 120) u124 124),Z644,Z644⟩,⟨Z1375,(R (R Z5835 u120 120) u124 124),Z1375,Z1375⟩,Z2257,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4192,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,Z5378,Z864,Z864⟩,⟨Z1736,(R Z6938 u98 98),Z1736,Z1736⟩,Z2620⟩,⟨⟨(R u71 Z325 71),(R (R Z4462 u96 96) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1049,(R Z5542 u107 107),Z1049,Z1049⟩,⟨Z1908,(R Z7281 u116 116),Z1908,Z1908⟩,(R u127 Z2868 127)⟩,⟨⟨Z486,(R Z4787 u76 76),Z486,Z486⟩,⟨(R u84 Z1209 84),(R Z5708 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2091 57),(R Z7763 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3357⟩,⟨⟨Z680,(R Z5000 u124 124),Z680,Z680⟩,⟨Z1458,Z6753,Z1458,Z1458⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3635⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4292,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z904 84),(R Z5422 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1817 u107 107),(R Z7043 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z2661 u116 116)⟩,⟨⟨(R u7 Z341 7),Z4574,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1077,(R (R Z5596 u96 96) u124 124),Z1077,Z1077⟩,⟨Z1954,Z7418,Z1954,Z1954⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z540 u76 76),(R (R Z4828 u76 76) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 Z1274 121),(R Z5757 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7838 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3415⟩,⟨⟨(R u7 Z722 7),(R Z5206 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,(R Z6844 u28 28),Z1553,Z1553⟩,(R u48 Z2406 48),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3984 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u48 Z773 48),(R Z5290 u124 124),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z6890,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,(R u57 Z2518 57)⟩,⟨⟨Z286,(R Z4362 u124 124),Z286,Z286⟩,⟨(R u84 Z952 84),Z5468,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1837,Z7189,Z1837,Z1837⟩,Z2735⟩,⟨⟨(R u1 Z402 1),(R Z4640 u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1137 7),(R Z5660 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),Z7535,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z615,(R (R Z4872 u76 76) u107 107),Z615,Z615⟩,⟨Z1341,(R (R Z5804 u107 107) u120 120),Z1341,Z1341⟩,Z2244,Z3488⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4040 u76 76) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z819 1),(R Z5346 u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1713,(R Z6907 u28 28),Z1713,Z1713⟩,Z2576⟩,⟨⟨(R u7 Z308 7),(R Z4425 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5504 u124 124),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1879,(R Z7238 u28 28),Z1879,Z1879⟩,Z2828⟩,⟨⟨Z456,(R Z4716 u124 124),Z456,Z456⟩,⟨(R u71 Z1174 71),Z5683,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2053,(R (R Z7650 u28 28) u116 116),Z2053,Z2053⟩,Z3318⟩,⟨⟨Z650,(R Z4964 u124 124),Z650,Z650⟩,⟨Z1385,(R Z5858 u124 124),Z1385,Z1385⟩,(R u48 Z2261 48),Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4244 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,(R Z5385 u107 107),Z882,Z882⟩,⟨Z1787,Z6955,Z1787,Z1787⟩,Z2632⟩,⟨⟨(R u71 Z329 71),Z4475,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1056,(R (R Z5557 u107 107) u124 124),Z1056,Z1056⟩,⟨Z1919,Z7295,Z1919,Z1919⟩,Z2885⟩,⟨⟨(R Z490 u76 76),(R (R Z4796 u76 76) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u57 Z1239 57),(R Z5719 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2099 57),(R Z7792 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3375⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5023 u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6762 u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2332,Z3644⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4305 u124 124),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z908,Z5443,Z908,Z908⟩,⟨Z1821,Z7056,Z1821,Z1821⟩,Z2665⟩,⟨⟨(R u71 Z361 71),(R Z4583 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5615 u96 96) u124 124),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z7434 u28 28),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z545 u107 107),(R Z4838 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1280 121),(R Z5765 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2185 u110 110) u122 122),Z3422⟩,⟨⟨(R u71 Z736 71),(R Z5213 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1558,(R Z6856 u98 98),Z1558,Z1558⟩,(R u127 Z2441 127),Z3753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37036 ok37036)
