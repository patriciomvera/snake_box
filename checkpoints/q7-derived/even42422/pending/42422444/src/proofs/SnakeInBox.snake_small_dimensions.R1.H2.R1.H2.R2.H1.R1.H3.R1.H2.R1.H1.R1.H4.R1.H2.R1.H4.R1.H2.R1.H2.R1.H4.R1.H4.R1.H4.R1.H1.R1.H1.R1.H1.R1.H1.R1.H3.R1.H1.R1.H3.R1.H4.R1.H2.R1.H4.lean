import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s28829 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3391869) (lf 548871) (lf 548871)) (node (lf 125355869642914) (lf 7379562422871689527354) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912455614661) (lf 7674539163777948139528) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258185) (lf 7674638258362913259556) (lf 7047258185) (lf 7047258185))) (node (node (lf 1155085) (lf 1035930178205564986) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 9371972915721065496640) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502259728) (lf 1071931485487693832) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 7674737355146901635140) (lf 8523817079) (lf 8523817079))) (node (node (lf 85771907383428) (lf 139646433148939) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104751532957909034) (lf 1144050653250650198) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610379350219) (lf 101165137297430) (lf 122610379350219) (lf 122610379350219)) (lf 3227927)) (node (node (lf 4228128799) (lf 1035913683047907356) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 1103500666968145956) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 972888580119265354) (lf 123710025212065) (lf 123710025212065)) (lf 3195211))) (node (node (node (lf 1204363) (lf 864776899690758172) (lf 1204363) (lf 1204363)) (node (lf 3288637449) (lf 1008908577555447866) (lf 3288637449) (lf 3288637449)) (node (lf 1663051) (lf 7305649318299359805448) (lf 1663051) (lf 1663051)) (node (lf 1648378493358686254) (lf 828755801064947750) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 81605370723245044590002182) (lf 1035933476472012864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477613) (lf 1144024264971305032) (lf 4362477613) (lf 4362477613)) (node (lf 119860928987282) (lf 81373256548364) (lf 119860928987282) (lf 119860928987282)) (node (lf 206716307046488) (lf 972891875701358672) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1261056276323024904) (lf 1117015860944044039) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 12685107357) (lf 9150621013826612281444) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 792721505279934496) (lf 6241869901) (lf 6241869901)) (lf 3522845)) (node (node (lf 14966579351) (lf 9150611967044938924060) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 16443179112) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876195) (lf 7305793441184017317910) (lf 1876195) (lf 1876195)) (lf 3490133))) (node (node (node (lf 10000375941) (lf 1144000075715018763) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 8486529196882861523002) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 765686710423339016) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718383) (lf 7969885243834116915238) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 1117002667811340360) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 123151745466444) (lf 12550824099) (lf 12550824099)) (node (lf 5973401673) (lf 828753600296828940) (lf 5973401673) (lf 5973401673)) (lf 1810621)) (node (node (lf 120409073901723) (lf 1144050653854679160) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575583) (lf 1103466580496564236) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701911) (lf 936838892379308068) (lf 69825498701911) (lf 69825498701911)) (lf 3375413)) (node (node (lf 123708011454621) (lf 9150449846254446313516) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 6124949611188743929864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134550210374361710628) (lf 882790196339834906) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3490145))) (node (node (node (lf 598025) (lf 1144008871808172043) (lf 598025) (lf 598025)) (node (lf 97318390292621) (lf 981890277923536960) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 8191237149027105013768) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 7969876242132420296752) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 126450682920971) (lf 11879587985) (lf 11879587985)) (node (lf 12819259543) (lf 1144040757645852748) (lf 12819259543) (lf 12819259543)) (node (lf 8120967257) (lf 7305793435686459179020) (lf 8120967257) (lf 8120967257)) (lf 3195139)) (node (node (lf 86322065875085) (lf 864776895462899740) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441187619047604256) (lf 1103472078725873686) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1144037465621479582) (lf 108864000393286) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3350935)) (node (node (lf 12013838499) (lf 981879282807259180) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874311) (lf 972858892500008968) (lf 57729796874311) (lf 57729796874311)) (node (lf 127008828350631) (lf 936836690403262496) (lf 127008828350631) (lf 127008828350631)) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3506557) (lf 286739) (lf 286739)) (node (lf 125355869642884) (lf 8486367067296275890234) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455614601) (lf 6493974564656153624584) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040878251) (lf 8191210142822503530532) (lf 16040878251) (lf 16040878251))) (node (node (lf 81000834017446539126980612) (lf 1144016568389681163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 109956934762568) (lf 7449600047) (lf 7449600047)) (node (lf 15101206729) (lf 738671712144752652) (lf 15101206729) (lf 15101206729)) (node (lf 8523800663) (lf 7969930296323065118788) (lf 8523800663) (lf 8523800663))) (node (node (lf 85771907383428) (lf 1026940571136852058) (lf 85771907383428) (lf 85771907383428)) (node (lf 105016045559979) (lf 8486529214475047567450) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066955) (lf 82473305047062) (lf 122610245066955) (lf 122610245066955)) (lf 3408153)) (node (node (lf 6375596059) (lf 1026906483659030556) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 134702523793446) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961617) (lf 999917874464931928) (lf 123709890961617) (lf 123709890961617)) (lf 3391821))) (node (node (node (lf 1597587) (lf 85767007469579) (lf 1597587) (lf 1597587)) (node (lf 1333122667527831560) (lf 981886979388653626) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 12175256455500754599946) (lf 6272640657369000624136) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958119) (lf 855785095410728998) (lf 1958119) (lf 1958119))) (node (node (lf 1433745) (lf 1116998268757737483) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 9371927884122838220872) (lf 106114751766673) (lf 106114751766673)) (node (lf 186923151409220) (lf 8191029985643268849676) (lf 186923151409220) (lf 186923151409220)) (lf 1121531563521802424)) (node (node (lf 32437539397651) (lf 1144037459715145824) (lf 32437539397651) (lf 32437539397651)) (node (lf 864795044787617948) (lf 134703328747588) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6510321693) (lf 936836693356052512) (lf 6510321693) (lf 6510321693)) (lf 3309863)) (node (node (lf 4362346525) (lf 9372062967922403770396) (lf 4362346525) (lf 4362346525)) (node (lf 97926681079912863791333380) (lf 891820486613844036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 936831192845123606) (lf 15504007363) (lf 15504007363)) (lf 3391835))) (node (node (node (lf 13221666949) (lf 94563100622859) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 9372062984415078187066) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 7969786148149640167432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15973613744) (lf 8191327237512327004198) (lf 15973613744) (lf 15973613744))) (node (node (lf 3288473609) (lf 1144024265575612488) (lf 3288473609) (lf 3288473609)) (node (lf 20669939748) (lf 1008926169741606988) (lf 20669939748) (lf 20669939748)) (node (lf 66526963769431) (lf 8781397853597086302220) (lf 66526963769431) (lf 66526963769431)) (lf 14093884496544902529118)) (node (node (lf 8043618172539944263818) (lf 774704902915325980) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325103) (lf 972854493581082636) (lf 12819325103) (lf 12819325103)) (node (lf 105784551419033653416149022) (lf 101166211039270) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506485)) (node (node (lf 1008911880453079196) (lf 8265042159511796252716) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127007486189767) (lf 693635715602530312) (lf 127007486189767) (lf 127007486189767)) (node (lf 134155788370084) (lf 8781388857392947822624) (lf 134155788370084) (lf 134155788370084)) (lf 3424613))) (node (node (node (lf 109960357789828) (lf 900822184887795723) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318390243469) (lf 1144019866924793920) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 7969885227341442498568) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 891809490222497840) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 119856096297046) (lf 1204243) (lf 1204243)) (node (lf 16577454231) (lf 1035947767908483158) (lf 16577454231) (lf 16577454231)) (node (lf 15034163400) (lf 7674737324360576057356) (lf 15034163400) (lf 15034163400)) (lf 3514795)) (node (node (lf 88521223348365) (lf 9150449837458353291292) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 1103472078994309146) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 936853186030469182) (lf 1843297) (lf 1843297)) (lf 3473729)) (node (node (lf 15235080355) (lf 8265123224305089069100) (lf 15235080355) (lf 15235080355)) (node (lf 57729259986953) (lf 6124994647185017716744) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846502) (lf 6494001601647080685604) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506547)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 900822185827434554) (lf 15503581351) (lf 15503581351)) (node (lf 119310502109321) (lf 7969714090555602108424) (lf 119310502109321) (lf 119310502109321)) (node (lf 15973761194) (lf 7674737337554715590692) (lf 15973761194) (lf 15973761194))) (node (node (lf 6346382602072256233604) (lf 105562176585792) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 1035937872303718472) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322158224) (lf 101165003014156) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2040055) (lf 999906876395864132) (lf 2040055) (lf 2040055))) (node (node (lf 10256777031044682629126) (lf 1144034160575987719) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911211163) (lf 9371981937213971415130) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867210) (lf 101165405732890) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277083)) (node (node (lf 10805829787) (lf 8412697168098940895260) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 134702523875376) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764496) (lf 828750302432985110) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178833))) (node (node (node (lf 2483101701) (lf 85771235803164) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 1116994970223034426) (lf 102816082665643) (lf 102816082665643)) (node (lf 981897982089117834) (lf 7231871349203642138632) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114718439) (lf 936849888703545382) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695883) (lf 109960491532360) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 9371954905720602493000) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106488855) (lf 7010456379322219577356) (lf 48934106488855) (lf 48934106488855)) (lf 1007707)) (node (node (lf 85232590957989897477251082) (lf 1117018059967332363) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732417495893935505438) (lf 134702523547656) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305051) (lf 747687708029403172) (lf 15101305051) (lf 15101305051)) (lf 3195179)) (node (node (lf 6509830161) (lf 8412553061706957799468) (lf 6509830161) (lf 6509830161)) (node (lf 109964384813188) (lf 999906877670932548) (lf 109964384813188) (lf 109964384813188)) (node (lf 1876069) (lf 7453223280784909303834) (lf 1876069) (lf 1876069)) (lf 3539291))) (node (node (node (lf 319495) (lf 1026915279751708679) (lf 319495) (lf 319495)) (node (lf 59926403915789) (lf 8486403099391829803072) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465227) (lf 972878683709308936) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 909828291207708714) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 9328836684) (lf 5436219409) (lf 5436219409)) (node (lf 12416606359) (lf 1026943867054456908) (lf 12416606359) (lf 12416606359)) (node (lf 6510288969) (lf 7453250294686092181516) (lf 6510288969) (lf 6510288969)) (lf 140204310388927)) (node (node (lf 51129505521677) (lf 7379535384781250838556) (lf 51129505521677) (lf 51129505521677)) (node (lf 140200551866527) (lf 90169886597156) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862875) (lf 101166479474730) (lf 140202833862875) (lf 140202833862875)) (lf 3440955)) (node (node (lf 2617548835) (lf 9371846803936382615596) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177416278150) (lf 765693309640589320) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61029942616135) (lf 747685506053357600) (lf 61029942616135) (lf 61029942616135)) (lf 3408231))) (node (node (node (lf 106507) (lf 102260353220619) (lf 106507) (lf 106507)) (node (lf 846771849111306380) (lf 9150566950839874437184) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040714443) (lf 7674755336560062316552) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 108864000032838) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 125351037157387) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675349635222) (lf 1035951066443415638) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136354476007624) (lf 909804097522712588) (lf 136354476007624) (lf 136354476007624)) (lf 3244301)) (node (node (lf 8117288054694580748428) (lf 8265042150715703230492) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557171361) (lf 1103472079396962336) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332689952801) (lf 936856484565352516) (lf 53332689952801) (lf 53332689952801)) (lf 3195205)) (node (node (lf 303139) (lf 8412724198492798189612) (lf 303139) (lf 303139)) (node (lf 57730333745221) (lf 7969669054559328321544) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870067985174806694) (lf 747687705076613156) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 774704900767711243) (lf 1138823) (lf 1138823)) (node (lf 7046750245) (lf 8486403096093294919738) (lf 7046750245) (lf 7046750245)) (node (lf 936859236700815496) (lf 6493992579054663139336) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315693613) (lf 936838889426518052) (lf 7315693613) (lf 7315693613))) (node (node (lf 774704907278172292) (lf 981890277923356683) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819226791) (lf 1008916274136924232) (lf 12819226791) (lf 12819226791)) (node (lf 679955) (lf 909808497985142796) (lf 679955) (lf 679955)) (node (lf 2039929) (lf 972886378143219782) (lf 2039929) (lf 2039929))) (node (node (lf 5972959255) (lf 1026943869403299936) (lf 5972959255) (lf 5972959255)) (node (lf 846779546229620890) (lf 9371972933313251541088) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999919527894007962) (lf 936833394821169178) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391773)) (node (node (lf 10671579287) (lf 8486511165991677591580) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 134703329247300) (lf 15235375299) (lf 15235375299)) (node (lf 1013430876934635680) (lf 828753600967917590) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3375445))) (node (node (node (lf 9463472261) (lf 1026906483658555403) (lf 9463472261) (lf 9463472261)) (node (lf 12550774955) (lf 9150566947541339553850) (lf 12550774955) (lf 12550774955)) (node (lf 59928551710789) (lf 7969741112153366380552) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718383) (lf 1071957877524906022) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433759) (lf 1008916276754251848) (lf 1433759) (lf 1433759)) (node (lf 3959840787) (lf 9150620998433449492552) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151126) (lf 6125057699778824273932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 893021)) (node (node (lf 102814874558611) (lf 1117019159478976523) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 134699302060040) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 855774099086491684) (lf 1826911) (lf 1826911)) (lf 3440941)) (node (node (lf 123705863954589) (lf 864785691555921964) (lf 123705863954589) (lf 123705863954589)) (node (lf 125357748953220) (lf 134704133898320) (lf 125357748953220) (lf 125357748953220)) (node (lf 57731139018789) (lf 7453250302382673575962) (lf 57731139018789) (lf 57731139018789)) (lf 3342687))) (node (node (node (lf 1368199) (lf 1035922479140667403) (lf 1368199) (lf 1368199)) (node (lf 11068532857727317475340) (lf 1008911876090331200) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5302214727) (lf 7305793433487435923464) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 972878686393663536) (lf 1007699) (lf 1007699))) (node (node (lf 14026940557) (lf 123151745384459) (lf 14026940557) (lf 14026940557)) (node (lf 12416508055) (lf 1035953265466703948) (lf 12416508055) (lf 12416508055)) (node (lf 729161) (lf 972878683977744396) (lf 729161) (lf 729161)) (lf 140204243271870)) (node (node (lf 1279072873654468620) (lf 8264979100320919928860) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1581121) (lf 114359142408272) (lf 1581121) (lf 1581121)) (node (lf 140202699612367) (lf 936845489449074736) (lf 140202699612367) (lf 140202699612367)) (lf 3211583)) (node (node (lf 6644097059) (lf 1026915279751970860) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964805) (lf 882786899952435208) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214782563847118798918) (lf 7305793446681575456800) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260783))) (node (node (node (lf 1155211) (lf 1008908580441292858) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 9150593972437638709312) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 936823496263729160) (lf 1712209) (lf 1712209)) (node (lf 1108019663920054450) (lf 1071975470918910040) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161207443) (lf 136348502523990) (lf 14161207443) (lf 14161207443)) (node (lf 16644571321) (lf 1117018059967332438) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825608357357961242) (lf 720658413683736598) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244303)) (node (node (lf 8117414157133615890572) (lf 9371846795140289593372) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305118368) (lf 1103475378200330276) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 12986944728738600452128) (lf 972886381096009798) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293511)) (node (node (lf 6778363941) (lf 9371972904725949218860) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852041) (lf 6125012661583527231496) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755017) (lf 828759099465662500) (lf 66527500755017) (lf 66527500755017)) (lf 3539321))))) (node (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 864793388808405050) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 693629116385280008) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121032777) (lf 792723701350400036) (lf 8121032777) (lf 8121032777))) (node (node (lf 42334217805837) (lf 1116994971229945914) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 9150620994035402981440) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573321) (lf 675621317361451020) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 891820485338775620) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771907383428) (lf 1008926169741606923) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104751532957909018) (lf 8412724223781565628506) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350171) (lf 936831195797913622) (lf 122610379350171) (lf 122610379350171)) (lf 3277079)) (node (node (lf 6375612447) (lf 1116978477548535836) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 1103503965503078436) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 972891878654148688) (lf 123710025179345) (lf 123710025179345)) (lf 3244363))) (node (node (node (lf 1335435) (lf 900805696441352220) (lf 1335435) (lf 1335435)) (node (lf 7046832165) (lf 1026922976333365306) (lf 7046832165) (lf 7046832165)) (node (lf 99739700883462732043010058) (lf 7674584199774221926408) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1648386740299874350) (lf 828759099599880230) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1187979) (lf 1035933474257109003) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 8412697192288196706376) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531274456747098180) (lf 1071938084570775564) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 136905775325369) (lf 999913473465630800) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 153937533730824) (lf 1117015861950873696) (lf 153937533730824) (lf 153937533730824)) (node (lf 12953559213) (lf 9371981942711529554020) (lf 12953559213) (lf 12953559213)) (node (lf 6241869853) (lf 101165808386080) (lf 6241869853) (lf 6241869853)) (lf 3211559)) (node (node (lf 14966841503) (lf 9371972895929856196636) (lf 14966841503) (lf 14966841503)) (node (lf 6778593349) (lf 1103489673596534846) (lf 6778593349) (lf 6778593349)) (node (lf 15369789635) (lf 882787997316579350) (lf 15369789635) (lf 15369789635)) (lf 3539285))) (node (node (node (lf 11074117765) (lf 837764092583575563) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 9150611983537613340730) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 828759097586614280) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040730801) (lf 8191246172719034187814) (lf 16040730801) (lf 16040730801))) (node (node (lf 1140957193) (lf 1117002666804314123) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 126450683002956) (lf 12550824083) (lf 12550824083)) (node (lf 8120901719) (lf 7305658327697637818380) (lf 8120901719) (lf 8120901719)) (lf 16376365244)) (node (node (lf 120409073868947) (lf 1144050653250650123) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114341567) (lf 1103475376589717516) (lf 17114341567) (lf 17114341567)) (node (lf 53332690001951) (lf 999889287162609700) (lf 53332690001951) (lf 53332690001951)) (lf 3391797)) (node (node (lf 123708011454609) (lf 900814488574951468) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768226848774) (lf 7305541231908302716936) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13134568224772871192612) (lf 936833391868379162) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3514795))) (node (node (node (lf 79174032212100) (lf 864793392096739386) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915460059301) (lf 1026926274868330560) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 882780300735184904) (lf 7449862223) (lf 7449862223)) (node (lf 13651140118577370775602) (lf 882802290967740464) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14027071633) (lf 136347495530507) (lf 14027071633) (lf 14027071633)) (node (lf 12013854871) (lf 1144050653250650188) (lf 12013854871) (lf 12013854871)) (node (lf 8120901705) (lf 7674728317161321299980) (lf 8120901705) (lf 8120901705)) (lf 3318163)) (node (node (lf 121506572230805) (lf 8043645193033766928412) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926222913568) (lf 134702523662358) (lf 175926222913568) (lf 175926222913568)) (node (lf 9371954918371161129118) (lf 114361558532176) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3375425)) (node (node (lf 15235063971) (lf 1026915279752052780) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 999880490264281096) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941351) (lf 8191327234213792120864) (lf 135805726941351) (lf 135805726941351)) (lf 3359091)))) (node (node (node (node (lf 548899) (lf 3539325) (lf 548899) (lf 548899)) (node (lf 6912532515) (lf 9150449853951027707962) (lf 6912532515) (lf 6912532515)) (node (lf 119310502125705) (lf 828750301493461000) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040681643) (lf 7305793448880598712356) (lf 16040681643) (lf 16040681643))) (node (node (lf 95117487743109) (lf 1144016569262653498) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702699) (lf 981894675969966152) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 747678911399510028) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798679) (lf 8191291225207982391364) (lf 7986798679) (lf 7986798679))) (node (node (lf 10470203524) (lf 1035947767908483083) (lf 10470203524) (lf 10470203524)) (node (lf 105016045559963) (lf 9150612001129799385178) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066907) (lf 738675011216506906) (lf 122610245066907) (lf 122610245066907)) (lf 3424537)) (node (node (lf 4228112407) (lf 1035913683047989276) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 882796794684669990) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961569) (lf 118757188763736) (lf 123709890961569) (lf 123709890961569)) (lf 3440973))) (node (node (node (lf 1597603) (lf 85771235721244) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1008908577555529786) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 6494001586253917896712) (lf 13893198019) (lf 13893198019)) (node (lf 2089199) (lf 882806693175001126) (lf 2089199) (lf 2089199))) (node (node (lf 1695889) (lf 1144019867529101376) (lf 1695889) (lf 1695889)) (node (lf 12953460909) (lf 8412724213885960978504) (lf 12953460909) (lf 12953460909)) (node (lf 186923151458372) (lf 8781325796003048243212) (lf 186923151458372) (lf 186923151458372)) (lf 1121531563521802424)) (node (node (lf 50031738724379) (lf 1144037459110920203) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 134700107628552) (lf 1564735) (lf 1564735)) (node (lf 761933) (lf 972865490375082016) (lf 761933) (lf 761933)) (lf 3375401)) (node (node (lf 6509830173) (lf 7379535393577343860780) (lf 6509830173) (lf 6509830173)) (node (lf 125907571876035) (lf 909834885123358788) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 8191327228716233981974) (lf 15504007331) (lf 15504007331)) (lf 3440987))) (node (node (node (lf 13221798021) (lf 94567060389932) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 900825483691229248) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 792708308187611144) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15973613744) (lf 999890383721447462) (lf 15973613744) (lf 15973613744))) (node (node (lf 5435957257) (lf 1144024264971190283) (lf 5435957257) (lf 5435957257)) (node (lf 2523172) (lf 1026940568519524428) (lf 2523172) (lf 2523172)) (node (lf 6510288983) (lf 828755799320117260) (lf 6510288983) (lf 6510288983)) (lf 14093884496544902529086)) (node (node (lf 8043618172539877081226) (lf 8043555121041219354652) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 134700241944598) (lf 12819325087) (lf 12819325087)) (node (lf 105785658228184424664121374) (lf 936839991890935846) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3522869)) (node (node (lf 8265006124671624773776) (lf 8412616112101741101100) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 927851487757353094) (lf 720657313366802440) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1099004218327990436) (lf 6494001599448057430048) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457381))) (node (node (node (lf 109960827576454) (lf 900822189384204346) (lf 109960827576454) (lf 109960827576454)) (node (lf 103915460010125) (lf 8265123235300205346880) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 8191246156226359771144) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 936845486496284720) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 123154362794070) (lf 1812127763) (lf 1812127763)) (node (lf 855785096216887446) (lf 1117012562409111638) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16644833497) (lf 8191246158425383026700) (lf 16644833497) (lf 16644833497)) (lf 3383707)) (node (node (lf 103914654638229) (lf 9371810766343270563868) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691389089) (lf 1103475377529241626) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690051105) (lf 104463537602622) (lf 53332690051105) (lf 53332690051105)) (lf 3506497)) (node (node (lf 12013887651) (lf 8412697176895033917484) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852101) (lf 828744803935240200) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071983720075411622) (lf 828753601907441700) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 8043681238323460374586) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013001) (lf 720650714149552136) (lf 119311039013001) (lf 119311039013001)) (node (lf 15973564586) (lf 7969885242734605287460) (lf 15973564586) (lf 15973564586))) (node (node (lf 702640716170477700) (lf 105558217064459) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745452199) (lf 1117002666804346952) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 855765302456598540) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 7969930297422576746566) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671546515) (lf 1144034161180262490) (lf 10671546515) (lf 10671546515)) (node (lf 855787295844221098) (lf 9372063002007264231514) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867162) (lf 882790199292624922) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293467)) (node (node (lf 10805829783) (lf 8486484144393913319452) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 1103489672657010736) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764448) (lf 720658410730946582) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3211601))) (node (node (node (lf 4630585349) (lf 981870486713761803) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 8265123232001670463546) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 7305658325498614562824) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911055) (lf 972878685722574886) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302663) (lf 109960223178824) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 8486529204579442917448) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 7453178237092054122508) (lf 47834326425623) (lf 47834326425623)) (lf 1007675)) (node (node (lf 85232590957989897410068490) (lf 1117018061242564708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732696719620923834398) (lf 1103489669972656136) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 14832853149) (lf 765702106538917924) (lf 14832853149) (lf 14832853149)) (lf 3309867)) (node (node (lf 6510092321) (lf 8486340038001930223660) (lf 6510092321) (lf 6510092321)) (node (lf 1026930679425286276) (lf 134703328591940) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930162520133) (lf 6272640667264605274138) (lf 59930162520133) (lf 59930162520133)) (lf 3244383))) (node (node (node (lf 581639) (lf 1026915282100977708) (lf 581639) (lf 581639)) (node (lf 11068262641749675245580) (lf 9150485886046581620800) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465223) (lf 999900281473581064) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 936849888971980842) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 119852807847947) (lf 9731940489) (lf 9731940489)) (node (lf 12819308711) (lf 1035951066443415628) (lf 12819308711) (lf 12819308711)) (node (lf 8120967257) (lf 8191120057635816423436) (lf 8120967257) (lf 8120967257)) (lf 140204310257855)) (node (node (lf 1279039888305635340) (lf 837755297698627612) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 17114325167) (lf 134701584121898) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195679) (lf 972870987933220906) (lf 123710025195679) (lf 123710025195679)) (lf 3473723)) (node (node (lf 2885984291) (lf 94563771973676) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 792714907404861448) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029942616103) (lf 828755800662294560) (lf 61029942616103) (lf 61029942616103)) (lf 3424615))) (node (node (node (lf 221195) (lf 981886979388424203) (lf 221195) (lf 221195)) (node (lf 846773498580074636) (lf 9371927879724791709760) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972615) (lf 909801898499457032) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 972891881070067792) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 126452897726550) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287171734) (lf 1117015860944044118) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1794139) (lf 8781559983183671934988) (lf 1794139) (lf 1794139)) (lf 3326221)) (node (node (lf 8117414157133615939732) (lf 8412616103305648078876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557105825) (lf 1103478676466827296) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332287299617) (lf 972885281584382020) (lf 53332287299617) (lf 53332287299617)) (lf 3211591)) (node (node (lf 368677) (lf 9150593961442522431532) (lf 368677) (lf 368677)) (node (lf 48933166948361) (lf 8191029983444245594120) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755045) (lf 8781397866791225835556) (lf 66527500755045) (lf 66527500755045)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 837755296490422283) (lf 1204359) (lf 1204359)) (node (lf 3288653833) (lf 9150485882748046737466) (lf 3288653833) (lf 3288653833)) (node (lf 972888033719779464) (lf 828752500516749320) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315497005) (lf 8781587017975575740452) (lf 7315497005) (lf 7315497005))) (node (node (lf 253969) (lf 1008911876090232843) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 1026930672914841672) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 936830095749414924) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264484952) (lf 999907975907491910) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5972877321) (lf 1026943867054456843) (lf 5972877321) (lf 5972877321)) (node (lf 855786745484361882) (lf 9150621011627589025888) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810525) (lf 972862191840198682) (lf 1810525) (lf 1810525)) (lf 3440925)) (node (node (lf 12819095707) (lf 9150593952646429409308) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 134703463465030) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 7305658333195195957270) (lf 1859683) (lf 1859683)) (lf 3391829))) (node (node (node (lf 10000343173) (lf 1026906486276390940) (lf 10000343173) (lf 10000343173)) (node (lf 12550791339) (lf 9371927876426256826426) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 8191102041038283653128) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 7305766428382346068006) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695903) (lf 1026930675263766600) (lf 1695903) (lf 1695903)) (node (lf 1532083) (lf 9371981927318366765128) (lf 1532083) (lf 1532083)) (node (lf 103367511405016791359471638) (lf 6493992581253686394892) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 208915397443676)) (node (node (lf 120407060603027) (lf 1117019160754192486) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405471) (lf 74775045931016) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690034775) (lf 882795696850763812) (lf 53332690034775) (lf 53332690034775)) (lf 3457325)) (node (node (lf 123708011454623) (lf 864785692227010604) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 134704670769240) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 8781415875692177211418) (lf 59930162274341) (lf 59930162274341)) (lf 3375457))) (node (node (node (lf 1630343) (lf 1035922481624170540) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786243596) (lf 1026926274868248640) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989323) (lf 7453367386077380771848) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 101166881767472) (lf 1007667) (lf 1007667))) (node (node (lf 10805715081) (lf 123154631229516) (lf 10805715081) (lf 10805715081)) (node (lf 16577405095) (lf 1117018059967332428) (lf 16577405095) (lf 16577405095)) (node (lf 991321) (lf 101164465848332) (lf 991321) (lf 991321)) (lf 140204243140798)) (node (node (lf 1279072873855819788) (lf 8412553052910864777244) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 35738356162593) (lf 134704671129688) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612319) (lf 972874286468104240) (lf 140202699612319) (lf 140202699612319)) (lf 3277119)) (node (node (lf 3422904355) (lf 1035922479140929580) (lf 3422904355) (lf 3422904355)) (node (lf 57729259987013) (lf 891794099207192584) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798886) (lf 882793494874718240) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3285391))) (node (node (node (lf 1269899) (lf 1026922976333217803) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 9371954901322555981888) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 8191327221019652587528) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040053) (lf 122058139566174) (lf 2040053) (lf 2040053))) (node (node (lf 12013756563) (lf 136347495612427) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1144039658134208598) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 738672812193251350) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260687)) (node (node (lf 1302559) (lf 981870486714155036) (lf 1302559) (lf 1302559)) (node (lf 869299194305052832) (lf 1103478676735262756) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 12986944727638820388896) (lf 999907978860281926) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3342663)) (node (node (lf 125905692565667) (lf 9150620983040286703660) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874249) (lf 7231817306008113594376) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032807) (lf 7010555471708161441828) (lf 8121032807) (lf 8121032807)) (lf 3187075))))) (node (node (node (node (node (lf 286731) (lf 3441021) (lf 286731) (lf 286731)) (node (lf 125355399856260) (lf 8043645209526441345082) (lf 125355399856260) (lf 125355399856260)) (node (lf 110514274869385) (lf 6051252706886319079432) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757368004680) (lf 101166076461092) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 80999653353768227677749252) (lf 1116994970222805003) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 9371981922920320254016) (lf 4228243495) (lf 4228243495)) (node (lf 14027448521) (lf 693635715870965772) (lf 14027448521) (lf 14027448521)) (node (lf 8121147479) (lf 7674755369545411149892) (lf 8121147479) (lf 8121147479))) (node (node (lf 10470203538) (lf 1008926172627337306) (lf 10470203538) (lf 10470203538)) (node (lf 11585104751532957843482) (lf 9150593986731289870426) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510733439179) (lf 972859992816943126) (lf 121510733439179) (lf 121510733439179)) (lf 3293463)) (node (node (lf 2080595991) (lf 1144000075715411996) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 134701181108260) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179297) (lf 999913476418420816) (lf 123710025179297) (lf 123710025179297)) (lf 3260747))) (node (node (node (lf 1597579) (lf 900805692213133323) (lf 1597579) (lf 1597579)) (node (lf 7046733833) (lf 1116994970222952506) (lf 7046733833) (lf 7046733833)) (node (lf 12175202411205714526218) (lf 738665112659066888) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503584176538181550126) (lf 7674638259462424887334) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187975) (lf 1035933476740448320) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 8486484168583169130568) (lf 11879702701) (lf 11879702701)) (node (lf 186923151458386) (lf 6272568601973985820684) (lf 186923151458386) (lf 186923151458386)) (node (lf 136905708437720) (lf 1071978764487688286) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1269787) (lf 1117015860944044043) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 9372063007504822370404) (lf 12953559197) (lf 12953559197)) (node (lf 794717) (lf 882793497827508256) (lf 794717) (lf 794717)) (lf 3227943)) (node (node (lf 8191210140627843104918) (lf 9150620974244193681436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6778626117) (lf 134702925938750) (lf 6778626117) (lf 6778626117)) (node (lf 15369789603) (lf 7674737329858134196246) (lf 15369789603) (lf 15369789603)) (lf 3359063))) (node (node (node (lf 13221601413) (lf 864785690750451723) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 9371972912422530613306) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 7010555456314998652936) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1949904) (lf 891803992664358950) (lf 1949904) (lf 1949904))) (node (node (lf 5435957261) (lf 1117002668079775816) (lf 5435957261) (lf 5435957261)) (node (lf 20669939748) (lf 136347495612492) (lf 20669939748) (lf 20669939748)) (node (lf 729175) (lf 7453232280287582666764) (lf 729175) (lf 729175)) (lf 2089087)) (node (node (lf 6862900449933387776138) (lf 1144050654123114616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200686117039) (lf 134702523580428) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701903) (lf 1071946881200668708) (lf 69825498701903) (lf 69825498701903)) (lf 3424565)) (node (node (lf 864779649745649808) (lf 900814489246040108) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217821735768159698950) (lf 630578721601978376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134568226422339960868) (lf 7010501426313609642016) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3539297))) (node (node (node (lf 900799099506311300) (lf 864793387331960843) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 1035933474257289280) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 7453376393276635529224) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 7674737344151785357360) (lf 2023669) (lf 2023669))) (node (node (lf 14027202705) (lf 119855827861590) (lf 14027202705) (lf 14027202705)) (node (lf 12819161239) (lf 1008926169741606998) (lf 12819161239) (lf 12819161239)) (node (lf 136904298930377) (lf 882782499758440460) (lf 136904298930377) (lf 136904298930377)) (lf 3350935)) (node (node (lf 103914386186381) (lf 8412580074508629049372) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421881) (lf 882787998591647766) (lf 106115691421881) (lf 106115691421881)) (node (lf 1144037465621381278) (lf 118759605043288) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3408193)) (node (node (lf 11476983971) (lf 1035922479141011500) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745223) (lf 81372988112904) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143297191) (lf 972865487422292000) (lf 131407143297191) (lf 131407143297191)) (lf 3391859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 9371810782835944980538) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311039013061) (lf 7305631303900850290696) (lf 119311039013061) (lf 119311039013061)) (node (lf 15235375275) (lf 7674728330355460833316) (lf 15235375275) (lf 15235375275))) (node (node (lf 95118293082253) (lf 900825487650652224) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 1008916274136842312) (lf 11879702695) (lf 11879702695)) (node (lf 14027399313) (lf 765693309909024780) (lf 14027399313) (lf 14027399313)) (node (lf 17114800375) (lf 936856481612562500) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 1117012562409111563) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 9371972930014716657754) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 747682210471264282) (lf 122610245001371) (lf 122610245001371)) (lf 3490073)) (node (node (lf 6375596055) (lf 1116978477548617756) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 134701315325990) (lf 14161584323) (lf 14161584323)) (node (lf 123709890896033) (lf 122055723647070) (lf 123709890896033) (lf 123709890896033)) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 85770967367708) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 1026922976333447226) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698537163) (lf 828753600028393480) (lf 14698537163) (lf 14698537163)) (node (lf 1958095) (lf 891813892429758502) (lf 1958095) (lf 1958095))) (node (node (lf 1302667) (lf 1144019866924613643) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 8486511190180933402696) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 6272586616372495335436) (lf 52232775721031) (lf 52232775721031)) (lf 136905573990584)) (node (node (lf 85231410240267290920763402) (lf 1035953265466703883) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 1103472077786349576) (lf 69823350956091) (lf 69823350956091)) (node (lf 761885) (lf 999887088139354144) (lf 761885) (lf 761885)) (lf 3408169)) (node (node (lf 53328528777233) (lf 837764093791649836) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907571875973) (lf 1103500669115629636) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859779) (lf 972859989864153110) (lf 1859779) (lf 1859779)) (lf 3473755))) (node (node (node (lf 73735) (lf 981879282806915079) (lf 73735) (lf 73735)) (node (lf 59926672416805) (lf 900825484362317888) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114897932) (lf 891813890416492552) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1704112) (lf 8781650069469870669862) (lf 1704112) (lf 1704112))) (node (node (lf 3288604689) (lf 1144024265844047944) (lf 3288604689) (lf 3288604689)) (node (lf 12819308723) (lf 1117012562409111628) (lf 12819308723) (lf 12819308723)) (node (lf 5973401673) (lf 7010528436916257636364) (lf 5973401673) (lf 5973401673)) (lf 14093884496544902398014)) (node (node (lf 1286173) (lf 8412490002516081475612) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 134700913033248) (lf 17114325179) (lf 17114325179)) (node (lf 105785658223678075989245982) (lf 999890386674237478) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3359035)) (node (node (lf 1008911880453079184) (lf 8486403088396713525292) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8486430125394151096454) (lf 738671711876317192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134155788124324) (lf 828753601639006240) (lf 134155788124324) (lf 134155788124324)) (lf 3506533))) (node (node (node (lf 109960827576452) (lf 102259682131979) (lf 109960827576452) (lf 109960827576452)) (node (lf 846773498580123812) (lf 8412697187890150195264) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893198023) (lf 891787499989942280) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 972881985465417790) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 123151745466379) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287270054) (lf 1144034160575987798) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16644776136) (lf 891789699013197836) (lf 16644776136) (lf 16644776136)) (lf 3178765)) (node (node (lf 121506840682645) (lf 900805692481929244) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691323553) (lf 1103492969715548186) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018385) (lf 891820488291565636) (lf 53332690018385) (lf 53332690018385)) (lf 3522881)) (node (node (lf 15235113123) (lf 9150566939844758159404) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 7305586267904576503816) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108012517094375590) (lf 7674593222366639472676) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 3288653861) (lf 8265042167208377647162) (lf 3288653861) (lf 3288653861)) (node (lf 972891882211819716) (lf 6125057697579801018376) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15168258218) (lf 8191246171619522560036) (lf 15168258218) (lf 15168258218))) (node (node (lf 774698310208405636) (lf 105562176667712) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226795) (lf 1144024264971223112) (lf 12819226795) (lf 12819226795)) (node (lf 712787) (lf 882786900220870668) (lf 712787) (lf 712787)) (node (lf 2089207) (lf 936857581124190278) (lf 2089207) (lf 2089207))) (node (node (lf 86871553228934) (lf 1144034160575987723) (lf 86871553228934) (lf 86871553228934)) (node (lf 855787295844221082) (lf 8486529217773582450784) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253801626) (lf 891797398547382298) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326235)) (node (node (lf 12819112095) (lf 9150566931048665137180) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 1103500667773452336) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714698912) (lf 6493992586751244533782) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 1008892084880637963) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 8412697184591615311930) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928820162635) (lf 7453232278088559411208) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911023) (lf 999900283486847014) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433735) (lf 109960491614280) (lf 1433735) (lf 1433735)) (node (lf 483379) (lf 9150611991234194735176) (lf 483379) (lf 483379)) (node (lf 52232641372183) (lf 8191048000041778364428) (lf 52232641372183) (lf 52232641372183)) (lf 1007725)) (node (node (lf 102815008792731) (lf 1144039659006836836) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732696719070832476190) (lf 1103490769484300296) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101304989) (lf 792723704303190052) (lf 15101304989) (lf 15101304989)) (lf 3375405)) (node (node (lf 53330676293649) (lf 9150422824656682041388) (lf 53330676293649) (lf 53330676293649)) (node (lf 1026930679425286276) (lf 1103500669249847366) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930430971973) (lf 828753601236353050) (lf 59930430971973) (lf 59930430971973)) (lf 3277151))) (node (node (node (lf 1122439) (lf 1026915279751708683) (lf 1122439) (lf 1122439)) (node (lf 11068532859376786292772) (lf 105558888251456) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6376005711) (lf 101164197412872) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 999900283755282474) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 119856096297036) (lf 10805715085) (lf 10805715085)) (node (lf 12819308695) (lf 1117015860944044108) (lf 12819308695) (lf 12819308695)) (node (lf 794713) (lf 765688909446594572) (lf 794713) (lf 794713)) (lf 140203773386943)) (node (node (lf 1279072873855819802) (lf 837755298369716252) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 17114325151) (lf 16443179156) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862863) (lf 101166882127920) (lf 140202833862863) (lf 140202833862863)) (lf 3506491)) (node (node (lf 2886000675) (lf 981879282807177260) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 101165002981384) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 792721502327144480) (lf 57731273252903) (lf 57731273252903)) (lf 3457383))) (node (node (node (lf 352267) (lf 981886982677020730) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 8412724209487914467392) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 7969930263337716285448) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 999917876880851032) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 126450683002891) (lf 10403111059) (lf 10403111059)) (node (lf 1107989973884518550) (lf 1144037459110920278) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 52232909840411) (lf 936825695286984716) (lf 52232909840411) (lf 52232909840411)) (lf 3162383)) (node (node (lf 8117414157133615939724) (lf 8486403079600620503068) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115288670369) (lf 134702523744288) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944728738600517712) (lf 107762072485956) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227975)) (node (node (lf 6778363941) (lf 8486529189186280128556) (lf 6778363941) (lf 6778363941)) (node (lf 57729259970569) (lf 675614717875765256) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498697) (lf 6494019616045590200356) (lf 57731273498697) (lf 57731273498697)) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 837755301926486044) (lf 1335431) (lf 1335431)) (node (lf 7046832167) (lf 9371846811632964010042) (lf 7046832167) (lf 7046832167)) (node (lf 972891882211819656) (lf 7010501413119470108680) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1957999) (lf 8781650068370359042084) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 1026926274868150283) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 1035937872303800392) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 972858892768444428) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161192) (lf 8781650087062056714310) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5972959241) (lf 1035951068658057312) (lf 5972959241) (lf 5972959241)) (node (lf 12953559227) (lf 9371981940512506298464) (lf 12953559227) (lf 12953559227)) (node (lf 6510321755) (lf 738678309751390240) (lf 6510321755) (lf 6510321755)) (lf 3473693)) (node (node (lf 14966579355) (lf 9371954881531346681884) (lf 14966579355) (lf 14966579355)) (node (lf 6778560579) (lf 134704134553680) (lf 6778560579) (lf 6778560579)) (node (lf 6913040483) (lf 972878684648833046) (lf 6913040483) (lf 6913040483)) (lf 3424597))) (node (node (node (lf 11074084997) (lf 1035913683047514123) (lf 11074084997) (lf 11074084997)) (node (lf 12550758563) (lf 8412724206189379584058) (lf 12550758563) (lf 12550758563)) (node (lf 59928820162629) (lf 747672311913824264) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911055) (lf 855775195645329446) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695919) (lf 1026930675532202056) (lf 1695919) (lf 1695919)) (node (lf 1466531) (lf 9372062992111659581512) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 738667311682322444) (lf 1777753) (lf 1777753)) (lf 2007261)) (node (node (lf 120409073885339) (lf 1144040757645852683) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200686117051) (lf 134700107661324) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690034767) (lf 891802896105521188) (lf 53332690034767) (lf 53332690034767)) (lf 3506477)) (node (node (lf 106113677893777) (lf 8043645201829859950636) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687899719) (lf 666609719791681544) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134568226422340206660) (lf 7453277323980437848090) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3408225))) (node (node (node (lf 1122313) (lf 1116987273641295883) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 1035933474257207360) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 7674728314962298044424) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 7305793455477668479024) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 125351037075467) (lf 11879456905) (lf 11879456905)) (node (lf 16577405079) (lf 1144039658134208588) (lf 16577405079) (lf 16577405079)) (node (lf 66526963769417) (lf 7305766414088694906892) (lf 66526963769417) (lf 66526963769417)) (lf 140203706269886)) (node (node (lf 88521223397517) (lf 9150422815860589019164) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028272) (lf 118757188919384) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144037465621479630) (lf 96766956208176) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3309887)) (node (node (lf 11208532131) (lf 1116987273641558060) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 909808497716707336) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214755541699262988326) (lf 7674737335355692335136) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3309935))) (node (node (node (lf 1400971) (lf 1026922978950807610) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 8486529200181396406336) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 972852293282758664) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007269) (lf 130854232637544) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 136348770959446) (lf 14161240211) (lf 14161240211)) (node (lf 34638576115739) (lf 1117019159478976598) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584816600607743361050) (lf 747680011448008726) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293455)) (node (node (lf 2214846491) (lf 1008892084881031196) (lf 2214846491) (lf 2214846491)) (node (lf 869299194036617376) (lf 134702523777060) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025212121) (lf 108861584113734) (lf 123710025212121) (lf 123710025212121)) (lf 3490121)) (node (node (lf 125905692565637) (lf 9371981911925203976236) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 7305604282303086018568) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274569) (lf 7305703376888051138596) (lf 7047274569) (lf 7047274569)) (lf 3219847))))) (node (node (node (node (node (lf 548875) (lf 3473789) (lf 548875) (lf 548875)) (node (lf 1026915284114751620) (lf 8412580091001303466042) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013063) (lf 6125039683181291503624) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040878283) (lf 7674701308757696561188) (lf 16040878283) (lf 16040878283))) (node (node (lf 81000833945388945089052676) (lf 1116994971498381370) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 9372062987713613070400) (lf 7449468967) (lf 7449468967)) (node (lf 15101206735) (lf 720657313635237900) (lf 15101206735) (lf 15101206735)) (node (lf 8523800679) (lf 909834883848290372) (lf 8523800679) (lf 8523800679))) (node (node (lf 10000416900) (lf 1026940568519524363) (lf 10000416900) (lf 10000416900)) (node (lf 11585104749883086422042) (lf 9371954915616207143002) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 121510733373595) (lf 999881590581215254) (lf 121510733373595) (lf 121510733373595)) (lf 3326231)) (node (node (lf 4228112411) (lf 981870486714236956) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1103478676869480486) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 114359142252624) (lf 123710025113761) (lf 123710025113761)) (lf 3342667))) (node (node (node (lf 1335443) (lf 900805696709787676) (lf 1335443) (lf 1335443)) (node (lf 7046832137) (lf 1144016568389828666) (lf 7046832137) (lf 7046832137)) (node (lf 12175256455500821782538) (lf 8781388844198808289288) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13503584176538181550126) (lf 792724800862027814) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302673) (lf 1116998269764829248) (lf 1302673) (lf 1302673)) (node (lf 12953460911) (lf 9150566955237920948296) (lf 12953460911) (lf 12953460911)) (node (lf 186922882973764) (lf 7010438364923710062604) (lf 186922882973764) (lf 186922882973764)) (lf 136905708437688)) (node (node (lf 32437673631771) (lf 1117015862219309152) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 9372063008604333998182) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 891800697082265632) (lf 6510321741) (lf 6510321741)) (lf 3260711)) (node (node (lf 1318945) (lf 9371981903129110954012) (lf 1318945) (lf 1318945)) (node (lf 6778560517) (lf 1103490773510832196) (lf 6778560517) (lf 6778560517)) (node (lf 1892579) (lf 891795196571336726) (lf 1892579) (lf 1892579)) (lf 3359067))) (node (node (node (lf 11074183301) (lf 900814492802809900) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416811) (lf 9150620990736868098106) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344237589254090412032012) (lf 7674638242969750470664) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1949872) (lf 936839988938145830) (lf 1949872) (lf 1949872))) (node (node (lf 2214731785) (lf 1144024264971190279) (lf 2214731785) (lf 2214731785)) (node (lf 2523186) (lf 139646433149004) (lf 2523186) (lf 2523186)) (node (lf 53332287348809) (lf 747674510937079820) (lf 53332287348809) (lf 53332287348809)) (lf 69826438225983)) (node (node (lf 8043492070650799079562) (lf 7379472334386467536924) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200686117023) (lf 882782501033508876) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825364451415) (lf 792724803814817830) (lf 69825364451415) (lf 69825364451415)) (lf 3473717)) (node (node (lf 1008894837821505680) (lf 8043681230626878980140) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007083520195) (lf 675621317093015560) (lf 127007083520195) (lf 127007083520195)) (node (lf 134155788370116) (lf 8191093047033168429088) (lf 134155788370116) (lf 134155788370116)) (lf 3391845))) (node (node (node (lf 900799099506311300) (lf 864793392365174842) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511141) (lf 1116998268757917760) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448519) (lf 7674737322161552801800) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 7969885249331675054128) (lf 2007267) (lf 2007267))) (node (node (lf 7674638256168252833928) (lf 119852807929867) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16577454247) (lf 1026940568519524438) (lf 16577454247) (lf 16577454247)) (node (lf 136354476007624) (lf 7453376395475658784780) (lf 136354476007624) (lf 136354476007624)) (lf 3449251)) (node (node (lf 121506572230797) (lf 8486367050803601473564) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691421857) (lf 134700241584150) (lf 106115691421857) (lf 106115691421857)) (node (lf 1144036915530023070) (lf 12349243496) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3440961)) (node (node (lf 12013854883) (lf 1116987273641639980) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 5903633718300100444168) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720846534) (lf 1071944679627227168) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424627)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 900822185156345914) (lf 15503515811) (lf 15503515811)) (node (lf 114912455598217) (lf 7674566185375712411656) (lf 114912455598217) (lf 114912455598217)) (node (lf 15973761226) (lf 882795693897973796) (lf 15973761226) (lf 15973761226))) (node (node (lf 95118293049477) (lf 900825487919087680) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 1026930672914759752) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 792714907673296908) (lf 15101206673) (lf 15101206673)) (node (lf 16712130791) (lf 972885278631592004) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838725143) (lf 1117012563684425818) (lf 5838725143) (lf 5838725143)) (node (lf 105015911276699) (lf 9150621008329054142554) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 792718206745051162) (lf 120410684874907) (lf 120410684874907)) (lf 3195163)) (node (node (lf 6375858207) (lf 8265123215508996046876) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 882798993707925546) (lf 15235326147) (lf 15235326147)) (node (lf 123709622460577) (lf 6125039690877872898070) (lf 123709622460577) (lf 123709622460577)) (lf 3490125))) (node (node (node (lf 1089541) (lf 85767678558219) (lf 1089541) (lf 1089541)) (node (lf 10994466657705893576714) (lf 1035930175722405946) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698504387) (lf 7010510420318724866056) (lf 14698504387) (lf 14698504387)) (node (lf 1958063) (lf 909828290939273254) (lf 1958063) (lf 1958063))) (node (node (lf 1433739) (lf 109960223096904) (lf 1433739) (lf 1433739)) (node (lf 12953460881) (lf 9150593976835685220424) (lf 12953460881) (lf 12953460881)) (node (lf 52232775720983) (lf 828747003226963980) (lf 52232775720983) (lf 52232775720983)) (lf 1040507)) (node (node (lf 85232590831888008332066826) (lf 1035953267949748324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705583) (lf 1103478674856214536) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241755165) (lf 87970863185952) (lf 6241755165) (lf 6241755165)) (lf 3457321)) (node (node (lf 53330676293661) (lf 8043618180232095678508) (lf 53330676293661) (lf 53330676293661)) (node (lf 125357748953282) (lf 972885279906660420) (lf 125357748953282) (lf 125357748953282)) (node (lf 1859747) (lf 6493992588950267789338) (lf 1859747) (lf 1859747)) (lf 3490139))) (node (node (node (lf 188423) (lf 1008900880973791243) (lf 188423) (lf 188423)) (node (lf 59926672416781) (lf 8412616123096857378880) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 936849886690279432) (lf 1695823) (lf 1695823)) (node (lf 1007735) (lf 1071947978162110502) (lf 1007735) (lf 1007735))) (node (node (lf 5436088337) (lf 5771984907) (lf 5436088337) (lf 5436088337)) (node (lf 12416606375) (lf 1144034160575987788) (lf 12416606375) (lf 12416606375)) (node (lf 8120901719) (lf 7305676342096147333132) (lf 8120901719) (lf 8120901719)) (lf 14093884496544365527102)) (node (node (lf 18143888236557) (lf 9150359765465805717532) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551866543) (lf 134701181468708) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025195727) (lf 91269398069286) (lf 123710025195727) (lf 123710025195727)) (lf 3391803)) (node (node (lf 1008911880453062800) (lf 9150485875051465343020) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1035937878814244998) (lf 747678911131074568) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 7305658338692754096160) (lf 1892455) (lf 1892455)) (lf 3539301))) (node (node (node (lf 1138699) (lf 102263641784378) (lf 1138699) (lf 1138699)) (node (lf 846773498580123788) (lf 8486484164185122619456) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14966972619) (lf 8781541966586139164680) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 999907981276201030) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 125353386082390) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974287270038) (lf 1026943867054456918) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136354476007624) (lf 8781541968785162420236) (lf 136354476007624) (lf 136354476007624)) (lf 3195149)) (node (node (lf 6936696433977169445004) (lf 900805693153017884) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557171377) (lf 1103500666297057306) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690018337) (lf 909834886801080388) (lf 53332690018337) (lf 53332690018337)) (lf 3547567)) (node (node (lf 1351717) (lf 9371927868729675431980) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 7674521149379438624776) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720617126) (lf 8191102056431446442020) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 126452897726475) (lf 1597573) (lf 1597573)) (node (lf 2617548809) (lf 8412616119798322495546) (lf 2617548809) (lf 2617548809)) (node (lf 7969930299079227113608) (lf 6272631650169745866760) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693645) (lf 891802893152731172) (lf 7315693645) (lf 7315693645))) (node (node (lf 774704907479523466) (lf 105558888153099) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040452267) (lf 981894675970048072) (lf 16040452267) (lf 16040452267)) (node (lf 745555) (lf 891794099475628044) (lf 745555) (lf 745555)) (node (lf 2023655) (lf 8191327255104513048646) (lf 2023655) (lf 2023655))) (node (node (lf 2214780937) (lf 1026943867054456839) (lf 2214780937) (lf 2214780937)) (node (lf 855787295844155546) (lf 9150612004428334268512) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 990912328639266970) (lf 909811797056897050) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375389)) (node (node (lf 14966595743) (lf 8412724189696705167388) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 134701986414640) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976446263456) (lf 8191093041535610290198) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3342673))) (node (node (node (lf 4630814725) (lf 1008892087766876188) (lf 4630814725) (lf 4630814725)) (node (lf 11611234467) (lf 8486484160886587736122) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 7674593206973476683784) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718415) (lf 101166210678822) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695879) (lf 981894679258415176) (lf 1695879) (lf 1695879)) (node (lf 3959840803) (lf 9371972920119112007752) (lf 3959840803) (lf 3959840803)) (node (lf 65426780905495) (lf 8781343810401557757964) (lf 65426780905495) (lf 65426780905495)) (lf 1007709)) (node (node (lf 120407194837147) (lf 1117019160485757030) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575611) (lf 1103500665089097736) (lf 12953575611) (lf 12953575611)) (node (lf 123160135155868) (lf 101166076821540) (lf 123160135155868) (lf 123160135155868)) (lf 3391789)) (node (node (lf 106113677910173) (lf 7379562415175108132908) (lf 106113677910173) (lf 106113677910173)) (node (lf 125357547602052) (lf 134703462809670) (lf 125357547602052) (lf 125357547602052)) (node (lf 59930430971941) (lf 7305676349792728727578) (lf 59930430971941) (lf 59930430971941)) (lf 3318163))) (node (node (node (lf 1237127) (lf 1026915282369413164) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292748) (lf 981890277923455040) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449747535) (lf 855758702970912776) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 101166479114282) (lf 1007715) (lf 1007715))) (node (node (lf 11879456909) (lf 123154362794060) (lf 11879456909) (lf 11879456909)) (node (lf 16577454265) (lf 1144037459110920268) (lf 16577454265) (lf 16577454265)) (node (lf 8120901705) (lf 8781415867995595816972) (lf 8120901705) (lf 8120901705)) (lf 140204243271902)) (node (node (lf 10478164982626875817996) (lf 8043618171436002656284) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9371810785588751483038) (lf 107762072641604) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202833862815) (lf 891809493175287856) (lf 140202833862815) (lf 140202833862815)) (lf 3522875)) (node (node (lf 3422871587) (lf 1008900880974053420) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453701) (lf 855765302188163080) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 972878685319921696) (lf 61029808136231) (lf 61029808136231)) (lf 3309929))) (node (node (node (lf 614411) (lf 1008908580172857402) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 8486511185782886891584) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 8191291192222633558024) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 118759604682840) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 126453166162006) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 1035953265466703958) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961290) (lf 1071933684510949388) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211535)) (node (node (lf 8117414155484147122316) (lf 9150485866255372320796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118384) (lf 134700912672800) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944728738600517664) (lf 936857584076980294) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3260743)) (node (node (lf 827429) (lf 9150611975841031946284) (lf 827429) (lf 827429)) (node (lf 57730333810761) (lf 6051225685288554807304) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274597) (lf 828755800930730020) (lf 7047274597) (lf 7047274597)) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 864776894657298443) (lf 1597575) (lf 1597575)) (node (lf 7046750217) (lf 981886979388571706) (lf 7046750217) (lf 7046750217)) (node (lf 972891882211803272) (lf 7231862342004387381256) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 69826438291535) (lf 1071946878650482724) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647215) (lf 1026926277485690944) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 1117002666804428872) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 999880490532716556) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161176) (lf 936859780147445834) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 153937533730838) (lf 1035951066443415563) (lf 153937533730838) (lf 153937533730838)) (node (lf 12685107373) (lf 9372063005305799114848) (lf 12685107373) (lf 12685107373)) (node (lf 761947) (lf 747685509006147616) (lf 761947) (lf 761947)) (lf 3490077)) (node (node (lf 12819095703) (lf 8486529180390187106332) (lf 12819095703) (lf 12819095703)) (node (lf 5167980613) (lf 134704671424600) (lf 5167980613) (lf 5167980613)) (node (lf 15504023779) (lf 999900282413105174) (lf 15504023779) (lf 15504023779)) (lf 3473749))) (node (node (node (lf 13221568645) (lf 1116978477548142603) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 9150593969139103825978) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 8781397851398063046664) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 7674737338654227218470) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600842271574581133446) (lf 1035937872303685643) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466515) (lf 119852807929932) (lf 1466515) (lf 1466515)) (node (lf 6510288983) (lf 6272640659568023879692) (lf 6510288983) (lf 6510288983)) (lf 2007229)) (node (node (lf 120407194820755) (lf 1144040758518464614) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953575599) (lf 81373256704012) (lf 12953575599) (lf 12953575599)) (node (lf 69825498701915) (lf 909817294615035940) (lf 69825498701915) (lf 69825498701915)) (lf 3522861)) (node (node (lf 123705863938193) (lf 8412580083304722071596) (lf 123705863938193) (lf 123705863938193)) (node (lf 98530627489893313900199942) (lf 6051162634893771505672) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134568226422340206628) (lf 7674728324857902694426) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3440993))) (node (node (node (lf 139273) (lf 1116987274916986924) (lf 139273) (lf 139273)) (node (lf 103915728511147) (lf 1116998268757835840) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 7969876220142187741192) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 7674728336952530599984) (lf 811059) (lf 811059))) (node (node (lf 14026940553) (lf 125353654517836) (lf 14026940553) (lf 14026940553)) (node (lf 12819259559) (lf 1117019159478976588) (lf 12819259559) (lf 12819259559)) (node (lf 6510288969) (lf 8191210129628363997196) (lf 6510288969) (lf 6510288969)) (lf 1148553160883421374)) (node (node (lf 121506840682651) (lf 7379562406379015110684) (lf 121506840682651) (lf 121506840682651)) (node (lf 175926223028256) (lf 16442884200) (lf 175926223028256) (lf 175926223028256)) (node (lf 1008928926708908190) (lf 107764488765508) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326271)) (node (node (lf 11476967587) (lf 1144008871808434220) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 936830095480979464) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526567) (lf 891800694129475616) (lf 131407143526567) (lf 131407143526567)) (lf 3342703))) (node (node (node (lf 1663115) (lf 1035930175722176523) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 9150611986836148224064) (lf 3154468903) (lf 3154468903)) (node (lf 12396576851988690042896) (lf 999873891047030792) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023543) (lf 891817186803892286) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 139647037456470) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 1144040757645852758) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825607806998102042) (lf 792716007721795606) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326223)) (node (node (lf 2214846487) (lf 1026906483658948636) (lf 2214846487) (lf 2214846487)) (node (lf 869298094524989600) (lf 1103486373316771876) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123710025212113) (lf 936859783100235850) (lf 123710025212113) (lf 123710025212113)) (lf 3162443)) (node (node (lf 94569074278532) (lf 9372062976718496792620) (lf 94569074278532) (lf 94569074278532)) (node (lf 99135754527523827993837576) (lf 7453178234893030866952) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 8121032805) (lf 7453277329477995986980) (lf 8121032805) (lf 8121032805)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p28829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c3da400d8ffa00323b8c7fd0ee11aee40586ba900b202435d480190021aea3f4c8070d751f8e40286ba8cc71fa433146e18fc6198a006c6e100193fce17f818705020cc27c8c6b11f211b3635786cc9e2b01f478a46ab8cf61aaa783c07d1e0d3b0e02d8ec2886301fc218409980f202622e4c67d0b91084e02c8212847f01f411f4eb780fa3ada1e6c05b079901ae02a806a812f01e404b411580ae04522e6c67d0b99172e33e85ca80cf015403346a78cf61a9a0a3c07b028d051603d8144879f016c1e743d180b60f427f8c68f0d493b961c88ee49d9b00f476641cf807e073a7f7c5ad00593fb63a3873b8fc21cea0b8c32304d905be0b886c102dd3b662c38ed8812701e406a80929fd7163c0e44fe9808204027f3c58503910f4e02d83d29fcb16147f1c1970ac93f8631586dc8ebb1edc3ae4fdf8cde1b6a3c3c7610f0d3f7603d819d1f9d3f6e0fb8eb49fb3064c05f4fd780560eda7eac0a70156159a37dc055007a019a050c6fb01411ca601c80550e513f4e01e8ed09fa300f47814fcf81ca3f3623480be9f9712d455f4063803a0054031406d807e01b27e4c0bf004204527e3c0751ec93ede02680770dca3eda7e2c38708513f0e0728fc08f031ff43c04fc180fa0a2c05f4fbf855a02fa7dec059051a02fa7ddc3ef08f93ee60c3807301d63d9237ec0a10dfa1edc3ee86249f6f1144026838707c60f0237fc6ff01413ed636383349d9715c476546f58dea02823f2c8030fca198a7d9c38907613ec602381009f5f0aac1bd4fad8ae212027d5c6c706651d6e3ed875a8e671edc3994fa981da3e9e02b81a102293e961b582f89f47077c137477b8ec21dea7d0cf791e8f3d1c4064f9f83be07fa37bc6f701413e761ba82f89d9702842408ecb0de93e6e14886449f333e041b14f9781ae0ac27cac69905f108b617f822c9f270be41774f918a3a126c29d84f89f1f14ec58c4f8d83360a3c1ab4f8b85420d8a7c4c32d06b93e1e408874f90061d3a7aac05500763d527c2cf791f070ad47a44f0180aa00ec78043cb80b6119c1c483ca812301e406b826901213e063f887669eff1aec3f7880310011cbe3f0872e9efb125c26d851f1ea13dee3df85769ef31a0434e4f7790221ea640187a89eeb187432347f18fe61fc27b9c6fd01413dc624485988f37200c3cd4f61856a0b1a366c6890a821b32406c2b505891cc6407880d1e951c9e23580be8c3f014437d87270142187c106422f845e02847b087308fd707542eb820c8e4b1fac3924f65809e02847b281108e9b203c3a64f6f9e8e1a7204ac07901291bbe3fe86ee9d73198c35d8eb90fc51bae37586cc8123010c0484f6d8ffa1cc27b5c039007605da372c77b01421b9437f46f98df202823bac7eb0ee93da61c384b507893d9e03f8465017d1c063f587009ecb1c043f586f88e231f6c3884f6380f2024a387c7fd0e1d3d863fe86f68f0b1c443ed8784829301ec0a44f5f814e0ac2394c0d300c51c0e38187db0e4d1b8e371872884131ca405086e30df90806100801504113d762088068829701ec07a814a80d301540344f5b802e3d6601581fe9d8f00fc7634f578d961bae40686eb0fff1ffc35d4f5581b6018a7a9c07b02953abe3408eae9e6318c436c41e99e621d320f3c1e703d219e27a8c4a50dd31e8434f86e90fed3d3e29481ab0aed3d3609581549e971a0479a4f239e461d327a4c2c71e8f1fbc3a1c8030e853d1679785748dcf1fc4373876706b93d0e14f835c9e831a4433d82f70d4d3cfe05e85648d531a4433d82f70d513cf60d9835e9e7715d479cc79b10061ef279bc1af06bd3cd635786cc8e8b1d141af86e70ecd3cce4068f31901e1d02774c2c70d763ba43a24f2f88f219123f3c7e70cc53cb638d879d8fe61e723d3c7a7101e1c5a795c68d0db11c36374870c9e531ebc3e187549e4f1e64792c80f0f4d3c8e40787ec9e43038415846a58cf61a9278fc1c10b311e9640787a49e3b1c6c78dc7f30e893c6615782a7017d3c5e19286c29e2b0a5411f4f138aea1efe3f887f30f7d171e33e85c69e231304787c49509453c36009802907613c2e02483b89e1307840ef83189e0f077c131823e9e0b0cf418a4f0380aa3c0606e80629d8b0e447624eff9dfe31d41f08c689dff3bcc63c83e518cd3bf6080802704093bee18f83189df3029c055855e9def0c8c3614ef5815602ec0e34ef387ee0f7c6364ef180b60f2a032c05501b60192777c7771ddb1f6c3814eeb8d761f24774c7f310093b9e0f081e30cf13b9602d846d07953b8e346855c9dc3016c352868f07a53b7e322864d05223b7623b80be9db703cc2504ed988d23b5276bcd891a0e12c46bd4ed5832e157a355c68f0d553b4e0c981c69da3036c767c05500c5073e06d8055082201920e4c1cf014e0722356c4e50d593b3602a80dd00cd3b2e3fd87909d8b01fc23684308b1b16343614581832e071c2c086c28ac301fc1c58ec48abb158405d855c9d930154233840907993b1e02a80df081e0192762c46508613b0e233840907953b0635d835d1002200c3b24ebf864e1b0a75ec4f71d771aec3d38eb9901e1ffa75bc1e5047d3ad634e85bf0fde1f1e40187c69d670954758c6bb0e761f84403448b8a3a13e2241c483091602fa757c69d0d963ab63f68eab901e2032754c685099e1a7a753c6550589) (ReplayFast.packedGroup 6 0x95a2bfc449123e15542ab88a30f5a1cec40b806f00e201d42bf8649053e1a5436c828f017e0ab412bc8590c36095a854c62b2095426e18f86c29147112448f909b1146421e33790a29147112448f909b20ea205c037807300ee421c41e906b1216144c4518137214e1b72835c51f20d5228e1959087107a112448f909b20ea205c037807300ea144c09e813710fe429c36b866511460c12853c6390c6e02fc84f848f0b29421e224891f00ee01c4296908708f2122445f88e1073e111c3c5879d1e2223d2852c639017d421e224891f20ea426c2ca81a7214a421c7f050a58892247c84d8665214718ac36b50878656112448f9075213614b4843890b0a2601cc03880750d86055c185871710fe1d3418250a19f020d7a84fc1bf037202fa451c449123e41d43a7876506561b443618647064a0a7c1ae88a2a13701cc03b85390aa2242c47a849b09fd42363aa883d0e3e0562843c07300ee41aa83ac07300ee146c298909a8893112435c9075210e1d543d7908d107a01c438f80730356055a846c07300ee14cc84d5087a11a24b4224869500e601d4470861b10b2168431586d90c220cac11c9086a13741ac485509986560d7a846d079089141d6224908d213221fc83a883d08921ae403980750cfa426c42c8ef711460ad483b8307213b1d3438b509b96de112284cc695213224b433e86c30b4218ac30883090db14266224861910b218ac18f82390d86199c308508f8472184283ac44920ea423649690798c2e238283ac4490cfa1b0c193900d90b22dbe30d88e0889341e42b4807308924234485900d1146423c43f90750d8619ec49c84d3213241dc41e813d09d62dba84cc71b0e421fc484bc6bb0c9e1a7a83ac07100ea41d418f871d10b21cec84ac1f304b1424e2d085c8a11f1acc0398075211d4246359908f8ffe0ad43a68306a11b1ac403980771d7641aa845c6c3064221fa844c2390625421e182887e889301cc03b8071210e20f4299890b11c241ac31587ad0f1a3cbc2245087a01a228c83b871d0f1a01dc03888e1089211e4842c62b0c89403634a900d10fe0cf483f508385561922806c6b30d2a01cc03a900d060a4206195907f8c561b6283ec87f20f70ad418350798a4e23827bfcf7f0d3d1b4e3698314a0ef01cc0389072a0eb0c8483a8529107941d60398071064220f4839c1af02ad41c63f7879b094941be3f8869ea0db11a424780bea0d7125c27e5069802607fa833c38908063bc2832c0451ec5418e17f8334a0c3011c1024eef832e038c7e647fb809e12d43fd8eef0221417e33e8204a0bb169c3074e6784f60d6c7b9875d0661398629a817899e733cc73383f31cb933ce1ee83e71cc1339e67985d719cd416e0cc80f5028941662e88620a0af0104083505584ce1b0a829c04501294146209806a9fdf16bc7f7504f89e6157a826c4690ac9410e0709042a0971a5436b504989ca0be2823c395072619e2822c027020d410e0208168a0830e3c1d8437386e61b0a81fc28f01c20db4158503d88aa1bd281dc36f0d8540e60208094a06f18fc36b50358b42171a819c62b0c2540c61ab8321205d3f6602b8fd8a057035c021902a825b0bfc0c3812ca05f0aec18c433b867602fa816c28f03463f3a815c26901293b760d18edca053169c30a50278c5a02fa812c32704e1408e02583b0a0430e3c1da42e98a561aea170c2e905c219e280fc47307a53b7614e8edca03b11cc1e8501b8b42185280cc19f1d5d405e2398ef0a02b05ac0b686c2a0270ad41805011887e021a678cce70baa33c2807c76506b940363a687fea0170e2477850098cf61b0a803c4b5022140161c483d2a00714bc7d650018b9e0f4a7ffc0431ec53ff601e8ece9ff717547fcc383078105a60b48f629fef00e47b14ff5891219327e2ceeb0b853eee14e80be9f73036404a4fb787120ed27d6c6bb0eda0d7a1c7c38f071a19e27b6c1890de9024e02180929ed300ec7674efd900a1f042ba4ef3808e041a770c0e309211116222878f10093abe0768114901f1f8c78d880c90170f5427747599eda1d62179c04301290bae175867105e51bae35786ea8c3f0a1c30f480988b23eda116c0750459201e0658fba900711547d6480180ee3f123fec2851f711fae02987ea8ff7116c7b447f38d5e3aba3f3c67b1dc11f860238efc8fbf011c0ff47dd87f23bca3edc04702151ab633d86ac89ff1ac427f44fb8d6213ea27bc6b109ed04b6039812c811301c4044412f80e604ba099c07302650f0602983c0810b01c4042442580ee10921dfc053077d0f1602983c48787014c1e1413180e604c2106c051041904460278110884701dc211442780ee109a043c071010d10a603b84288d931abc36443018d660c0227ec6b109f913e635884f889171ac424543078d660c1a182c6b306090c0e35983028d971abc36546cf8d5e1b3a3e9c7f30fcd1f263f987d28e171fcc38547c38fe61f223c4c80310011dfe40187888e6f200c39b471990061c6237ac7fb0de91dbe3fd877e8edb1dbc3b647578ede1d5a3a5c76f0e951cfe3b7873e8e431dbc39047c18f861f023d7c7c30f5d1e863e187a08f1f1f0c3c7477d8f861df238fc7c30e3d1f563f087d48f1b1f843c647cb8fc21f2a370c80f0dc11d863b087de8f731d843dc47978ec21e5a3dbc7b70fb91f5e3db87d68f6b)) (q (ReplayFast.packedGroup 6 0x469e10d82171bf1469602d80590c6217ba8d1c59f0bd9468605b80a50921467e2838430a22f1afc88b519d8c1618342f3519b8576466618f8314a32f066408a517b8a6605e201cc03922f53d7601f8f5ca32b11d41e64dd59baa086c6e85193817602ac0e651918c7a463e2d385e6a31b0e2c218518b8d2a1b628c4c50b1ea5461e27a81329f6b063c1448fb4a30b06140758110a3070e6433c518184fe08328bfc049076d45f60c58110a2f7034c03351798366428685086a0a2ef181c33c509fa13e458a8bac11505e920f618e883c9f93015c7e4517380b2084c01180bea2e31fbc3e385bc8f4f1e9c0ab5155810645528b7c68d0d4945b618e86c2a2d718c434986d6a2d300ec034516787462384253865d0cc2170c89882c691c31e7c3d187cb0e9623828b2c65f0591447e3298655223d458e29a8594a2c31a541a186daa2bf1a0434d43078a4a0c1a81cd03902e53c1e2d0901b1e0e183a8aec59f0b8d1e3e3c787cc8aff17242e3804b0afd456e2d082330c21456628e853f09ed455e1d583ad005945560ad8f2d0951454e30c81f50542096a8a8c045013140a603f807d2051453e3f18f1b058945363579111111512e63cc87a50971452e29691209e631a4c79851498d1a1a9a86fd0df0aed451e0fc82c88cc7198c8a2c7a10945450e03c8021002201ec0838176a227186c88951418c3a1b2a89fc6290c8d44f621f84aa9a23348c688814f192144a62989128a277069c0aa513580fe01f489a5139858e44de3a587f90d3d44d630b901b10ad44ce03c801100fa008c1028270a2631f2c3a3512f864601e403e82ab04dd44b668e814f1911423684686baa2571d0c406512980fe01ec2a885149f7f149426988050fc61e847df511380fe01f430c9112a24f1354892c4970949448e296852b1055448624a84c50949447e252911d858e446e3a587a2a23301e4010801100f6041c0b75117a0be09c288ac01100460812889d01b11bd444603f807d2065443e15a8ee8a21b14fc27c47d38fa6204a856d0ad0fc5442e3d584a2a21318ac32441e5852607941095107851a4412128c7430f12094416541eb83d607b433c510583ba084a881c0e106ea0ac2880c5d7078543fe1138e36a1fb15bc2b98c76a1f71a1c36550f981c243de0ca80bea1eb0384879c197017d43c66b183ef1abd43be23a83d0a1db0a2c12e81df047d1cc639887eca1d70e941cf88baa1d310dc2198c94a1cf327408d8c829eef3ddc27c50e581c6035464d50e389ea108a870c28f0561437e3e08804a1af01f414a80bea1a303ac64250cf81f63d4a866c76506bd42be025802ca12b1a5c33c507588c217441e0500d817a02ac109801500cd24f6195822b0625247e06b809491eb3c6c3b3483d866e0aec18948178b3a16fa223c495097e1292183c495097e1b34252879d1025042e34886a6820b042c009810484af111c48f88170e421f14183883d04ae24f447a89398a8212fc7a74817a19e0c1c86b883c888f433c183883d00e601c4223908d0f61111e49c8447102e01bc83a90d11ee124e68678307107a01cc03884bd11ea12540ac8f2d094924b619586cc860f24b449c830716df1a44352490b8736128a43fc61721b10c1e183890b097a216628f90ae860f0c1c299900c860f01cc0388075064e0c8442c887f056a0c1c3a9873b16de4252783c2971e0d42363908158a01b24b4804893891c30b2432f85c2917f19ec75f43b98d5e1fa21d7c3af002e0ee22bfc38b0761111e45f8447125a24e433d90cf0d862384806807300e215fc193908c91c322fc86788f5092a13042528257127a1abc3d5c7a11009111e28d8447123e41d429887ab11c2242c3ce839f0f17125c25444478a3601dc03884d111c211ec1cf84470f161e7425550878a7e41e628e8576925b24b43f790cc925b421c496907904ae24f435790cf0f1143763cd87c70b7a197425150db8a5643661d2844aa177151c27f5087a10e2382845c32d0609421e86687ef0f52421c48f90750e9e19f485d852f211542ee86687ef21761ea4843891f20ea435633e86c2a1771d3c12b893d0d5e15fc85d8788a10f435484388e0a1af01cc0388158a1ab43343f7852509a61e6c25186610e8616842e481ef0589434e2a084c90aed43467fa848901c216440cb8ede871b19cc2e485c700960e341d850cf8a562382866cea911e9432e85e90c98ea23c6c7b050c78cc20b1a862c2391df53d462618f50a11720f485e908aa1870c8436150c18b42183a85fc66b0d8542f6039807520f542ee30d8858a1730cac18a50b38a6642ca85bc71f100942d63cd85410f7a15d2859c13d0a2542c6340869f0fda3aac364861d0c8913ee29f84faa15f01cc03b906b092e1eac856c79d094942ae3308306a10f0e6c1d29035125941f6340869ea0ef0a541ab4fbf8fe21294329869e9d7706cc2bd48a38b4a168c01644498a5241da12bc449123e095c48585310aa2228c3d8875700e601d48438fe10c56144c19586d7060a19b443f83110c2115fe0398075063e41f212bc62b04ae23821a7c2a51f7d095e224891f2152155c45186b1102e01bc290857f04ae199433686c31d76186c42c86110466097c836864884af1b641958449123e15542ab88a30f5a1ec43ab873b102e01bc039807100ea0c1443f834f20da02fc32482ad053e) (ReplayFast.packedGroup 6 0x1b9c3504bb58b06413a5d3c6290bd52cce286814691df1624361484b83fe172a405c4a10cf117be337867705e9161e2f783ef07ea3a522b6c0a5001e02520ecc5350d8505ae1ea80b7014a05ac2488c510ada016c02a858703b231622c3c26b18c60f5c63c41d998ce0fb4636416b8ada016c02a816b1d362f6a0b5c16b18a215b40ec801b001e162429a8103101509ae1f091d083b331442b6858703b209ac361480b80aa47045ef458780aa006c0078107165509ae02b80550b0e09ac5fa458780aa0f6c74d8bd884d712d405a8055003a161c1358be5178a2ccc8e591f10642312c11f8c4084d7003c00e826b03fd161e25a805517ca30942e691f1109607e4477456d8b0e0fd42b6880a9667006c00781009017016c74d8d7c8b0f15b4628805b0b0e17be74083fb1d05161e1ea91a100b631442b6816b00ae36842c78dd88adb0fa41f183dd18a205ac1ea80b7014a015c7468da30922163c08b8dda89bf35dc26f8bda87cf1d2c165416d97aa35841f18d6282d705ac1ea801f0036003c0b6853507620f9c084856c8adf1a1434f43e78036003c084805b00aa0f9c5ed83f31ad90f9e1f383d917b105b6599816c8adb016c02a8be11af20f746b9416d82d6076402d85870ada05b45d38c1082db02cc052816d038d15b600d800f0a6a040a0b5c1d902d615bc5d3805b00aa14e402b8c6718d22fb42b684af0b2223aa2b7d1e900b6131a0b5c0570bde15bc1f483e71b5a0f540ec85ef166615bc1ee83e907ce47ac29c8d8b02d6163408b8de48adf17bc02d80590ade39041fe8e448adf07642b785ef166614e41ea805b176a355c679816b10152ed610d85ee966b3d2434e45ef8bde2cce1ea91a08bdf01542f78059187215bc624821d18f917be0ec85390bde05ac1ea880b00b6015459a83e507e231620b5c16b0b2517be02d8055166515be02d80550ade17bc599cbdb17c20f945f245ef8ade17bc1f483e71b1517be02d8d7907fa35f22c3c05b0b0e17bc6bc83f91aed17be1f383e31b05161e02d805523a62f6a2b7c1d90a72015400e8b33176a16448e5816b0b0e43f45f884ad07be23ac2b78c0e8b0f47a402d85ef042e161a5dac53907aa02dc052816b0b2612425d3c05b00aa47a477f91f507be31e2599c3d500b61b0c89b8b3323ee2ed41f98ba6a3ef0f741f483e71d1d304626390fc97e3015c02a8c1118ea2fc42b884b511d543f629c805b00ae01546068c6921fa2fb425788eaa3eb016c02a8eff18f947ce08b8daca3e3006c0078327020147be30c81f923db0b2c89885c4a3d744dc5d651e987ce0fa41f18ea0a397099c3ef51a98e623de20b5c01b001e05ac0804c41988209144254b3580b6015463683d918c52cce02d8055166e2cd41ec8b32a26f007c007867d0769449609e82bb06293a6634a91a89d27147c89241d99d36076271fd1371ec1363632a82c698a30f545f1c01f001e0ec22f7c05b00b239046288e3e8b0f384c1fc8e10898f131c1fc83fb1d31131e74983fd1d29076602d805503b22f6c2638d7709bf0fec6be44c783b2131c02a805b17b635ec05b80b31afa0ff46bc85831812248c2fc85ef123907661ea80b7014a07641f183e907ce362c6c38d8d0b0612420ecc05517c60f540ec8c0909be13bc5f041d980aa015c5e38587179604645f0858323962f7a0ebc1d903ae1b822c3c5850b0e474e5f083df17bd131e2b484c6a3a30f6c62e51b78b3e172226ed1b71879131e1ea80b7014a474424884dd181201548e984c718e9478e3c08722a3a313741ea80b7014a016c8f491e307fa47442488e92a3c70f5460484c723c547a61f383e909ba0f5460480b7014a13c42488ea0a3cf1d0c16545efa34a15922f5c5ef0cda17aa8f2c26703fd202e00f800f21aa0eca26ec4dd07f60fe440583d523c7302402d84ef1d31376608b8dd8a3c31a0436444dd98124784263c4dd098e23e28f0c05b101601548e98c68a3bf0dac0e6480b981201541f083e307be202c63e51a58d2646928eec32d1e95476e1908356a3b31fbc8ebc743058947560fb880c9f073e0c35051d387aa474660484eea39f02cc05281cd237d47363a28f60a397016c02a8be507c22f6a8e4c79b0f7a471e29285769b4f369c08b8ddea38b0ef463651c386460aac1bf51c180b647041f183ef1ad9470602d805517b60f5c5ec51bf80ae015475251bd8a3a1baa63dc325236531ae2998ef698a3016c02c805507be0fe461948b9a2620b1226fc8b911d6137c45948b98996133445c4bf380b6015c02a8c7b17e612c46354beb98a204645f54ea597aa348c08b8d009d3b083438181109d37006c00781069c9b02cc05281cd064a071a725c05517c5302660480b3016e159400d800f020e01545f18e4b0036003c083821f1b19392e02c801b001e041c6a64e439d36392c72185d11c993a6e7528e9b0ba63a72752c5d50bae3a928ddc35d23731db440a51b7842a312a8d6c743058d306610e8c18981346b48a44c07980e08746044dcb843e089c6e551ad8d1a0bdc8d651b5863a0dea429c1f303ee214a8d6c01b001e041c05980a5039a46a48d691b0a36714cc36151b180b201548d7cd2f1a3e087c5e551ada35a21dc4758f610e921e84890852b11ad35766ae8bd3043e351a8d6c1b30a4a225443184472357446c7b051a980b2015c1a682bb05e9))) (q (q (ReplayFast.packedGroup 6 0xb0c016532980f601e40bb50978ff2425a993c65b0caa3dfa992c6090cf14c8e19e86da9e673ccc16350c7a18e13e2990c32121a94c7e0de837aa37746ec3655175866e0aec8ba531d83e60b12912c4751de11ce69128738a6370aec1a68314a6330aec1a68312a5a31ac496853178f124c563b28362a62706bc988d2ff02b54c3e2a08574a39312fc8e4530d86563b02985c24b05954c260d590dea60f193c32d9138a3af3de475aceb50fde197c8eb48b98caa22e2982c61710094c0e91186a0a60307dc16552ff8e361c8478d86bb0cb60b1a97ed131102d496629f9258a5f7149c28e8acaa5f30a3432352f7a5ee148428e8ad4a5ef2c142938acca5eb2c2c28e8b16a5e7151c29f8af2a5e34bc4582852313354bc628e852913294bbe0308122a5db19848ac52eb95a2148458152e98d021a1457652e78d061a1457f52e58cea0c4a971d2e30a4e14a44bf52e395a214bc4cb4f4b9e9642e609290b8a5c30a8476052df8cf60aec96ec6910cf11b9e373869c86370aec18d52db8c321e228a2d1450f994b6624b849515d54b5e28f852b15954b563db87789e5f1b2479785749d4f1d2c75352d38f861d9a968c49722154b3e1d290dca59b151c57752cb8a3e14ac2928ac8a593020c0ad52c78cca199c2f352c5a23a12aa93cd2790f994b0e2a086c8a58314ac3f44fdf82820d447ef8512a57f0cac7a152bda2620b2a7cdcf9b0c9929a62238a68a5771d9c3858122a5731a4427486a4a56f130c26b8a98a55b4ab440252b586424022959c8f505954ac678d879d255f48cc16452ad8f424482955d11d22414aa616582c70cc2195425485b90d394a9e14f8ec0a54b1a3436b478f88961e3c2e152a389ca1a92950c4790c3a192294fc29f0c954a7606e82b0a3eb14cc19091f4a53712542525183872e460a94cc3e70d754a5e18e9008a52b07e416543998056005c1cc52938106112a948c6450c8e0a34947c0e505614a362448644a5170c8409e85130cd21b0a944c31d05760cdc18a484b9d6209621ccc3990716212a943c4d324714a1629585250a5a25f2941c61d053e191a940c7cd0f9e1d2c3d0927ba4f60b2291cd11f247149fe136826f00863d8c06c864ca0e712fc56243618e421db40d7831f1df60c4c092832b20e60d84040829f04dd49f61d2880524e60b1c3d0927b8cc212a2797c61d1e5d49e63d084aaa433119490c5277893e050c289527583ee205a939c7490e961e8435d8659095130e630b8c38a4e30d347f0526fa18e12a28e4c5412392111a3d5c7ab0955494e9298b16a4db0e94935c617221549a62a090dea4cf105401f841ca05f051c81751cba3961b6a932c2bb06960c4a931cefb0626066c0a352619dd616fa796cf2d088d497e911869ea4bb06ac4b2525b8ca63cd292cc54115cd41be340906e918305ac460488d82d622328c3c685230d495e0cd8356a4ab00a400b81069f333e6434f5253897e2be2928c2f916f9493e33082c4a49b0d3c32441e983d2404a887c6b3221d3c8e1968f791e46404a794cf2920d5492e3d087cca4931a4c2f85247873249161c585c6a48707b40ef85c8a41f483c40952419e661b2a91fc2ef247b066407a8146a477134c7bf52398d3e48de3f792358e861e6c8fe52338cc21292918c1ef0736172a8ecd1d90d41482e357920aa45f1fbc34e4d8d8f121f8c3f78f1b1b1a1a72916c1af02b548ae3d584a8a45308542ed52278d1e179a912cf1b0595488e8f387ee8fbb125c8ac44c7898e1f72910d2030951487e29f91a89fb717fc7ed521d9e4a1eea90dc0170409486623886489ea312547a85217855209ca3dfc7bf0d41485683d81e91019484e2a08576a4230cb45214f518d0a3d42907c7f11ef148360c880bea4171e243f78f78a4131fbc34d520782d6208a902c4ab2407446c16552018d1a1b6a8ffc4d109a612fc54f41cb8322072a8fed0c7094947ee35786811efd461e2648f7ea2ab14b48aa517989c245e261cc5f31871375606d806a9b97372c6ea47fb831a1fea831c28120c5416623090589013032c4044f4988f23d22135c3e904d5449e28f9126a20306248c3501188c24402062c0c5202143e614790f8a177126c85d44fb8a3a13ea116c2810459200e06788029003116440047eb85061faa6ecc4511bb135e60ce8d7896670674599519781ea465a223c525088d3c1618e8f049d03067474051358c3644d28a6c6b322993ade1498eb6a3f3147429388d2a3ef213c0fc891aa3eb04f48f5c5130cee0c628f4c47723a70a5c05f51d18d5e1ac448a51cb8ce20c4a8e0c1f904b146860e09162a3130d0c8c551818bee07d430c8816a2e3009c0098204a26f0dd46aa50fd88ee068c36a8562a09f07548c0504b8a3e14b4295897a9fef1a2c3428689164d3d3607280e10b2d3d261f185869dff1a5c2cf85e6898f131c77f47dd898e31e43ee8c7c898f47a42634e83874a2b7a740c0fd231139160698ff69c83077c1014ddb8a463d326ecc3850866108a6d6c0fd0a1e3d4a6d1c03707da16e41d44da1a0960d5a6bcc46f0a1a158a6abc1f303ee25326aac0e1038a07341588d378a6a3afa679c23904d931a6146821298a335545ea8fd11a6d312e03580690156312600b8ef09883185c2de4c398d0616748b8869c9823134c26188ea981f147c24b84a297e31b24756869e97db) (ReplayFast.packedGroup 6 0x510487694009fef3fdc92254419cb64302a1ad1b70096167ca1a5241865a4904406543f85ba19e2a1ec5fb14a1395e2fd8a9c99b7381466d82491cad501ea039320a8770ad4a10543986420762895c1f3225550de359880ea86b3e7ca19c6290c2150c60f7880ca85f08ac809542d80f601f418c542b865a44aaa14c32d26714de62929378908f018442354278a4a14ac56b438b80fe0e2aa12c5631af2508e0d18314a8430cb4181541f8b4215fc9ec541d8a4a15eaa0dc2f91885506601e8068a82f028c05782b0a75704ec9d554158aca1452248c0bd0921504e14582910c2150462d091b70c5243b4308534da2ba4d348db540f807e01a29abc0a726ad4f662d085c928064f62a06c0b91ebd4fee84993fb28133e7c9adc5a12805124605582b0818b19f419281d9092100d601a80c489230c9433e84910d85078633a81e126b51246a0481bd0922501aa04c3250cfa502415591c306f6168416b82cd071a19e2a05c19b1ea5502684990691de6424c83494090a660c94134816f1ea6066c1bd90ed27f541a60139068a8130c94a0382ab066e0deaa03c5a10a66424c9fd94059f3e500e02585c687170e2c0165401a43210c29ffc4d309ae2852682cd2b17c2045c68253fd8c461d843af53fb8b42184430a862d073210c29fcc2ab04e512461558490a7ef0c9486a53f5872e10c29f9c5a1276d4fb69798aeb0a822c123a2c74505894e660b386c2a3e73fdc9cc491f8532084a134c269123e4fb402181ff0b4a171a6f2cde523e631f29f8c32d06bd4fbe3d6873b04a544ae8959338a7b71684860861503be4f6a134c67d064e0764046891f04d217329f6c91f0b994fae7368e750d8e39e29f4c1370a2544ae895876484d309a424853e78d2e4f5c33c53e581ae19329f1c61b04b54f862fd8abaa34f07cc90a4c439886306c8d38deaa56f138495b53df83e620329eec2f1279f03e433c51eb8152029c1ab491f808a4f3c48f93cf23d619329edc6150c5e08fa9ecc5a10c2a3e7c2e453d7857a4f5a8f5c0451f71310e8f58c42a76f4edc30853d7857e00b29e7d3cf04d20234193867d03b21246248864ca7ab0a6c1094491892211ac3234ead8d023ab29e9c6c90d9e1a1c523832d15052fc63408bf0a7a3194c25153cf808a168a7c3c32d1e6a3e1c18251eb8442085461645a38b92168c1d84e5b8c524edc11b8233067616849e785c70b9243b472d864d125310345b749139252244c29d88fe9cb7396c8f585c6a743136c9d051eb84260be49e891ea9cb7084c2e38e5b27a33b1c3264e5b85f2315472d821b1c6d4f3e33e832703b218b49db833b0b42424c87682650b8e193478693cb8922029c0718f531de605ba9e4d3c927954f3633b82eca7972af42688b1ea793135c2698ab09cb339b472c835b1bad4f1e19683009887388c8d38c42a78b012408353c38a6a40229e0c0f101e619e29dfc2bf05d94ef60ca8356a3d747ac711821f18854eee7a9816ea773203419681e8a76f0c9c2d0867d0c2a11c42e3838b236610c29dac5fb12394ece45393b18bf6228243bc8770a8221ba9d7c2b509a647629d6c08d02e94eae24f8512a66b0be499a52e78d3a3de497352458d062bfa8f5c21d044e30b219dc3270b4208e4308833b241e04f429991eb062e0a7436a81a32061483e2d082390c2218542389245086131ae90791e0867719f463582390b421854308847100fe10c400f8239064e4e9c19c8317026a18bc05f433986720cea9d4c5351ded4e9e193808d055209ba4e3c9e1099a271a9d2c47308394e8e26c84c5153d4e862628a66a73f135c26189c4a6a7125c28f9352a73b10749338ecea3af07e48eb539b827a145a9ccc68715f94e5e0fc89faa72b122420e51638a72458a9c9c6970bd14e0e1d29382a65300440839328a72313947b8538f8d224a8a9a9d3530ffd1cfe39f825aa71b46e4365538b8d1e4a8a7bbc6890a8e126c7bb86c8a713204436553878a3e14ac566538586420d4409a8314a7070e8c54953818aaa1b729bfc535214e1b5a7a5cf1906fd22e645c85be89f3125c3f787ed0f523aac7a584f8a6fb1e6c797506f8d9a41bc409537b8d9a2be29bcc52b15a94dde39b876495a314ac568537583f2425a9b9c63122d6191c81686448ddb1dbc3765371a23612a29b7c3a507462a329b6c6890936151c7bb8f34a6d712f435253698ca6122a9b3c4d524671f8c774879d24654d960fc873904b11cfe39f87cea24f3c9c893536391ea0b1a9b0c46f0abd4d7e2fa8816a13306cc84c535d82e6415c0ba535b8b8e4d6602581fe8973125425c4ead8d3e3ab43655357817612429aac7651f153cbe3de88111e5d4d4e79284f8a1bf06cc86f5045802a41129a8cf3b181d3cbe34485411e5d447688e9126a69f455c2e3534d80963d667ac83b0a6970b4c18953498d0e2a729a3c0ab0ac94d163c488110d913c461cf8f10a68718dc2428644a473136c91c53418a721b6a560c4c315814cfe0d98362a67b128c3c6879e9e273c4c34f533b802a00ac1d853279efe194c88550958cfa167c84a5097a12e1d2c99382c4a21b125c886533985420d7200cc07b00324cc299bd32b062547fe8ff92b7155e13045795335822a0baa999c46f08e24a92998c315062e01f4995532f80f601f418b532d89962baa88cc0a3015a073488c532b8582)) (q (ReplayFast.packedGroup 6 0x3f367e0883c9f77244c5e94faf80ea01cc6564f3381be414276bc03d0b8e08124ccc3272785259e4cc81b312cd3ad601d8106933b11b41c883d292d7267453d81ab12d526760d981a913393a6e96a86208aeb118c22b85748c4f118c3134e998a6215442894e978c5a3eea45cce970ca222e274bceb50d39393629d907893b73a5c4ee85fb0bfe180c4ed89d91386167c8ae91b7075a3e7c726447f88a211fa74bc9d31d2e1a447a092a31372275c0d984c5126e111c8e489ad0f36277c3de92710a72471a74bc9c30bfa18044ed934d13b139c6264906e9c9b50cc4ed47d38fa63cd2725c46f086139262d385e89bc74864316860e9b5710bc2884da38a461e226cfc3231f5d364e025838a9b1f130ca32907c9b13015c99880f5005935ee2eb85d31ce135360c881449a5b05840a34d078866368a67fc0df00aa068c7e64c1181b616625f9c07d052602fa5f3c459070e0efa0f6c23f03da183a5d3c0f516650d9e1b386c2928306348034913822e33fa47cc5a10c2123ce3158646910751b43b2456b8c561842181c30311ae15ac44188f909c23a6c2758d648607235c2b5888311f213841818e4900b2015c489834305ea518415988f30d0644e2489c2f9110715ac1818e4911ae302429c86db1d36452444191b10a7206cc8b08894910702cc05291de90c7446c223482d86564d022b5c56b0a720c0c60488d71d3220b49da8882905b24dc46b456b86064584181882d11ae244c2b581b31d32517443149378a4a5172489c82d014a02cc0e6805b0036003c48984b5020e349a489c82d014a02cc0e6891300ae01545f3821f1b25244e02d805900ae363c25a8dce91ff041c682482d8606392446b80b3014a015c265882d1b3e2fcc6d581171bc607341b586da905b302427545f18b4e423a181c82d06061a6427543039d3617c447f8e49016e02cc2b288f918120c0c48948778a660c9480443039812235c05980a506060bdc44a81cd1b110c0e05980a500b2015c00d91bf239e0bac17881c728ee45d419586770a6621dc289812521920c0a2f8ce9b016e02cc2b28e4911ae24dc5d38e4d1a0e2504344805b00b2015c6bd8d4d18220dac2f882f49a0f015c7258d2d022e341a726c8d7016602940e688a7036634b249bc0b311ae029460489130a8224dc0e688ab1b1306cc8d849378166029417b8e4c8be3016c02c86750576220c7b087411d561b2430e85d70be224da608c94100b2015c17582f106560acc79986cc905b3a6c05b80b30aca235c02d80571d2e3b5ca3d8e97182241f43f7879b0d02235c74d80b701661594052805700aa362448985251a0a071c71f84a5029a124c4164c11982251ee74b8e9b016e02cc2b28e4928f61a9447c547b91ae016c02b8ed78a823b5a74bce4911fe235c26586a51d2e2502a3cc6770629367e02d80571b3e39d42588e6e9e3b3c740aa54778166016400d82b522ea21daa3ad1b927e11b4e338866f027a42cc19086d290df235c4538c090d1a22ac2a08894905b20b4859886ea8e703441b15471827a51be1908314a45f10843074e4991ae3924270922ea8db1d3ca35522f816e02cc34a8565245e392434c801b001e041c2758d88a45f1a54917546b856a0c0a917c8d71c9219fc91788ff28d621dc15a946ca8d748bc48985391c9219fc33790b328d551b62709138a8d720b446b80b3014a016402a801b001e04040e384e103562f2c92f82171a3d51a630b9186a76b132474bce970add4eae30b920aa45f235c724867f09921a7c74bc7ef0f36111a724c69511ae1a444a08ba7016e02cc2b2852511f24eac02d8059245e392474b93b528cf20443cd9120a76b19fc36485d70d2e24da917c69109d539368df8e4d038e3f6e299900899fb0f74746491391ae244c2a0853f11c92e9e4a0854111f1248e7758c40923b14b425548eb8d660ad437048d78166029402c80570036003c46b8923181223ac7a081cd020e46c45d3891d19f92e9e02d8055096a045c5ed491d80ae0154684821f178d235e5d3891d0d064ed446b922e92330aac32348d78f36235c48c85a128cd235e5d3891d0b3a1a0c46b86171fb5519e47585c70736235c608852b1e1d51963f794638f363c3a5d3c05b00b22e9aa30c05b00b2015c34b842b0cea0bd2844c31f2111517e847823925c94eae60884bf12454e6e2f293d4a0c7061c83153158a664e6a679c31f19e54c2e29993aa9ccf06047334251a616093e35a824f04a24c52985c7890fc61d9478d930b06c50a8e15482a3017d51768d59120a8b701247868102a8b31a3436b829d2401515e9b98f309e2314ac788545581c61c9aa29cddb1e3a3d82852c637214951462aa9036a89f0a4487a544d868e0d1405f544b83860dea9b1d36327e1457e0d785290aed1cc6398915ea42f023490b54498c223adc2f8544785ae19e2a20c66f0ce203fa00cc32100f601f405680af206200629e5c51f0a56295a2d1c5a30b994b4628f92d0a77719d433682eea3e71a048f953b78bc619e2922c1a306ad396e292852b151910ae34b85ec84d316940fd85c8818b507c193867d0d860314a0f8269288e14cc29a93bb0b424edc92294411cb610ac8768029279619229ddc5cd1e1a4f149dd918d28814eee05d91932775511e19d941ea88b06540b754438b4a1722a00c02d02724cc2922c533276e) (ReplayFast.packedGroup 6 0x8c103807d10d6211c0f987b3049234ca46fc01100420704080912f29461a4c03c83750bfe20ec46f885701063242468c9450a423aa446849459d5223a2499d113226a276a334c61724550d9e49980ad0146071403d807f038e14c428b86770cde19a428a8021022a16041b3837105dd24ce3498699015e02b403f80250042004403d85330a2e0454337867712660704894801906ae3e4a499c533015a008405181cd064a4ca2489c0210022041a433c0b1015a01fc03d9414906f0fec1fa8d709063087c1138d46849309241228d34904f0c74a16469380fa50cc34980b1004a0f4a410c6710cea179a40ec2b526c51b961f485868d271a4c03c801100fa008c499881d0dca09c4a5182048dcb3d0405180af05620894113804d00fe01e4037801100fa008c03d81ff128a37e46ff8daf1bfa32ec6fa821305b20b4c22c838707d2030c2e78d951bf60f040c282810dc9207611282270d223d0405780a3002201f4011807b0d4e207441082b103fe25146d78df505a60bfc6fd48218d221a9c113821f015a028c19381c51062099c4108225044e20343a487a1104e0044010810103523482410c0ad014607140088021020201e403d88211a3e348416c8912906302b405181c500220084080822500f201ec4188821225a342a418c225101a1d243d08867104f018441392a3106e111c41848678022008408081a91a3920761128227015a028c010801117a2243c19388670202071440e81a91a42099c68e4bd1815e008c4a290290425251605780a30022008c15881ff127d221e33a8886927f087c11382251bd124d60d79316926701f4a5189330bee50cc49d492f857650b2493c5d518dd243e03e807b11fb0aec77d4693a9461a4a435c07f00f201f45e88bdd17a62ef49b48bd88f6701e403e8c8d1912090c64745b9991216e464a47598aca14c428b46938d26028c0088ece8d2701f403d88fd0d260d3418d469391fa21ac349890f295a17442ea86c5015e01e4008807d004601ec8a48213040a30546148bf9178230fc0e982490f6630bc831875904591ece36282d50daa2fa43d98c3a921f02bc008807d004601ec497893b11023d044528213040a07dc4068bf7182e30543a182ff043a403a47ec86b015e02b447e890f127624fc4408f4106ae229419680af0022008c1098205185e086460e490f91fa21ac34985d50bee02bc0568023126624d443e8f4106ae227c1968213185d23f64358693015e004403e802300f60aec77d820711fa17542fb885703e6084c60a48fd8022008c03e807b05763bec103883d015e028c497885b03f2084c15888c5983230523d9c07b17f2061403f8c35070e11640128011096a13d42a687b30eea0efc1ea83db076630c2443c07f00fa1852435c6970b4e17b443582d30d4e18c447e8887126625144878601118a52ac493853f18a523f6435832b0c6201fc03d8bd7180a146433786730bda0b4c353894511fa0c1c4934c058c6221ac43c8bd780fe01ec29885170cde19cc2f682d329561a9c49986011189221e31894ae90d718c4435888691171dd41e04879816202b42b2486b80f601f418d8f41015a028c0088023040a2f5c4458c4510fa219c30081f710d64e2c43c81cd03663012622c0110046081403e807b065a311444f488b8022008c102807d00f624d44458c4583ee463a5ebc0110046081403e8079183a02bc05180210022088c62282b104e20c9c0808bd6910f01ec03e831b110e24cc0088023040a07dc60e918f97ee0bfc60b4c21863a0c5a349d029184118c63498631231d52be05880ad0acd52b62fb8932a95700940088489076e1062610c0af0022008c1098c330432081461054a98bfe07dc9118f78a94f0c7c130828f0632066c05f4e278d7228ce2ff8e2692b32564519852912ad2566291851d12b152962d0802904720b0c847901b1df611c40a18430a94701f403f901aa94308e418f8cf304e2035c7b1538d865a4e349f84883865a220c9f8549f853a1842a4ec0db0df5526e23a8fd8a933143476a48b98c2e22e2a4bc1f703e627c2a4ac13d25113f5e7eb8204a41318649045493847220f2a48c40117653ede01f8fb6a91f380c322548d891a193231ac6350c8d522e34b82f4a91308e411e8202a90f07dc7d054858c5651fe322947f0c8d520e0468272a89f14b47745423a78200b29eec2ed05e2067c9ee811486030cac180520983f222e286ed0dd2411389e0fb88b89c0711dca274df188ee11bc82e4c25833a508a26ecdf109ba30926f8cdf10436085c7014df19be20884713548183ba41828ebc6810c32475aa3fd2a5205a3caaa3ec53f23c151ee2988535028d51de360826ea8db07dc4d84b3384720c5c189867501f62ccc30a54338b4e50caa32c0411f715186314905ca79b1afc35e8172a76b19bc9e65369887609144ed534188ce0f4296ac53f1d563c949b486c8a4330e8462051df8056144c21851cf8a5a1e2268acd15192d347e68f8c8a9a57005c0334d1b993a346c0a78d2a9a27344c0a78d249a2b349c0a78d149a3f34340a78d1e97d72fac08e81171b39079e10982db03cd46fe2d094131f9d45d6192817483d707ac11f4d7d9b0e0f8c6be50b188de463283cc38709ea10a25e3c119178d41be2798146a0a307ac78a4d09822e34221e5c4010795401e2ca85392161)))) (q (q (q (ReplayFast.packedGroup 6 0x1202602c3e307be0f5c5de8c9d039e32525fec2d919212fe61698c9097ef11642298c99193601fc67f4bf58bca2fbe6458be9843a32825f1c27d01a2114c02983e1044e08741118bbd1922322c6448fd305a6321c649818117c641d400386ff0ec241625f1c27d0ef21edc82c4bdd99422f6e10c8fd119112f5e864946a97a315c46e949df8c32185c4ef4a3f89aa28fa5e1d21114fd2e766eb8c0b023636425bac11b023a33e2462c31f11892d1629993e8967743a46b84aa5954a35fc21d8c9a954b10fc2198c98818718a4322403180620aac0618eb5127d236e23a939b0bca00ac1e940c381860aac46d494588a615cc1ef8480879b005c1e640c3818619ec15582f9044a2e82482c43302d21bce3c987810849042602583b680930124084447f8cf649420b4c43308fd030e01882ab0cf64944779893e810b3b9430740318cf60aac17c8945120a004c1568031018e030c5ba8169168900c600d8021154a0d3c4a280ed16c6241433e917116fa00c415682ab048202141dac11716e902160148013089e19f40829043039a05345a28569090e02145ce86f30f2e12041ea83ef076a2e62552c905128a03b45b1801b0042199433580bb022e2dd487c82ee928b0aac49fc67b05f22d52482c013055a0aac48249338cfa19ec25f84c303ee2c5a489c47507a5241676788da91bf0ebc5d948db8cf60be459848d58f0a2ce2468c6291c9123264648e051c6e085c62a48c99192087c10c8c1a919337ac1128c2c918b3bec0cd83129177372c6038c129103078410048679e6613722b1c219043e309a0a7c56310ce02fa048c0910d221a944358583029d20c66ae883117ca086c6a74831906208745e744dd89ba220449f88c4910313741118225043230aa407d4130c5e191a0a7c46926ae1592048cb6f01221914314861d0c9a0a7c29c84bd029e40d4274857d2012203c33f86c9102220543b68f41110222ec5278a1706c60c840d4897291771d0c9804881856a46b243ec6171511203e81a86450c5221ac55d8aa1156e12540fb85f705961d1c3a487cb0f42205c35c84a48cff1a249a445878c2e270a259c6170f11053e322862d1f36193445d839b012218a430e853910d613a4440814f0ace06840d1886b09662aa4550851f0d220bd415d945d143912ce25e84b30d4e19fc2c344b3853e12f435184b30b0f1b24408879b181e2a5c24a84a689671a1c5528c0f1e820bd415d87a314a2203c50c40918c9a235403686450c52407404888d109660f841f4864d0b0e21f43518c4e90fb1914314901d0122232443e81a311a212cc1f483e111aa19347cd86450c52220417a82bf278a2f7a43ecf9b0c8a18b446a88bb10fa02fc43588da91a323243228629203a024446883e907c22fba468c8c90c8a18a480e809111be0f8c5fa48c98c8a235445d862d1f3621f443581a111b602fa259c87d0c8a1934314901d0122235445d88df07c612cc62b88d11db912ce32686450c524074048887d0c5a3e6c46a88bb21ea237c1f18c1302fe033c59d8453053e220461e84b3180606741a788c900922f92259c28500a601cc3fe86f9077a12cc25b8725041a07440eb872b0451237e43e86450c5a3e6c32688d5117643d463c8de111be3b7c0d081171b51237e32688d511a30ab446848db9faa053c2b248d58c8a18a480e8091110e09ac4578e8d07ba31e2457c3e307ae318a2c3c4c701ba019c01f858707ca0f6c1f08e888b0f161c74683d91d41161e1eb83df1d1d0246048887d0c8a18b4326888718da161c45d88af069e2346464804b21260eba464c3af1eb2424a45dc011004a528c1da48af8122221c63681a1032e369a443c7850c9902463268785012101b606e806c8f0b0374035409190fa19143168f9b0c9a092487a886b0cf6131c4438c67181a0fb462c80910f0a15742b38c4d207650344cc810517b51e16274814f8c8a18b4326887d0aa60d3c0a793d9075d053e30381318afe0eba048c57d114a3194228855d09e614cc28183af17fa424c80d817d0096024487683b117860bec1c0814f08521e14098488790fa19143168f9b0c9a092487a886b0cf6161c1fd8ddd110e1b0c2be88af0ac6068408b8da4915f14cc78683af2126012c0818d76914b140485848878b0e0ebc849804b267619348f290929103441c849867b0d221a9c10982cf002a408243ec86b0d221a9425e816b119222cc24a86af17c622bc81a852b21d649ac45d486ba2de44443159485254a191429c85831811216e20085c690af0cac953480f8eda3e223b3c08326211a4e24a84c309490926124869300f201ec489816f22451a4e91c869286cf34a468c814f1935092605680a3049207341b383b3910e209a1b3c2490ece0d9c1d9880f11b6147446a480f8a42149c4824767815a028c12481cd225e24ca1d9c0ad014609240e6912f004600440ff83b3229a1a4c3b381f30bfe203c43e4767a29a46dc3b34847856a44723b3c6930bf607cc407888087671a4c2ff85fb10ae46dc42d424986ce069c34980ad014601f4a518249038a0ecc14f91150f6624cc4238321229a1d9c44f85f3286622923b3c363262e1d9c3f888d0908f092405680a3038a14d48a147b380f201f481243b3a9461a4c7fa86030d2617fc45e424991be004401081c10202528c8978ff5002200941d980a300ce) (ReplayFast.packedGroup 6 0x276227847508ee11c464b8c9f20f23262028cbfd1916014407a8c8500e6027c0c3809d01ee1174227847508ee11c437f8c97193e32643c3907888bb2ff4213cc8b004232840d6c063043a087c6478c29177903de00d802100c6030406580bf08d6326a04ec0f5190a061c5fe8c8b013e03a400d802100c6328c07b80c1019602fc64d846708d2325c64f85d70d8e02743ec8626813b032c64d8469193e119464c84f5013a1c443da812f0a9605342b481ad1dea321a07bcca3084e03d46428073013e061c5fe8c8b00a211747b987b701ee327c31f85d3194118fe363809f0c4d03de22e8029203e325c6488bfd1916175c02880f5190a01cc04f81871ee61b8c07c80f700262cf416e904f041a19e464681d117d2322464785a1291243b222ec46108ba30ea213c69701f203dc59e85a70cf10f1664d90e504f3037c13acc45190d027e2138ca30c7e325c13c809f01d200840318b3d057e09d42e7863b0c7a0a1465080f9093e320c2b38c9f12821fec3838c990ef6182c1e28c8d07c21dc464d427584f209d4368c0270425109e1448427192518fe13c817b04f200a41448c091945109e5fc827885530f8c6098bbc850f084c142c5df276d09e6645827f191a0a1464982a9062218fc1438ca300c609e464f86d50eb2127c2b34279991609fc64682871946182c64c828519260aa41888c8505f609e46478063004209d431f8c29177a006c87c8c87184e326c04f80e909ea440438a87870852109c1c390e9192e419c61842a9991609e46478063004209d431f8c29177a0a14649801b21f2321c05f827f191a0a1c6518027167a3c541549077057e1b4407c8c4e8c7f322c13c8c8f050a324c13a80630c7e372c1ab83691921372e1438ca308e2326423a8c97070e11dc64f827f191a0a14649809f01d20bec1888c8509ea440438a8787085118fe143863f1945309e1438ca300c611ac61347718ee209fc64546d18da24c926d4c6d70cda183a379c45708f232645528da9070a1bca61ac1831869353e61480bf177a03846a74c65850e12d42eb8c649007325c40185d11941200e64b838308a60f5420bc3c10eea1e5440140eb992a325c1c1845300a601fc1ea80cb00c611bc6e58ca301d6321c20b805501ba30a47de8fc1051e322c6468c930bae06044458280882f11e420c40eb88f2018c01b80e1082e161407581cc9b9711bc23c8063052230a420c4daf857e03e4a1f4da9819611e464c8aa508a211f2615c47500c60a446158c288e4f0a443934da781be01aa6d2c06304ea09f46148c8e9b2b1b8c8274d5d8f0a323a699cd5d1779032e06580cf1a65357610f8ca097b70f542088ca11ff63252031c063191635745de8ca117b632840318d91843a322a6aecca100c6087c6454d4f822e321a064c0cd019234ce6438037177905ee5fc8c9280c7018c5fe8c8280c702e40318bbd02f6045c0308ca3190e34cc0c8819703ba44148688c9f2736173c64b8941096a117c383877b0785018e03180a7041e043465083a9191e088c7fe8c8880c7029c05c8063042534ce6448225194105ee6508c91043e322c0bd82d9190534ae2038ee482f7045c643804f00be05ea1e2c4b5078505ee0ca8c930512065c64f86c708c60644642807302f6028437f875b0ec218942e781e520c63232003c007191a0f142e781e4997712147de4c179d9e2ef2604c5e512251dc613b8283191e328c072846b1f7916e62378c9e8753037414682131d9e1a5c6418037190e314c650802f007a00fc2dc8c9105a6324c6048c951942326c1f68037190e033c02780dd00d633e42058c9708a60e0c60b87730eea1dc414083a9191a46745524c09806e321c7998cba8dbf03847ec42db88a20e142124037992234ac6418d33192e33fc5fc8c931942092402a8fd31da2302464485b9002a088c01b8c8f19360a343218f331dde084c16d8ca3193a327c36f8eff09621b1c57d4d3399fe328406d8c911fa601ac644840b0446323c1ba82db0d4a0be2695cbfd19fd347e14d949a9a0f10246958ec89813073c64e803f01b6019c76384051936302464b4cff991632845f48bdb97b6323a67ccc871977046464e40058316013c00186f91eca1c94004820c8007000c0028e9c98df09d41468c8b03aa319610687032309314e0bf818119060b946494c4f822e320a626c0f7279d311608b8bbc987732644ce8c96986b11547654c31823a32723acc1a30daa182c3ac8566985f037c06e864c985709246504c2980aa037405f4ba7974e1434730832102950a0603a82810df12fd6229845108aa115c64b8c99193e328c03f899d1c062fd46474c2784f209fc6478fc31919307623586d50b06159260dc3911d8530661c790ae982f0f0483a85cf0baa328c645806327a9305606883d70f2a05a2609c3d7192a00fc1ea8068981f3224606c223191d302e06e8c8f044632825fbc45f17ee327a302c1951aa903ae1ba8c90806f08941118bbd191e32446048c9d039e32547e88c89006e181402a82491c06327c1488383180a114c0298b3d06ea35540c88193190a320c03980eb096a0efc3b98771001a341c0e987d799321de63058c8c8c0b302464e81cf192a0e0c6028ca317c6174483a8c8f0ef23f443eb85b90c0a1a647ce8c909813036c1dd8479097a302420a806a981300fc7684c0781a2)) (q (ReplayFast.packedGroup 6 0x322c0018c9f013a32142038c9700a2320c027809f0036175c0c286f90eea1c945f4820d191e002c0e88fdd0782322464d83e31fa22ef20c2c407192e03dc64585d70c3a000c64f809d190a006c010806300ea01dc12b8c8d193211bc28680bf1faa183492440fd81fa323c05480f71916004c22e40fd81ee322c2038c9700a2320c027809f05220a2c6518c8d0bae01d4104904e81ef000c64f80f70526323403a809f051a323c06480511906013c14c8c9303161bfc3c3817b1ee61d7405e806301fa321c1ad818b0ace1b14199417b813a32142038c9709e614344008c9881fb03dc1498c8d00ea027c1468c8f01920144641804f0532324c0c586ff0f0e02f40018c9f013a32142038c9701fa12c464e858503ae3b5464c84f3100103f607b828d191e03240288c830532324c0c58293191a01d404f80e91ec903de0018c9f013a32140288c83013e03a400d802100c6001c07b80fd194604b423b80bf1eca05fc0c58c8719261b547ea85650286070c1ab40fd81ee06142038c9700a2320c074822d177a0f8c36885cf07861ddc776917d02f503de0c28003193e02746428407192e0144641809f004e12c464e810f01fa328c1168bbd022e321c2c281d7193203dc40440fd813a321407e80fb004e2cf4143422d880e325c028802719420ea45f18c8e83af11bca4c41d58a1a10c20c2c003193e0144641801b0042018c64d8eef08d209e2003c01b0042018c06080cb017e11a464d40038006322c003829900a2320c0c68407192e12d404e8c8501fa03ec04f80e9167a06147b2807500ee323464c860d05ce19e20c2c0270309001e0018c8b004e001c0648c8f051a061631f80f78b9e084a003cc93000e101c64b80e900a2320c0c684b5013a321407d809f1eca04b465182ef0d2a1b1c4804007880e325c074805119062504383877b0e02000c645818d096a013c04f80f71eca0a0400340f7813a321407e8b3d0192323c14681e70b9e18fa001cbe9191e101c64b80f71946175c0c280511906063425a809f01d218fc0018f64830b101c64b8051190603a41458c8d0e06250207bcbe9191e0144641818d080e325c25a809f01d20a4407b812d1ec904ce64e8bdb00d104b603a80770fad027604e81d519460144641801b0042018c14880f71a9e07546518051190606140398407192e013c04f844f08e211dc23586ff1932327c64d877b070e12d415483be813b323c0998407192e0144641801b0042018c04e8c93025a113c2298bf703ae02fa096cc8f013a324c06481d519460144641818500e6101c64b809f01d2018c7b284b50962327c64e8c1d0c99027609980c903aa328c3138c8b00a2320c0c28073080e325c027809f00360084031822d0dee3dcc3fe812d0f021d7425a84b1191a327c64e809d017e182c64c8387085213cc7ea855f0d8a1614199835b190d08b62038c9700a2320c00d802100c60f120ebd0e504e904ce06481d51946189c6458051190606142038c9701d2018c05e829d052e324c64682ff045a04b4099845f09e6327c320856683ab189c64586e303ae02f42038c970c4e322c2eb805119060614074806305160a3c6468c9303aa31bc17f8c6509621fac25b8c9f193a1c8c065870f19362ed409946e397d2323a25bc407192e11840288c83030a027c039804f0dfe1dec7b986e30c4e322c2eb820d17d2002c0e88c8f078232241ea80611d9a2ef20ebc407192e11843138c8b0bae01440928c83030a01cc027809f01d2006c0108063167e0afc07f84930c7e3dcc37f8f650dc61dec25a84b717d2083464f8c8f001607440eb8fcf07821cac64d806107c208a231fc407192e014464180e90036008403180c1019602fc64d846908ca327c3fd8c988c4f009c313863f019231a4647463f8c7e1c541498299051a3234649812d191d1c5631386d08c7f101c64b80511906006c0108063089e11842298ca319360a6ca2a827984f202fa313cbf90c4e3282096c407192e01446418073030a03a404f8f650962327425a8c9f009e3dcc3ae86f70e1e04b417f8ff3029a399c1ac8fe7190d189e6498125080e325c0288c83003600840318627053618fc1e2c44f08a60f1405f463f80a2101c0928627053603dc2ef85cf190606140398c97009e027c07480290026006c0108063167a3dcc37f80a10eba1dec7768941193e11dc05f83c507c20f041c38c990c7e1b142b3849f27cd18fe83187788c4f510441085e70ce603fa312c21b191d152e0558ef0880f0144641804f013e03a40148407089e11cc2368467193e326464d818d00ee032c37f8f650f2e12bc64e854b079e0f5420181691929152e2038473193e0144641844f031a119c64d80cb01d2027c2368c9900ee3d9402786ff0f2e3dcc3db8475194602ac00985cf0792019c5de8ca107f612042a08624880f00a47788051190600a400d83d30c4e2ef48738117080e321c64d8ca117ea152c10f8c8b0bca192a313c037081633e22a5c0511906013c04f80290c7e0a34147828b1916324c646818b00ea189c37c80cb19363bc420384090a951c0e381904e8c7f0144641801b0042018c6a746278e4a4004827454ba1ce2ef2116c7130eba1ccc0ea822d05423fca22ec21b182d0146028845d191e0a346458bdd1a6511765f48bfd1915061e2e7899c80a3014464982d51921) (ReplayFast.packedGroup 6 0x16e619686cc8b533c6404d457384023e8c10245679fde18522b1c477053a1b542b181a30ae6159c19281790b5201ec7a58f1901de0b4c75a8ef309b916a62b3829d03461b542b18573064a05e400780ef020d159e14e81a30daa158c2b9847706ae04f42b3457382ea45d48ed45638a6614d487e42bd8cea0afc15e934e86ef0de41bb8e030db112de8238ef088cf14b4902445da7a21a7a22cc5a108a750142e444398c564622213c4650861105e21984391df9101e22d90e282e705d4020817282ef011c0218176879b0c7c11c94a50676498a1e2d0b71bb50f0e4b581c91bad0f0630d861713d50ea6566861b13d90e5e238918c872b4fb458f420d83ee0834165439186223a021c1c73f0b7d0e062ae81a31e610cce11c831f04e10bfe3e3874305e745942df42e7a6b6424a154c2a91c9e387c10b8c808553158c61f82251be50a6e944883d066e03d40f282f485335184a198ec523390a4e31485f0850f0aac32642818c5e409a13cc3a5188109d697486850d06239457488e928ad08b60d49002841b44c42e042098a5a42b2080c029002e04020eac4db03a9075e03f846f21e5075626284d515e507460ce936083973594680811b17a906b69ea8610830b0aac1bb417f8d22465c177400780b2001a0becbeb173905ee30d80830a5e212a0b4c2531fda0b1209dc61d11f104ce261812c812b02540b7412d892a0e9429584a282333b1c7e8864c822317fc58c40fd8346159207bc2390c2903ae358935281d319d433682ec81970a7487b40c9820a3a9204fc0d705e502760778d2c81370c941bd406389ea3f2a028c19b288900de067903c801712d46c2400783ba3062001cca1000e000c1138bbc800f323c6508003177a018c59e821f191632441468007226e321a001c06300aa32841248051194600dc001800b191e0a4431980be8017000c0288ca31942092402a80630016326c235809a8017000c01b85cf013e325c0288ca31942092402a806308a60f845f7829b017e11c40058c990f2a0e1c4454003806e173c04f8c9700a2328c650824900aa000c59e80dd01be323c64d845307c2027464585e304463224648803d03ba0b3c016828518320e041cb8c95078232643ba8c14813b328405580a9049206b201bcca1049203246458037015202ac0d64037813e325c65080c9191617540288ca3049200dc643805500c62fbc64780050522027464d80bf1932114c1f08477070e105c64f40c980a2328c14d93d5220a00546448c0b1d9d027e6178051194630ac64784751942092402a8063013702fc14d8d9080a332841248055000601442e785d30ba2322c64b809b1936032c22b80c9191200f40ee9105005a02a41c083890722027c64a8c9907aa2412064cc0b194201442e785d1192e026c64d85d31916092401b8c8700c6027c1ea84050816325464e85730de611b47de8c0c813f019c80683cc8137037c683405199fe03a412b809b013e325c2308ca100a2326c7638c9507b60e0c1e0877b01be014c1248037190e018c0f28c8d0506314c37f80c91976323a074c09f194218741248055000617ac074803d03ba00b42d486970bcd03a630e809f0bd632840288c9b0136037c12480631976303a04dc0511b4e326a028c09f192e32845f18c8f0f0a026c64e809f192e32845f18c8f07c2032c01b8c870822325402888030eea327c3ca80eb01ed026e0748257013e325c65083e1019611840298249006e321c4a287950f2e1dd41e083c3070e12b42588c99193e320c04d846f1b4a1bfa074c09f192e32845f18c8f01ba0f8406584610c3a092401b8c8700c617ac7de80e901fa32542088c9d128a1e543ba83c107860e1c25685b9193103f604f8c970c3a17ac0748ca10492018c5f18c8f01ba3ef41f080cb006e321c02888030eea327c3ca846f01ef05a464c40e999422f8c6ae409f8c3a027c2338644813f328412480550006027c647821d0446322c644803d03ba00b41c483951dad027e650824900c603747de8bdd1915027623882911851026e6438063030605f464f8c8508de2e9c286855e80a3114c1eb8ff8801700dc643845308ee327c6098571180d001e64882d9189d00160728726800700a42038c97013a3214001844f08be116464f81d51931000e0058ca301ee322c0018c9f003600840028c87006e380c3128bbc800b00140058ca3025a000c64f800701ee322c2038c9700a2320c027809f002605fc08b86f9177a04643ba81328017014464180130136323c0058c87022e3c0c5de400b800a000c64f801b013a321404d8c8f1fba326c00580f71916027c2038c970bae301474d9010813703dc5f74005801603dc6458407192e0144641809f013604ec65185d7000a03f4649409b801603dc6458407192e014464180e9013603246478291051604446518c8d0e0a175c6ca413b80160144641809f01d20a7414b8c93191a062c7e3400b81ee322c0018c9f080e325c0288c8300c612c464e800b019603240038c9b191e02f42c182910516157c6518c8d0bae413c8f1817a8017101c64b8051190612c464e80f71916000c64f809d190a006c010800b02fe062c6438c93006e16145de813b0436323c87a836d232504ee2c280a9017a3f9476a83450276072a07ec28f0dc5002e0018c9f01fa002c651847701ee109a005c0fd01ee))) (q (q (ReplayFast.packedGroup 6 0x15c4298cfb1a7a34ec6a08d3f1a16000c6a1843f00c5016624480a500b6016402a801f001e00740ff8ff5119210641b790d5076d1c966a38bd3042e34d20e6c4e50d5107162628f0e816b14c436140a5803a003c0e2805900aa029405a82b103fe13720e2c3030e4a071401881d9038a00c40e680b50166355400d800f020646c2392c1cd016a071405980311aaa47c48d841cd816a071405980311aaa223439281a90366235c0e686c1064e481c9c882f8839b1c940d988d703520714018888d03b2481c824886e838b05ac392805900aa003c00e84dd039a417c7fa864d038a22ec0d48d371045071605980a5038a0c9c2c641cd8e4a02cc052805900aa235c0e681b3117530ae190912492470c9c13648ab8b3a0832450c6bb0cae170a3f5c6170fd5225602d80550839224630b859d12452236007801b020e01646a78d4890df016c02a93948e4b22344508c2b234a22ac437800f003a08148ae8891112a0e6c3924c2b9856016402a88c8914f1224324488d8b9e21bc34c93b31856223402d8059199d223602b8c2b00b2223419582ea911b1874446862b10de1fcc455488d8b9e4ec4437c88d114e30ac356886f0d4d30ae74d8c2b11ad3a6e2b4830298570be4446848900aa13946154e95837a4eb273ec6771bce399e11e83189cc342fc8624cfd99fa2c843008ab899fb17f42fb8ab4915f22bc63c8cfd1d29393e3078615052e07aa457cf49115e31b2724d273058e196c330922a9c3f1ae49024e058a5a1a4a701c5a503ba17223f2c2b50e8620343f281ef0b3617226ffc34d20fd37f603d920c9bf71af42c84df98146019a6facb0b0a7e2c5a2a5c389080a152a48ecc0b123932ce0388077196537ce284846f27e937c618f83129bd701d4038807719a137a633c8de7893e12740164ddf807a3b3c0549105023207746ef85df1dad377e6f3803d1d9e02a46ef91049bcf00f476780a9220a04640ee85e11dad377e0ee8eff0409115e22b84809ba3379c6ef85d71ba1378636d85930e6616422e5cfb10092172a6eec0f708e2423a6ebc0430409374e24786489b97368436e4da58d5e1acc524479789c21e5a6cac617212136462d782370c2135ee18f823904dd357629692989ab701f48f44d4f9a9e359c02e821d043231426a9c0731ed9353e5ea821f1acd34ce54883a315b117062ce81f70b8134b69668b189a0f0c741894d019f4e0bd267fc5f70bfe269267cc0550076508a667ce7d1af638da122c0031aa609146ad4cbb8a5a14ac4c14ca3a7ae511a650c6730c1d327e0cf819306f2503264dcc9b02dd32760b781790a66502a64dd17b0295326603a8071199d325e0d4938c986330c41349156992b08e447c43838c320a840fa838284f314ac1d2927904f1324e6498adb0c3627da649c6190c2e27724edc6190c2e276a648c1f723aa17dc97e4c8d864e32344c14c8f9be2157a646c327063e25744c6852b28b9322e05580bb038932262fa859d243117062fb85c0990f07bc3a24c858d0e14fc79a4c838e8620b2637c6a5097a307241dc62b254920ae41d8617105531a634185fb0d3931161968c44905b1ef43b281b31e7a20b42bb4c658b4219e2629c4710861313e14e8356988b0d7c7c08f78986330c42e34c3b8c2e0bca618c8a303fa1732617c269269d30ae02d841d1119309e29181550e361c5c78d8f25218d30768d58e92983306bc9f84c179d5643ea60acd2f1796089c6904c1383522072607cad710962612606c6872481302e88d82c8980b16842e4857f1e0d2ff60d7881c8af325cc55a884b155511060ad84410af11fee9f68b128e7f185c39f473381c61cca15fc18f0ff50a6e15f829a97f31a2496148af87c222ba599c31f16652fde192931e97eb17fca434bf3864a485a574cae91e612fbe296815897d7086c87f42db88660b6a0b8c2ab02e12fa602c8bf297c71b148f94019804a00624a0c69912812f760388fae829706640a54bdba3c24f4a5dec535214d2ed62379424974f0c84a00478f8c2e1e3a5cec52d21192cfe30c91c0967b18649b24ae9a34a4dca4a2c4e126590066008801892831a047fb490586464fe2474c4db2745239628f910c9117156c7ef484b8a5a4a1a410c53325152026307861508ea474a401c201040a077ca3b480181aa41920e8c50d03a11ff6027818b1ee51fee1448faa8dfb063c36386fc8be718cc1e48efe8b7b16742f984c30b791fae29383a509a6437220bc80525a21ebc20b84f68a1719dc33793230a163c123ebc213220e510a1e5c3cb0bd51f1e157948c8f2f3dec2b74573855615cc9fc45bd8b7a3c3a3bdc41f200a10723bcd18125a63e2a3bbc1b309aa471a3b8c5351e3d1cfe29592ce8e6711ac065472b8bea167430b8eeb243116f692585bc8e4f14b47a847258a56363a1bec5570aaa3c6436a90a503860df20c2c323030915662ac903684b7020c2978eb104b51c8e31d905c8e2b0c847ed470789d612242764705a91e1932117c075045d1c0e8348fb08df303840e646f3a57a205a371c5350b3110f66e68d99022e30b221ac49b086a10f427b8f271e1d0dde1bb86da85e707dc3f486bb0f961d2c17942ff8c3207e417f46d18b3619448a086108243013c02681208c83138483e463f9e8e41f2313c8151e691896292923a8be314949b345e3899215ba096c4bf0259) (ReplayFast.packedGroup 6 0xe94096488f9cb604cc02084950f1e2a4c54691870b0e08e498c478f9cb647fc020926c8cd3082472d878e841304cc104868d1bfd16f60fb886e88bb14d495a4209826608245278a5308ba257c2968a4b0cd20e9452685bd14a20d34798445d911e294c22e93cb149619a41d28a4d0b7a2ba4528488b80821e243f187ef1e361e74954469382d61b5a334c5870c560c0c11c908f02d619b436b45798c321a4a104c209026614d4190914308ba15e444a888b154e125c0208a9310a619a2445c5792471117600785350aa21b4c445937e841322541048617152625b43938a8884131e1c02088050fc61c7c3d087f10412214c4bb81a9095205542498497024a3a6455342098f0e010426d845d1efe0e94329820912d9225655a888d8fd648e2437d2032241208e0d483628fd714ac547469383f235722bcc51f0a562a2a2acc4e91fe104ce43581328a8712fc885430d8f421a4a101c00f064a14cc31591110d861994333855920fe1b5c307944d0a1a0abc0de93cd1d2a45d4a3286488267080c18681330af21e1c8ff8543025a185c5498a8d109625b2096c0410fc6442c3ce86531efe04b22c3c6190b0d04ce18181328f1f2ad47a88a9a8f0f14b4295896c861b04cc29983af04060c0c72d91ff09ce0c342a18bad0d860c9c3c3861900821eaa3c3c041139e270c4e494691389150e8ff8e5b0082214c1d2936f15120ad42a19186860718ac34a83028f0706a48e647598a5a14944b8412d95262abc0968a9e8407080c50b8a0f0082185c1d2852b22de12f488584951421080e0998a171436283c3ac852b074a185c50d855122d6080a3acca1527fe17fc391c52b074a1fac3288653228a310235bd1d522624602318c42128c1150e2dd85b523b112b62d394488413136c104445b8352514a222c00f28a241b492642c3852a07b41619050826721ac099416ba06605ac2b54133826622c4185c62b061504ce020844515462a9c30b852b0fc61e740998a96888b0c341d2862b0c2e1484020864508f20dfc210844486ff003c315864511e644446d4860f205a19b483f430d8c5622f4185c8f30c8a003c34a918b205a1b5a184c6311d8a1c8a161c66f27ea37cc81b427f86460dfa101ca190b7a2842052ce911d0e13d46e0404180820e3410186af0d622aa413f853312f22a5402085a1014a0b0c28380f713a2223404192df0d5e1ac41018aa90a624f242738b48858701042d0857f04061abc3588aa904fe14cc4bc86c1152a01042d080a52036430407b85190c5a2744041888d0eb20c5416185cb000509fe020838d0082168413f857f014a010433e901b061a1b0a13fc6af040601042d086b1155215fc28b4099863e3982020c2030d5e2adc3588aa9014a1adc35a8a95075e0e9413f8041013219cc33b8aa10612143ca30861515760c342de900915790c2610180a50d6e196c35a86af23320c22020c2030d5e2a541d286b115520294360853312f20c2c2838041085308e497280f68617080c35786c1014a1adc32d86b5062e08e4184c9d124e6451a04cc2030d5e2a541d280a506120c2c4bc8b33008327440418b47013201045ab430b814a1abc10186b118562aa2184c6af0406029459486b1155242cc288897908421abc10180a50d6e195c84d89d1010607e43c7427f84061abc55b8a95075e1ac455480a504fe19dc550845b218a274418486c10a6214cc18c8ab112f208ac09680830f3e1cec59f4309814a1abc35882031552116c3398a95074a2ca418585090c2a0c24361430b8cee080c3578a95074a2ca4185842912f1116e339850f06221852214cbb10d5e080c3588aa9154219dc54a80a50d6e196435a8515218a108477289d11752020c256933d08950c2e3578203014a1ac455486b70d6a04f438a9439218a2af49e4937513a109fe10186af0d622aa413f830b0a620244437430b84061abc44a8979156e2a541d286b11552029435b865708520c7c18589d10a2e020c0fc84210f1d10a61d782030d5e2adc54a83a516521b0a13fc3af04061abc55b8a95074a2ca43588aa9014a208c3608531156209fc283886f085219d4306831888534b7c052427f801e2ec435782030d622aa446588cd118e0294a3085191756050c0a0831108b6159c3098b8f002e3a5c8ca80c117520e1c21487830f0e1dd45f384b50a862d9437f82e504fe2e2a411c6af04061ac45548823014922561d782030d5e2adc54a83a516521ac455480a50e2a50e455e93c9260d223604c915100861732437d1ff09ce0ebc5d7930710a74e0c55a48238a260c2c3614605801e379c6d5802c8afb3cdc8af832b0a723f822b7c5a10ad515b60078fee86db003c2a891291bc20c0e2a886d684071a546ff80a482d716b47254149811a35ea09dc1d10c1d02de115813a81674c8c337833d0dba0c748e585310c161442052c6b30d6e196c9558a1080c71ac475e405b8622052202cc36d0c09015e0078d7b047203dc3098675118a001202ac20f2725007e6268114803b0c949e1400f911a029417b801d11820074007401b86464352007c4db02d6029427688b30ade1fbc3cd8e05240e003c0e08302801f015c02a801b001e23fa00ec303014a1224143800f003a007c0ff9092803f006c02c8489112a15f429a85310ada02cca3d800f003e0edc00e82030036040c05b843100b6)) (q (ReplayFast.packedGroup 6 0x17fc1bc463d9d2a025e00f80970bd7187431585e78bfe0de425d8d93026d12ee2fd8af685c734b45814097812e007c124863505c619121bcc5fb1645025e04b864483d717ec56c41118bfe4b8a04bc01f012e04442f541378bf62c52088c635091a121448c80b9026e0444339866703d504de0db83250a6604dc2f34097803e18d424282490dfa025c32341eb8cda16b40f584310c2504463078611086200ac11f4097803e0de431a891923120dbc1ba811113b602e43d2848d012e041400184bb0d021994446905b0c791996332866d0d86183c31e85070a6d223617a86770cd619d40f586108223136c983928509b647ec08843798c8e0a9c00f82490c6a00ec4468325036e0de2446c2490c8e0a9c00f86350076121448c87a505d603a49da905b0342327c30786110d82477c11f47a5842607942d786108c7b007c34c810509d6075468d8cff1bf918d62ff8603194517ae48c8647054e0abc5b281ed83da184a2f3d03922e915ce124878f0c6a02fa00fc01f0d2e030c2b982bb066e4a2441e85eb091e121c2f345eb8ae6030c00f86970bd64d5c124863d0c521bf63c786468bd720f4944833705761a5c242848d0bcf37a45f48141053115ce00f86970ae5177e33985108ae750cc31488d112323ada25dc9a313f2020c56e41119f7e0442204c0a7268d0f261918572878f18a448c43c38d3213ba16fc69705bd0b8e1a0833f00750b7e17682ef0422044c7e4426186aa0d4c01d417d84920d3c326403b890a123405f401f911a1a5c34c8e9b003e121431983c90bd6179c27583c2803f098429c8e9b111a1a5c34c82490bbe0754275801f0cea0b8c16782df1e621594053819708124e7416782e3078e235c0be803b1ac9102679884090bce18743218bf11cb23a5a204c40902f9007e74d869909d607542ef8261111a12ec1e1824905f22e7c00f8ae901f9007e34b801e89773a6c34c85df0422098444686970492123425d80bf03423e4a2f0c4bd17e1177e34b88d0897703f40d183b786a602fa172d17f0831098674d888d0d2e1a642758261090a18cc1e485eb0786179a130c2e522d63a4474d869909d6075444686970b9e0be45cf869f0ff21db4a19862911a2192c73c8211076e19dc15d82e305be07ac6ce8e6d04c2013c1448cd900e239b473a8e7308aa192c73c93eb053e1bf474b80cf06c50ede5cf86970976236c20a9267071e0eda25dc697173e0f0c10782490bce0f1c6b293c119f24f1420f43c38bc2177c20e92671e06192a1ddc3491d390b96446848d22d63a4474d869909d6075434b82f90d3e1fb43d285a7286618a4a3088d105322fa42f38c1b1d520b9433b82df168a4fac1e142e58d2e179c1dd8211173e45ac33c849309760b949de817c897745ac748869705de4fac08684bb1d0d3aa684792909d3b0d2c05f4e9b8c523a5274cc419278a3a92748c6811d213a5e2ff8a809d2b4a344464e918d0a3a1e2ff8afa9cfb222c3224e618712489250ac951035e28524aac9550a8e255a00fc2f905de068400f4dd784da375c1374e5b890e02fa725c031281922362ff8603111938fe340851d0a7e3c4a702c52b247117ae31983c90bd5133e26784e115e937fe6808a3c8b270aec19b923f2511096e30d825a86db14c41b644838a6216642c98553090537f6680895a91eb203447a8f889bd3465c17a4de7869a30aa6f0c20f085537062d38b469b571abc7ab4da9868202fa605c495181612926c9c54109922fc26adc1af0a821e5a6a7c31f28bd351e28f849726e23d8269fc52b1525342e2678aa09a03136c71f4ccf8a7e46f2338c1c1013518f631e919108da41720b5c68d0c5641fc95281a30c56444483f816b052a111209dc62b20fe3f84338866d02760c52647cd9f0c563f8476c9082870345ac1c08c8e951f2a3c4e54ca38bf62aca641c6951bfd31366418f608f4f1e9c27e4c418656404a161d07f0dae0b0c0b54a8f8c362a3a151c135054530eea058f531863155c36d4551955a132454e429b8d1a41fa099c5570aa2512c4b8412d826604b419e8f31067a1a5415d883d22c20a6c0f28d008aa30abc2a840b381661a5494491610536155c0a3458d9b3e163414345518f1e25c49c040b38aa202ca617cc3b15112f4e2fb9274825b21ac096400f801e39f25dec00f1ab52ec60078dfc975f003c6f44bab801e379a5d4c00f18612e9e0078ca29013003c4044b8f801e30ba399c00f0e650df6007837c86ef003c1bb4705801e1c122b3c00f0acd0af600782bc83af003c0eb4b8b801e427a2d4c00f0b510a06007828096cb003c7b34b57801e364a002c00f0009032e00780ca9693003ca534b47801e4f9a451c00f1145053e007814e9667003c7e64b29801e51fa558c00f237d2a5e00793368547003c1514a8b801e51324e1c00f28a925c600790a492bf003c5d3438b801e0e2a19cc00f067123fe007937e91af003c9eb48cd801e4caa465c00f266123260079156918f003c7e048c1801e43d245ec00f21ad22ce00790f8869f003c1a748b1801e2ef244ac00f20d9223e0078edc9117003c816478f801e3c62349c00f1dbd02fe00780be8907003c241402d801e00b2334c62b04721a4a104c62b211e08e433a866d20663bec0e886d6825b08248ff81331cb619a40968495111e1e3c18f8a930b0e222a096ca890c2e) (ReplayFast.packedGroup 6 0x1f5a01bc183006d1ccea518ab08dfb4cbc54b46e992ca06cc4cb46e5a5f64baa371c4d71a15166625e859903a9199619081788c8314744be417b8a5a05ea31fc88b0dad0b8e92c82e28c7b13ac1d846398a56288a31bc52515a117ae2958adc8b4b14b429589848b4714b429589608b1b14b4295897e8aa306bc7c544bb83de172216ec2dd04d90f2e1cf8d3286e70354137426b8dca09ac62c83ed18cd0d4e1a9932686cb041400143538cb2128a186c3cb0c890bbe7b0830d0e910b7e18f88c504da09bc3358d371ffd04de0db8d9e803f04dc00f42d19916165a0e3c32721a905f607c82ee81eb0d4c31c918a819714d478b409f9756144204bc0f32789015e1b286c2803f007c04f8057251a092404b8ba90052032c48980131fea0ab42448287057a19f434c8ecf05f2106469b810501ea05f40899093038e12eca2040f5813e007c02b80970cfa09245d480131fea0ab434c8489050e0be469b81051ec64a3401480cb076212f44a08f9b0fae09a430e847719161654360853105a22fc4756832b0aa20bac2e480f51b1207bc688863f12a9032e00f809f00ae3fd404b82ad09120a1c1248ba9251a0af433e869922ba1a5c8db85f3078605f408982f905be032c69b80c885a317ec7be8b10812f007c04f805709123e6c7fa82d105623c84a0680dd06d2168484993d920d2267404b9049022a3a621b4c48901850b4600f809f00ae4a3424487c70c5a3e6c12480bf0376424c9ec8f5b086214c416842f186e61652168c5530b2907ae2fd8a9082070fa41f08bde80af007c062809f0b460b440f585eb0d02015c32685a503de099c178839b21aa14c408142f1a06a007a02bc09f0b461a6400f80c505a207ac17882690cfa0924247909303fa3ffc81a8f0d28b60e2c02b8c0511de0da42c6410386d2040a2c6c2f91ac90da630184c31cad0bc600f867d06460bc426d83690b190b4600f915d0b3e0b441c486291dfd168e00f85a3003e168416845eb8c061e1a2d1c02b002e07fc2d145e789a62b0204bc2490ef610740558096835b07940d645738492232445185c6813f169404f801f206a0e6c2b943b187624e722b9c9410ae6179c34f87ef0f361d0c0f7924f0945179e292852b0bf62b4a2f0c47527391696849801e8af7084c9ea92f88ae7134c26185fb15e115462d2821301d112ee12e834f203604fc8c641038206198424b8495123a261a081c6e90945027e00f810322ba1a5c8db83c30b3e092415e867d0d3212ec04f82f9212a4f74275800709df4f0407c81ca813f45741d685f3236e092415e87c7064a15cc1a081b70136367c04f81ff20d23e7c7798e03107a326ca4544bb8d32041425d82f909d607546b244bb803e040c1e3915d075a46dc7cf9432878710146ef91a28763244c32243558352259a176c9470c3625b2168c5c720461722081c103003e03140f582d105da1a0434f86030fee50f43e085fb155a2a741aa8974871b066c62742ed8c0617ec2a842dd9ffe09ba168c3c3003e0df434c80c50cfa0e348ff82ed020a0ec468282dd05a231921d8c3751dea3b8432642ed85e20ec499d935907623c3499d801f018a040c1e184bb0b9219d433682ed068204521d8c01f018a040c1e184bb0b8e173433a866d0b4a0bb41a082f1076112ee1be810503950da619583691eea3ab20f0c67503c10df6a0c940f0b990bb6176837d04250ec6834811486fb4f54153864683c307842e443798a762c72178d1c30492061648c82870e6606120e3c2f1038e0bba1aac54122bd0c2e14681e683d7180c9f041c79c06247a081c699003e03148ae91b7256e13bc025869707620e3478683890206468c84a82cf1ac906e634a8355186105ee2958980826f09241854111845605ea04bc99d1011007e09b8c8309b617fc2fd801f03d60de434080970222071c4cf8635091206e429a8489200d071e31a81c70352136c7cc41bf84720cac6f841b9837206fc124836f850219120e3c29f1fe904de00f8097026e18740f581c70c6a122434085ff0bf629f4520832d271a325c75681a7133e12f437141eb826e007c2f541c78c560de209bc01f0c6a4a34322801f049218d40e3826106f20cac2ff81371ce212ea0e3c01f08f2025c8c5837909b617fc09b81eb0c82149c3fb87c10af606cc088c5fb14f902ce0f2910504d9025e04b83372512007c12486350222122494680b3234204d40e084770b5102ce00f863502224a34316801f0222025c05983790d021abc9448635251a18742448287024a0aec18e836f028230940dd85970bfe412c25e81eb09763ddc1e08f7e8223071c0888097107a4a2418e8337003e18d414b81330c3a0dbc31b85e686df09243c7864c838f044430e801f012e0aec18e8c2522c2179a099c46b0c8612345d8837a8223191400f8635012e0cdc944883d049212142468111047604d45d885a88223025c18e8337003e18d4242848d02222ccc0e3837a8223007c8c48111012e11e41bc8681251205042ff813709c2496478940978266025c00f863509120d0c124863d06de46840e0856327ca223a1b7c63509120a1c3324133812e007c31a8489049218f42f0916106fa04cc1b7864c8bc3187431a8489050e0de433291a10ee214e42f0466586f21a042ff81eb1bfa136c29786810d5e41f47bf87ef0c361d0c7b089b086f3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187482e44ad895a51824e9c28118c926b633581d88c0b14cc9858604930b00ac90d4971a74e0ce2007c13d0a6642cc0b9800e8bcf179c4af4953840204da415ccc70bae33b23fdce7f0bae38f237ec61903f23aca327ca6914f5179e11e86fc8bbf51f46889158838706ec0e145a58c564a322c6c23905b90bbe177858c8afb13242be454f8d5e1fea222ccf3088a00c405a44458a9e528433a80171c750ede0dc869512e21b5c8c58555076d0db61d284a885df0bbc9428df1003e179c34d42ef9be2007c1779209144e171422285a50a5a007c4a9904b06da12f47c145c58576153a222c52d1f0a254a177cdf1003e424ca5482ef0576153c222864e8a9f0ccca5090c5211233cc2e280130336051ca3d8ddd0a9e10b42ef44459906277a177c01f0c9e186422282ef184203d634a81b90c56444407a42ef935a0bbc4e94445905626144a4869503721112605d089257e33ca5f9c2cb0b7649ba373c29f0dcd111631580f581ea111436b4b3584564f1a1dcc7cb0771289e295852d1291193e6c6864f0cb62cd2462c011017d190647786408f67147446244f98a3e13e216fc0a705bd1e9e29187a6819f033c61a424f8d72093a1aac35906a90bbe29682ee8f0f14b46054059851e0162302cd6f0c09171606b878686170c2c17a44298022323a09bc439003e04da151c6290c6904de09b8d8917e610a42e282a3284e1ecc6f88a2715af07dca1b47b38c2e2b5c51381f7275d1716214813717e637c460744299b1210a49d4866703820c8c15581711b3e378c11983410f6510a609b842917e630846ce8a2703ee3d8489885c49b3b07dc1d291ec9843169430b8a2705de2b1a5f9c1372126367456e42a399e60ccc5f98079011e0a8c19c8ddd0cea15b409c90c4896714ac25941379b1230846fe8dff08520aac7bc87ed1d5638fc09b92cb2756134c7138bf5143d04de0b8823317e644bc1558c7b0cce378c05f8341026d38fe6c48c211bfa37fc21486811c7e4b2c9d58d01144138fe6c48905184237f439482ab0d32075471f4dff9b1224143948429184237f41558f790fda3aac849869909b637fc7138e3f0d02340451a4e3f98f613ac59b8b9504422e026ffc6811bfd38ee07b8ddd08613086a54858da126163491c44299b120aac67942a3847210a46108d4f08e20a8a713d47d254238fa6fec17105560c8c338832b052a0d048d487b30a72121c8d0481785563fd22e2c8170b8a2b841d18369152937c630b8a329b1336246f4ce27247136268498d891c0a2b726cec52b09b61a6a256cee5095936268498d89003e3de43f787431b2707cc1654d8993b214ac00f8f790fde1e6c89089e29afb389c31b4d6f80f601fc28a4913864e244a6b2c3212631027e1c5809e977b3be45de4d2186560a7c5f64d13857637a418a4d118c3a48ba685c5a10c2a0e5c47c4ca399461732684c49511d533f641e928903ca33f22e5d3c10b9533f691e82ea99f34efc7d382ea86ef0d0c34a837699b314cc9fb469ba23e48dc34d4cb381ba09ca0e1c1c30501328ea5080450665327e297844a993b067405f4c9b8a5e4a4a64bc1e52695323e05680a3015e02c48b98ecf09b931f66e980be98eb1ca47e8826e84ab09549bb933898634ddc1294669847230c43344c73a0e62b52633c22b0842406a448c0a9054a0a5416e4347874a22421a2cc8f0c560d141a38c658076420a631cb17134206bc53f4c5d874a2b5262cc9a10a522c5a5f4d2d909510f1629183c48ef74e943bd4b65853a2fa2558c66d0cde2d945f448539562214a627cbc3164930fe57c8447162d30ce6898002986319b42b54c1b89e247fc6824c058c22184c2d6843090173eec690438f871e202a5f8c1b912e11cae297872a92db25b418a4b33850218424efc9df16652fa692b92450a252f3e016842f0acd2d9614e82950c21130e26184d314550b0e31582c2969306a40aa4b3b8c2e1aea599cadd0c3627e256ccd7d17c92b4e35786b116252b2e1e08aca898f131c5f24ad1a1de17e69a0864481ff04fc07f43cb956217e41e54ac99756144a560c13d0a66127421785168f33305c3cc4ab78ba6174471d4a8f8d5e4d122c3c587151d2ac61cf83a315b52a5e2948ac8948b3e3c58647fb8d6629121cad3ed072a1fec29d8b0093b739ac72382151c31020e04193e292ab13d463944c79a1234ba1fcc4c71f660fde1fc895507fa0fc41fb8c5c93af2a9459d8d6e92ff2f3410a8bce87f325541fc83f307d631e21fccc6307f23a324becc9d06f525564aa897d07da0fbc63e497d98ea0fd475044ad8c5212b24b6d19705d506160c291c292cf3b9487790c092c338cc08d8d98915f22bc61985d1187d25567478e8907f6317a493c5e521dd06168978184915f174c493426b84d622ba4a0caf91616151c592491d8a5a147c4ca472d8e5a08a2489c53321a90db634a836c91df149c290852f131d2316291852112f9228e341868514c9223632e84a884e301f403c82708f671ecc1a79483017d222e29589d690130b2c110812286a7186c295839f06a51906320897a8dd31ba40d4925d14e91c8e26987228c6b18d467e445781a2115a02ac5ab00a9016e0cd805a88530c7c21447d7825a2ada3e9c073196505fe17b817e878b1acc1e247a58d5e1f4a1b0c52906c110d629084348f0f01e45a44771851a) (ReplayFast.packedGroup 6 0x482c30d908913890e0e0b88a1107060ee4195836f0d22042c25d850d0642103a286c2bb192e344a25dc2a10cb227121dcc36f0cfe22d436591bb102a0a7c3b6835f054206cc4e28a9715310e0e0f7815121262a6a0b8c36f0cfe0cb40b886cb03bb077440a417182a22a6c30e85a111f208ac25d93b882a307dc0a88a1106de2a742ce880d0e8e1f2c2fb887d0b7d05460a88a9f10fa28ca0a8c36f153a17dc33d8171149a01040a889c52136146c617415186de2a742fb859d008218643bc838305e6054428d92b512dd078e195865882e316c40968aa106de2a742fb8171153e475ca4989c482e30c742d8812d15420dbc54e88b52012146c0b889c5230218641dc4171863a08e415581711af6375c8b889850086078c78485671bba467a261c01f23ad103e4b792b310450ec649e8eb286df18a4a308ee51dfe0dbc1c5c5a728c23b94913436f953e2a6c0968aa10bfe0bb44e286811b2224645268bf51422353c11c831f06170cac3738dd685db17fc90442eb802237e20eec74b1ec105164068a1c827f2af4529832d143503fe176920b12f1012618f8239205d001e03f8049248e001c21880ab01760dba003c0490c9a491c03f867d000e143c0ee80ff22ba167c0258b4681ff077400385070cfa441c07f8c7b22da40ec82d82ea81ff077488380070a1e03fc0bc8d79248e01fc0a2930b168a0c2c44085a1206a012c1c5867d0cf21a4409f431b936a186c512430b83fa07ec016414583ba001c283867d20aa0774003830b281a41a40a2430b83ba001c283850f01fe05e46bc807f0cfa49dc0a08fb1110210b42d09413185219e479081151d4a091634882f883bb01242e486070c890696336867506164eea003c5a10b9216842e3924701fe012403f867d034a1b0413381dd0a2615fc3378677093e001c2f78245281a0452122c7c701863d0431e41a5834a15fc3e3867d0092491c06191b301fe4a142e3839b04890bc62618a3e848b07bc1d884bd2409069612284710afe19f48d980ff03ba01fc1788b8f069e044c0e481a485e3012492380c3220e19f436185050b8e5034834804b00fe19f40168ee70d224cd2122c0490c8907762809093009219f4322860b2866441c0ee81a1048a40ec17542458a02424c0248f9b21aa099c7af81dd88de03fc0bc856481ff0124322860708e2171c8c6864d0b92030c2bf899d00fe19f405a8fd1083a1394883826700963e6c07f85530f1e07fc09fc027266903fe33e80b504ce14c42ca82f11e4101262d09035009212240984049a06a424c0258465231a0c6c03f83d1091a1434122804916ae18143ed866f0b420af407f803b282604fa07fc11301fd04fe246813f2882044c1408646827f12342d090352126012c09f803b05022ccc8ad8f9e809301fc18d83d1206a424c232918d091a14342d082450cde077c5998b45081e077447c8643004e0122122d0352126012c33e807f0b420af4246840d0d4a19e45d7849f0a1e07740ef81fb0bde23e4599864303263bcc0ea816f1b16346c00f8245129d193e87686468a1b012c8298fff03f61812024c04910610f4681a85a102610c6e03f85a1063605e4826880f11290c6e2329035231a143484988a5073616846f9853902f201fc0cb81a10aa64d5c207840d180a191c30e86290c1619f415e831b0cf21a4432788bb01361c0c1e848bb863607bc45d8de5003e4de490248bb98d64de451f82cb286e1d047558bdb15c6186c4ff464f8cfa0af433c869121aa07bc0fd8d9f122615ec9429205117631ac64682cb0e821d2475587a117b6193c0d78b1e98d7007c63584ce980b40d4849804b0b4219f432186c30c221cce131924303fd05e67f0862b08de40d43228647231a156c39941759b3e0c8c1b940ef82f205d40778eb497f307dc0f989be948b355c0d5949691e70f0c8ae463f9e0219322b5c69705310b8e52282e315f50e66242836e847f5024100417782ee3902103c62b22220dfc479908501ca1194103823f0ad619b431f907e847f231c2ad90a8840f0dfc842846511e603943158427180a00ac00b83990516231c11f820706a20bbc190813a978f431433a80f6966b197c59a86d096eb20542dc48078a4a519c5fc45df8b4e184412e820088a31fbc3f687a91d56177a219c4510866201a187c30f219d29161718a4487a334145ba8bc717950956150825485a340741e8934105a135868c1843099671ca4659806a982301ac06f8c1099f30a3c79543438d2a0d0c67c91609abf007c3f94d159ac6357c1eb8d60986725dc4e7825b8542096a1b3cc331a2a0f5c1b34e3d83ca247c189437386e60b72713c53f1e763a4a260c4c1157105f60be86789bff2ae457e8f1115bd1e1e0f987869bfb00ec1b74df18a12157a6cec69520fe15bc1a68f14848b041412246838d0a1a0c5784d8d8d5e1ac458641ad83ba06b26c4c7d70a7e2a8a67ec23921120d8419588150d9933ce7c8921d1c99164e67e86970b25234634b94331d6e2342647c4471e7224e21bbc32306ed31961d18656986b1abc934417f85760cdc0bf928898432c6c2938ade981f13642554a9785761934243848f077642223d5c3af04d5196615d90888caf1eac32b8659228a170a53dc3a515c5222e292888a91df16c41d28d328f670aec1a690888c8323bc32087b3152d29a60728e5a944f)) (q (ReplayFast.packedGroup 6 0x113e49d8ff5055a0a7c152861d17e2072c5418b27089b2f8c8dd443b864e14d486a843b157234dc5d283af07962e8a21dcff5006234da152c2a50c8d105611581ef27710a9620a8a4703962a0c14f8031054a2c9c1968f890eca1d3c21d8b0f1a6e2694095943a8877072c54180b50f063232152c2a5082a072c49d843b03720d3a21dc0bb0aaa372a20ac31f0876121c324829f00621b0c05a8adf0a362c3c358841503961134541443b863e072c541843b053e00c436180b515be146c58784150d6211369868d4e88770c7c49d86491ba611e42448ab915be14ac1cf8415083a2c9c6ff879f0f1a1134040826f046206e405f441d8d5e2b7c29587e30f3a37fa20ac617192a2c82164c2ab20f60b24a3543f980760a1a164c32b045605d20f5c1eb05910fde3d0888c87cf09dc06743898a561d1c3a487cb0f42170c32e836c870b186c3f143838cfa032a15fc53f0fba344454741eb8e8e1d2c3e588a0839700fc5238193856a2bf495581878a562b7a0c0c4cb19e5042670f91668127072c0c385970b2214d40c082ef0126042429881eb057e04140c942bf88e2181c21885c7130907ae0c08699021223a20e5c1870b2e164429a818105de024c08486990a62516c1cb88e90327000c6c18d8b1b0210dc31481ea830f165c2c881090a6a0604177949d030e012c1fc41878212165c2c8853503020bbca4e83f683032dbc0c081ef02121644298851b032616c442981cb030e2b320e5c109032616c4429818103de164428d861711c20db432e92810b85064e0c081ef02121644298851b0326164408482bf030207bc29a851b0b2e069c0e58a9312ee041416587490e3e056c040843f154a358c7d28006839716442988109057e0e0c0c081cb0f4613647494383959a0e7c55342bf83021644298851b03961e8c5f441cb83de0f9a0c9c8531616061e24b9220830304242c885310a6a146c3608597034e424c5b788530302268456d8b0b092e12a48aa87a313ee1c846ed844514850606084909316de214c1d785910a6a04140fb8d3a82133fd40c385910a6a042420a8181020a0a7c7a682ab083e01747678015002e4e6c3f382f918a2359c10c8d48830f165c08481811fea0a4420f8f4d056206ec4628ece830311d420a4109821202ac2f041099fea16442cb85351002041408482ef1bf60a447a6939d071210143f381811aaa02fc4639137102e092466d885e830306ec0c982f9039504262c885310d82165c6fd8ff51e9a060402583971fa210741c48109052211d45d88059119643b480d41819fea3f4420f415fa6fa3c3a043c3850876101c3768086820313cc2ae4005800a11dc2ca403fa9261b9c1008137030220f411d9289063a0cdc01f860b057610e41c1815f29261b9c100823d02fe0d6433f8101030e04146a2410196fe1b0c2838431020234e20c3c2fb057e061a1c1c827063a30946bc878f18f90afe14484631f6a1b1c9fe418785120bec5c186c30a0e48f46cb818b06621d7c3b0818708c23b1470a418785120aec3108187070506060af883d007e1834a4986e725120cdc0bf80ab0176378c2168593247a051c1ba80131d9e1de20afc83d007e182c30694930dce080421c823b047a08ac15d882725120cdc18e817f06b2525409a8141089e378c236846f08ca0a7c09b91a115a619fc97b815f0b52060470e8e1b057e37222d4cdc51c12381c15fc57113e61bf458b418185f60a241c187d90eb60cc415f81811b8d0e0e14486230c421b1c2e78e151c7a175c6f7415fa206057c5be916c828316a4074c1bd017d00fe15d882725120cdc01f813501d218b4140878f17ed03a618e883d047a0aeca308e3d066e1b34307866d070500fe18e883d047a0aeca308e3d066e00fc336838301d100fe18e883d047a0aeca308e3d29261b9c100823b104e4a2419b817f0c1e18b401f81410f1e02fc1bd80db020a04dc33f8d31179a086c69a403f8c5a0c7441e82bb28c2524c37382010476209c944833702fe48f43818281176206741bd86430fb61ca47808ecf002e00fc1e981370cfe350c4eb8cfb1a7a12d456247db8c5a20f411d9289176248f4373949302fe1de61008105026e19fc67d8d1d022e2f32381c2af06f6038c32646e7a9264f6419b80068d9b0cdc18e82bb12d919fe0fb866e8cef140c2ae466f83e627da31ed09d17dd17fe0d188bc83d307a47b045bf82e243322b2c33b1945154e0d991c88a1f3cf48dc86cc8977149426a923510590ee6a3a85b882e31e6c3a191cf0a5a2fca0a8c171149a10e40a84383863a14321b7c62b165105461c189c502e229341b78a9d03e60544508880d0e961fe47a08c69153d05460b88a4d02a23d0454f415182e229340a88a9b0cfa45b428d8383138a2a841b78a9d0bf6482c30d8a8887070e0c4b78171149a054454d867d06de2a741dc8a9f18d21fbc38c84bb1422426c94483370a36049489d8d9e89772a841dc8a9f02a22a6c1b78a9d0bf63e84207c1ef21250ee60b88f4114990e0e0a880c515350c0633e832523664fea0b8c171154218ac0a88a9b11f208ac0b88aa106de2a7445a8b29153e0e0c50882b518d21fbc3a7830123150e0e0a88a9b11f2325411e8d9c82e3054454d817114220e0c30e8c9508b223e21c1c17114220aec0a88a9b07720cac1c18a9f018a007c4b78a890a5e) (ReplayFast.packedGroup 6 0x10bc01640ed892e114206fd4191965033e2069034818f0cb46af40998fde1d0c8ea4087a86a4572026c533013100de26a8aee806b40ac6eb4001800237346a48b89202a0412019c709024500060008033185a3da46a4403380ba069c2268d49087a00d401b8105033e053405d8db51c6a03b406393c51c5600cc9da8b4524aa415c6608087086238ba01bc05d034e0e2201ac05d034e465c21e4001806a30b400089611a92029c7574001800200d606e80df0c99000600080df014602ac05480351b9a23048848fe4806b069c22640018002037c7188e350ae20132000ce35000238b401a8cc1006e01366e680e11c46036c5f58c2c806f01c402980df1c620f7c067804d01be38c422a83df031a30b406e8e2304f609dc7148e21006e1e543c987750f02182c7178387086e2f9c2038423096a36d42798d990622052a01bc3df01be00dc718418d80ba069c227404d9c72013471180dd01c2113a027c4f323190136038805301be38c422a83df018209f422b87910dea354c0c6823e806b00047168e35006a38bc0698c2d01be38c471a804f009a38aa027c4330f261e0416d404d9c5e01dc06a8dcd01ae388c02980df1c620f7c02683e71c41013602280d701a6310c13293d91c8100d606f8e3108aa0f7c0608035090100de0608480806b0354069805301be38c422a80c10f2200dc06b804e800338d400080351c5e013461680dd009f013c711404d806a38bc0278e2301c201346a4404f84fa09dc22c8e38809b0174053804e806b037c7188455014e01343c987810dde00d471180e101ba0e22027ceaf087900d606f8e3104f609dc7148e21009e330401a8e2b17d6152c61640359bb200d427984f5029a016c6da404f81a6035421e90191a9101361ef80df1c62030423e84371982035c6038e228003037c7188e3508aa000466080d301ae0354711804f185a013406f8e3108aa03043c880379aa600dc21e404f87be037c6038e308003037c7188e3508aa0f7c06080ab00e200046cc804f031a1bd437f87910f7211f421f84371c5638bc76284f30a9212bc8338e32800302ac05480a30002373406d86df185a2fac7114037a32e36d2000c07101be38c471a8455034e0fac3b78037000210147178437084910160268c2d01be3b944ce840b0b2e38dc355801f12410fae1ef80df1c620304055879108fa10fc21b8e2b1c5e419c7728e33080a047461643df81be38c405583d508c238cc1f583df1c56402c716446181be38c405584611c6e0fb48338e2a88c3037c7188e2d07c238da22cc60b1c41037e06f80e3089f029c1c4444d887a3ea46a44389887a3abc6a4423f9b6a465c6cc41cb96be1b0a0e3c1f32855064e0c99379003e0e220c9c19303e6064c0e3823f05424b2c94286b90d2209540e588f522564204a13425586420aec09e8c2b06320cac11582548713064c34c9209089a18dc3f79093054b1d0c20e41c7838e064c942851b27ee0bb431b41c78a364a14192900926f1064e942819311160a949bc92cb0712379c6159427065646a429c81c68713072c0c982a5089a0e243f7444da6f2136c35043898e864de440681ef212635f204cc13d01310a9600f93788503007c8d4423f8a4a14ac52c41cb8a4a14ac5104197832e1be20d0c1a12099064e44592850a3622fa0a4cf610e823c943a6906b18ce41ea041c2bb2189020604080830326291c2b281fb03fa0522040cb2115be072c59386af01022694296861724f9072e04181930f66291a0c3c125233505260418193148e24ec11c94a5179e483a041c9fb010226940e58a830542208c4fd81f303962a0c1508081134a1d9439b808315bd02061528187164e1abc0e58a83029227ec040822b047e424c59082a10df902060a489fb030e2c9c0408b1b07122c3c29f82a50d5e10ec590861903f20a043ff86bb0c3a3c943a58613058a1084976443b9a1640d2140c6af0c3207e435d8ea7151d05260c98a47064224ec11c9265087618b4140834f029110ee0c98a47030e2c9c0e58a8306762c8411c83210cb20cac15286af1b22375c56f829f0c2e3b021c4c193148e14cc09e8389013227ea1c4cadf054a061c59386af0c361aec3a583891642424c20ec1ef05950e261528187164e1abc56f861b05bf07e494c42a58102308214ec4590add061e0408193148e0c841a6813a81030a7458781870a6a064c5238321010243544fd8c93164207e494c86af06062c9a14ec1870d622b7c14e8b210c2e1aec3f1874b0f8602049cb82c50cbe3a0c2e1429d8a6a064c9908a46838f08e48fa408181020cac32c82a50102072c5418a47065a18ac5934081854a18ac0e389a5071210ec30e893b164e0a7429c847703461b3c1a782bb102235ec8628719010204945f7429d964e071c1c481cb0c3a2a0c14e8b2105be0a7c22642df863e19f405a94a504720b7c024429d838e269430e829d097a1074049429d8d5e14b488f81712711071e1c4831f08760a7449d8535135a50e40e380311642113c593846d08c210762448465083911b60a4888e88c324ec3168b8a889f1b549c288b08713291c22785351a6e071c59080311ec21d043a690130456248c0f78adf1d06185c1c4444f934a14b4230443b889e10ec4d2846d0cb2291a236c52d1ec21d243d08afd09824a6a232c61715bd118657e945d148d))) (q (q (ReplayFast.packedGroup 6 0x8e44b841f5819224c20e0c85d04060e0c49881690a6a0c940fa807300ea1b0c1008b79242a2da4188888482d3080c0e08d9f06ee22141018671053e0704192806f00e601dc038807510ba07cc12981690e6a19841598f25062a341ca38813505162434534916309fd0dde85e87511e360ddc9ef885c86ef080c0e08d9e84070ddc101845108de2432228c45108df01dc039912720d51146473852528ba05fc43943778406249448188ed00de01cc03b807502fe118485e92150eaa07cc3d7884f21760ddc49542039e82080a1a1c25700e201d41a1846f197e330c30585d119910d0e12b834300e201d466a860b08a111be03885d30baa33bc3058c98868701dc0388cf119890ce629485271051080e101883f0686036609e8533064a01bc039807700e201d48b688210cd62dac5b68b4108de0ce430580d701b219221a1c343126201dc0388885217a1d4c3c688e3032621fa1a1c20319b220fa101c20312861abc039807106862e7442e861b11c50d0e10189430d5e0cf6039807117de2e7438b874d217a22144718617090624c2101c07300e21d6c1a1833d110a42f43aa871f04062fbc41f433d863a0cf428588fb0ebe20fc09e93150da60c5c30586d88ebf01cc0388f2d17dd0d0e346807300ee1d7c1208877020a0d0c99192970a06140468b434380ea0bdc1a18eb71aa11dbe0bf881a8ecf42f415a87511e364c723b0c1f924291d7e33d806f18f61d7c1bb88188ebf14a4039807102b21c6c3ce8f1b0d5212f48fe475b80de24943ad8377109d1d6e43b88350d5212f40f9807300e2064c5f792b10e351cce29988be89f306cc84340ed864e013452b853f01da19d427c472d919a0c62103c2070326186426184cf26e9081e12082068283026c0a0433f867e36a2392cddf00011c0e4c18a5f035e2b52102c6ff04090dce155837323851bfe01585af046e1bfa0bac2ab02e91bfe3088c530c291bf635d8ee90e960ad416581f313691bee05380a901460abc01d9108813706dc04d46f596aa1b0a258cda70c99104665484b119d50ce619c831487a30f442088bbf043e32e2208c22508211bce08287291eaa03ba377c39f181d16060fb85f70de50dc61b8858083d714ac0fb8617074a07aa376c4d909aa2ab236fc7291ffa09ca366c273007a200a356c61d0c211aae8b88ef28d372bec516832d14c519b634a831f26360d3498c9271033a2ef436c464f9ec2118200dc58b003518de392897f0442086c69846239a1a2f2410d8d0e8c0f3804712821913b50a461488cf882130e8c08445e18d763f143a591648b73203423045b3803e1a721fbc1f7059608341fb87488b573b04a1b86bb053e07bc3ab942f04d90bce30b852705e516a60f1835e8b2f236c32244418a521e8c3d0879b0e4220143de84408907528c241459591e646da1b6c52b06d9164e30d8c9a8b230c0c61d416b860605aa2c6c5ab1bc1161e28f878a861f066c18744d78d661f921a9c4d706a50f2e1ea83ca8ae30c944be409f9ade027a2b1c4db18e5152e26d9252849b14a4125824d262515263448495065a16e437587a5102216cca3144f3865a2cd2118c74d02f1063615d818d079906fe3f581bf0082161c3f18f1b0461130600f8f78846306fc6c989ca837f08c40df8a4e8463130401f8a16837f13cc2608a1705762ad40df823089e713cc55984c1142e0aec18f867b0a922aaca1c80b5088a08e4862926522e2051a2a4c4c1142e0c7c80482bb04724224862832b0a9220543b6836106ba25cc14f81671af515263eb90fb190a187455185070c2513ce2608293142d130626084f31e82293a279c4c109e60ad43eb832d2256272c1938fdb1546266488e8aaa89e71f5c4b984f31826293a279cf4109831f5c55a86811a0108c600f87d7063e1fcc140861d0462293c2608aab09e60764333908e89e70c7c3eb87f30c3a1a0434e87f90eda0d7414f8dd30b1913063eb8e7102a108c615d82ab066e4a2441e9083236a08c40718bb1090e2aac77a94711b11108e211909286ef0bdc1bb44b987761962206c293081509765d4801304d21a9433d90930b4240d45d7840d1a16097432644af875645720bcc62b0ade43041158c4102f112a630b8e48890706342b24481898e0b546b5447d9b0e0fbc6ba44619456118422c81f7147911e60f782ee88db4aac32d92ac88cb07dc15082ff0e591186515840f08b3064c437445787c2349a005cd770016340a228c82b19ed113e90184a6889b06ac3b3443f83ee2c2a1c5c629071510f695182450d5910ce26c8aa6882308645e043d1997a331c10b8bc485c34a3c322409381261912098c687237503262d084370192193424785a10b8e424c4078ff5227e04c429a91050df6516c41841318b42424c33e86c302621ccc30a4131819216842e38ff5026103262d094a30cfa504c21983d1251a424c2e3848907560eb4003862d072e40ac4598531090616542088df30ac62e9c17080c887a30f442194437a806424a0a4c12b029110ce84985a10c2a09749ec4425a862424a211c64f11f1102ea08913e880f07dc0f989f8880b19fc5be43eb8d7e19ac18c43e78a5a1a6a1efca87163e06bc4d44389827a4c6a1c3c4b922410b6e1f68bd884ef02ec05580b10d2508fe01c80ee836b00fc75b419f836a51cca0e418d8b4203dc0fd81fd294a) (ReplayFast.packedGroup 6 0x42f4442871d0f1a1cec001883f00ee01c403a84830b42217430d82592462164a0a1c003107e00744548083124a1124471871d0f1a01dc0388617074a327a041c083121a0c0c4a186af019224c4001883f00e601c45ce833d0c322172041c01d1152000c41f807300e2148c04180bd8f62027639080458352055a001c07300ee000c05e87351e4a0114835890c808b000c0228303128602f4357873b013a03244718c93258102f6001809d10ba011400e88a900e203248a98930813b0274026800311c6027403b8071121a020c29087ad0f1a0cec43f8930813b000c44288e3000623ec00e80031152011485e87550f5e020c486830312861d443ce874d0d6601bc03980750d123e1c29c930b0a563c443ff88c30c2e2ea4498408380e601dc835404580062494022890d013a1ec43ab8083217a2212041c003124a0114486851d0d62020c42e809d0f5e201419d89310c2e238a04ec073012b3e4447d40458006020c42e8045009a2212022c003008a2492041c003124a020c486801d115201cc03b807100ea1d9c4428c83128613ec15081f327dd020e001807300ea020c8d388848107000c00e88a9124a379c61588e312860cac30d85270d5e4b82022c07300ea485447181ef0a4e424430b90931261000e00e8143013a01c400180bd008a0c840a54045813a01cc03b8d17010619ec05e82bb0d22460c0d180450c1a128496f4083813a02f415d86910346020c33d813900e601dc04a8d611a2d025609c80130156464c04a415d8d22143204ec083017a011411e809d0fbe08ec190815d0fa6058c804415d80e601dc0b08f970e5236f45ff82211b61027605e804505761a440d1867b2306183496f93c10941011605e82bb0d22068c04183210cf60c649328313008a0b4c0ae809d1bd6358476291910685057605e832105760c64038814b0005011615d832106323594348867b00ee01c403a8e511996460c5da815d1caa07446fb81ed008a109c2e6816523ed07b603a8df700e2332c7dc816503e6213a0e8c07500e2332c0218fb902ca24ac145890283471c5405ec1a3017a020c039807503a207b4845832d0e9e1d941ae93f1054206cc42741ed80e601d48d3886083a3020c230884300e201d40d982a103e630c47c541a3810621143b3886482cf1d3c85e416597a2394a0a5c167201102f641d868d20fe02f4041814b02ca1b5403a80731b76184403980750b4e16bc12b899d1b6e175c48f8db282cb4ccc346867b0c163cac0d18df120a1052e05e868d010619ec0a5860b254a3cac1c89050829702f40b281d10d1a19ec038807524024a940cd8dad19960b348bb40bd810619ec05e814b0536020c039807700ea36e414a862b03d9059633d814b82ca4e6205ec68d0cf601dc038807519a21f4c05e92011e563a043048e4e817b1a34038807700ea33443e9867b20a20a540cd83910c563682041c083017a1f4c03883272012058c00140bd863a1ccc33d814b017a02ec999847106ae0e2420890cf1b5a183496e414b87060c7439980830cf60c445ee838902961a34900830f1ac1052e5ee807100ea0e34666807500e22f740a58ca519a63b1464c84b503e90e260418bdd07060c7419392a507123e34137438980e2020c03a8cd707064a94669831d0e660e2466643118d220c42208c383254a0c74399808300e601c465a8cb7071232c2188c60b07064a9418e8733010619ec0388ec50862358401484510296502c23781f508e6104427e8311113513f68fc82030f763d12239c1f500e20e2467784b5195511be0388cdf19ba329c25a88ed120214fc473445187064a9418e8733010601cc0388cb5196e0e2465882cd195d0e2636381f5125614ec48a43838e66020c039807100ea0e0c0ce81a30fa632b43058f2b0ab90e0e399831d01064d84771867b0fa63d4c8678e81004e19e42af807100ee02f423b84730b4e0e0c12b431d863a020c03880028707339c1098cc4863b1ccc04183330dfe0cec830431192560cb423041f5912e2404196887081071ccc0fa8083032601cc03a831111a63654439431180e601dc358906b0f621d5c3d790bd260a21b2041c1f500e601dc041887b063a241a041c083070615ba0fac083064e0e24334408383ea020c18843eb8f1a4362188c3271fb601cc03b83111112245418ed06b0f621d5c85e4311864e3f6c8e881930622080c3dd831d11a61ffc30b890727e60e0e1329092863b01cc03b84fb0f621d5c18e8377a17a219218ec53f0eed0c46039807700ea226c48184611e52422a145c54711d9080e03980750e9a080c44c8915211621ca101c74d1e4a01cc03b807509f613f4855888883eb059c45f41439332050a0e0c4e51ee21224382809282d3322412b4143a7860c848658843019201c403a8b3d219621ea00ec20302861aa425e8169219600743b741698a5a05a438d8f1b0f3a47f20b4c07300e22fba0a1c14310ba080c038807502d20c7444290bd0ea61cec59f81f482d3050c42e81c102d220fc101807300ee01c405a828a838301c403a867d1262070439e8b3e828705a4101807100ea0c8c0e08755217a221411c8311016a0fac5a181431fd22d4a188c83f00e601dc038828b921a41ac3d8872117dd07060b4883f00e601c438f8bee82d3070410193a90cce05a403782ab1bc60a2c86588848517)) (q (ReplayFast.packedGroup 6 0x58e16582751edd01be3a1806e82b30564589860302c62c340b2c1f711722b3a0b1d09302b22c4c30181630d421fbc3a181ef101a28ec37381591626180c03083d528320be462a415982b20f541c5415980c2059458681f702ce27bc0b28b0d162205643a387cb19122b3a0acc67b101a28ec84d851b02b1059e5888165161a17f40b191810f9a1df456783a107fe0ef4576416580c20f541be8b110bfa0f5457689672389058e2668aec82b307dc4378aec82af4d740824153987a31b42eb8c808297156c36e414390c60b2a0a0ce7b0baa39ba07bc469193903665928303162d02f630b9436813b16841558de3101e0fe414381851752246433e8ef70646424c21b80bd0f8e06b41a081131b3e050400385ef02660dc428c809c817b50cc1e38f9e810749946059171009101de118874080eb1acc15a88eb0cc63ae43a085bb101901ce190813d1582168421b84530e5901c620a93f2808b422411c832b06c2189a00ec6af04b5000e001801d0fde16cc34284c11202000c00e87ef18d2011412b406f8aca07bc16282b309060f3200ec06f003a01dc03987a920d61d3c38c807111a642f45f7886d009a20a200ec083212621240f78737003a01c403a82a104a5020e46e873700e201d459f884880df3814001404580de2ba200ec003003a011409b8c6904ae0f1ca1986290b4e08040da830d0b8d011600e87ef008a020c3a78719017a00fc3a7877f01b242f443640d980ee01c430b90da817b01cc03880bd17de036441c40838fde00fc04140bda17a21ea041c7a90e9e01cc03b90bd010502760648536808b1b9c33e87ef0f521c64039807700e2027406484610872222427d887318f6011204ec1670fdd020e8358872808b2fbc40d401d803a032444e809d103e14d4001806f003e011445691d7098221143f783271d7e1d3c4d6866700620ddc6f18d7b211202341dd4045803a032444e807300ea320c07a88650ec2211200ec01d081e07dc44e401d9136027440f800300e601d400e889d040e211490a88650576320c0269089115a2264195853f05010076001889b013a207c0398075242a219419d88450326134c0419096800700740228003013b01cc038852d02b21c6c3ce914b112d020e30d8892808b02740018045010602f44278449035e1c6c38f8f1b0e161dac99f869126d6202205ec09d008a032442a800300e601c40d481530e363c6c980409d83e60a84001807100ea094c0d4873b0ed23e2a001c045000601c403a8819013a07cc39c8252813b000c00e881f008a0a8440c404581ee000c022852d0a3e20ca022c07300ee011438b8f250e9a41ac04e80f7217a1ecc439404581ee000c0398071017a01145f78832817b000c00e807300e22fbc40f4045800601cc038804510b21314417409d813a000c420801d115a03dc48a807300ee01c4480849b02c902760a5809d01ee050c4818523003a226c03980bd08c20cb49b688ec817b052c04e80f700e6240c03b80bd217623b205ec14b013a050c07b89030a4647443d78805241e246c30b88d8813b03240a180f723a2027448380f702c6234a04ec14301ee474405e816902ae23c4291807300e2027459d41698a460074039807700e242ec3d6878d02d221fc44e416980e601dc24d807102cb06a43d340bd803a224c291807300e202f403980772176233a0abc01d112d050e07b80031066055c3d7814282af01cc03b90bb105d050e001801d103e1d543a4876b02860aec20e8c0a829703dc001801d00e601dc0a5881f108220cc27d87b10eda1d5c0a182bb213242220a5c01d01ee01cc03b80710296245445681af0f4e126c480414b81ee474400e814b08921c5c38f876b0a52080c0d785a8829714a407b801d00e601dc44c84fb0f621ebc3ab8805217a219411c88930c2e10ec44e40f781ee059400e88ad0296055c49584490e361e74223890082af432c07b8889063e055c0414165a196020c33d830302d2059423041698296432c00e816910ca112438d879d088e21c20b4c0830cf6059618f909b02c34c6c281927082970074001881f01ee2104181883501061a3425d40f7803a000c07b881f00e601c40a5816082c701dc0388617074a4b043c68c9e829703dc00e88930006207c357807300e2120c44e8617173903de0a586af010601cc03a81650a52112438b87211d561d3484580f71676058c0b4887a82c7052c0b2848302c505a633d909b0526095c34382bb047205a207bc67b10da08e484d829304ae1a1c07b867502d3431484485070656450430940f781ee141496f416582ca000c41484831072185c0a5833900ee01c41d2844b0efe025441741658006052c40d8143105e1d5c5ba416380e601d422487170e421d343e2908b127221c20a5c0830cf6000c00e807300e2052c40f889b0a62426c0b0c8650c7a42f20a5c6af0106000c0a5831f0906055c46c891b0c2e20d4297807700e20fac3f441578a6240220a5c6af0106000c0a5881b08c214c403780c9038221ec434838b10da1cac12b414b80e601d4196908b0ea21f0c041800300de1e0c41a80c90a62070441c838b104a05a441441438006007403980751036422c40f4095897e3cba041c01d1152000c41f80730106249422487171e4a050c04a890c8287000c41f801d1152020c4928449028624c447187170e9a) (ReplayFast.packedGroup 6 0x6120f0c62b053a32540bc40fb8d62368a067c7bf0aed027e8b8813680f73d0434886a5013e01ec14e80fb019221e420480cf0c9a503434940fb9e8203ea0ced2351e5d054e0c99298823322bc0a940fb81f601ec08c87711c064d348ae91b7075a07fa08cc07b02324d348ae859f0339046634886a5097a01ec0f080fb281a032437c829d0cfa424c7e89069022a0bd4195828f21c247ac043861d0b4240d433c838f07364f140c98493104204640f68799094507b64b591ae823308c41aa825281f72dbc32680cf00f6507a04fc07b03c219f481a82e7208101ee2d08269013a19f42e485c7086e096408c86c104ce07b412e807b0516027c5d580fb0a222ebc3468ab1000d0a2e326828b0b9109760f685c90232099c2e3864d0d82096421b826904ba0a2e2b08f0684bb35bc56441ed8122172408c82670c9a24a42e341198b9210dc2e38269013a032412e828b0d221a940f68119039213a414a8021015a092408a84c6852b19f415e8bae85170974064853720110976064809d2232032412e42778192064c12c84610b4217242e381ef0736203434887490d4a1e8425e84aa84c31a2c6844259a946096212bc61d1819068e2348276833b17cc3478ff120ce17b207bc0f7033a1a4a0c2c6470db239f436b41338d0e490411586ac813b44bc04e81330646032433e80c50a6e1b0a099c323225e244c0998891030a0d041fc4185830a244c191813301920dac17b82d501be041460d41338646244c0ba8d9f087244bc06482571752001c1438919093e0a5c09981a30a31095e4898d9f01923bd4770828684a704148d7418d84a62bdc1308081212607bc12b88f704221fbc3a1880d031a28ba130c25315ee032412b88f704bb4ae415e869104b909662d094a50472406c5c7857e84af096457b89e504ae2994130828b05fe11943b2829500c2054214ac25714ca0a8414a428b84c2096457b89e504ae2994150860102a20a2c3b2829586c6069c411933f13162bc429a93908517098412c8af713ca1d0c98e865b271e064c96d426184b22bdc4f282ed0101096612b8a6513ca0a84064829d15e22bfc99f86af0eda2b0c30d82e884af3d04040825704b22bda12dd09303de497a12cc2110fde1d0c84981ef101a1b9c5174257810208443f7874303ee203401f8a2e84a706b45614231950a29941838a7684072adc3fd41fd8642179a061c5a728c218a47f892271a56030a0fdd4191c25021e170864680ab006c02a94710405015602a803f0036080c1a6801906420d241a594610c520da401d842d0c9603f4790800e80ab006c10887ef0f361d0c00f895304020bbc1908de7003230ac1958087273e015485081a70596101c3988539001d021e10082ef18560cac10887f90eda1fbc00f82ff037e021c99c8a5a810f08443f7879b06a501564dc89bb1e2226da00dc2110fde1d0c84981ef058a006c34b82b30b3e19f48ae84372081006e043801f0d2e16542cf85c7073612bc84981fb03fa08c410887ef0e8607bc40680550cfa1a64a51818d1b822e3c5d58edb1b5e0c2412984db1b16131c00d84ea84a7280c9e58d8f141908c61ac8f9500a907f60fe9092839b0cd43ae81cc8423084411880c9003e16cc3428f7915f628cc30b8ac684230844118c5b3003e1a84118911115d2134c3414231803e1a847bc84ce842344441db848f2109080e10082ee83eb0a1c4e1891883db19f42e5400380061ff2006c0030019028600180a083a3000c37b41cd80063dca0bec0030c3d03e60018f6480ab167c2e386970d4e1a5c0e691b70786092402a8eff0b3e10ac10883ab075a235c84a858d0ae603e433e817d27822ebc1cb84ef07860eb431d901b1f3e08e42758ea500364ef202ac697236e0f0c1d581cd04920eb446b90950b3e19f420184ef119218a402a41cd839a167c2c6867d0d2e528c81a88c92782359a0e6c1cd0b3e19f434b85e529460af49ee41cd8b3e424c34b85e91dfe01546ef81cd03a239dc201903483a319f425e841f294643041d682bd175e3b120e6c401206907060fb801f0382488c26041c18b6204b43719302836b05147d089aa835b0e940fb861703d6197c33085c324960db20b0c0c9063e43540b0866c834711dc7f1419f835606a4535418b83360674900417f9cd21e14636409989b2042203bc2cb0d7205943a3407582b201dc04c886b1616320c03a40f583f2195a03ac86b01ea064c582911115d2020451c859d15d64b6434584bf00e903d68888ae910d6020407a8c8313da1adc51c4169960a24d453841658f962f4a04cc099268605941bf4099916e0dbc55340778872320c04c812d00ee284a04cc09902d228d40bcc62b084505a62d2809902fe05e40f7909316060c2458485fb0c56242434a918b04c205a20bcc099101a1d043a6818b02f22c0a0c5c80d0e961fe43a0874d0132178c0bc8ae682ff29b403bd09303de01dc4064099813221d450f8ae9146e0e9461c4099803e09d404c869c82d341fc884832b053e134c5f64167a86e28e20b2d18d206905660b28b1302b22aa40b38a73039a05fc51d819328ba2bb20b3c00302ca2c4c3488159155224449518193160e13540d992350e121d943de811f267e0d7c0cf941d238e062c13d84551ee602843ae87b5066a51742a6416582ca17ec2b58b1082cb0594586909303de)))) (q (q (q (ReplayFast.packedGroup 6 0x4a240928337013a45b46cf8b0b0a36069c0fb8f1d059501b601f8a3900da2c2c06492f113da07cc1d4943680db01b404086b713d901b601f88d080cf07dc084403d80f6264201dc07b15cd00c600286c280470c7c32c82391c760d2c014902e80432b2c1e0861913a900461d28fc4800b03bc008867d0d7e001401e820120be077c63a400580221af435f86f3000a1afc0118273004219f433d80fe80430084008803101b6001433e86bf0cf61b7c4a982f8806300c400886bd0d7e506411f82ee806300ec018810509b62d6a01dc0110826019a018c0110d7a1afc01840238e520042010c011000a0084011803b0826193201dcba1000a2e440088b9f007608743928b7c80472e84010867b0082008c5cd83e500d9008e010867b0082008c5cc83f100db139c5cf4023802219f47db40218cfa19ec033848900822e841d78b990c520f2a008c079002201b433e83af008201f4011401180ce19ec383806700420214244806d08360014008803b16f6089c5c2408580da001404240ef800a191a010c00500ce100403680212922089c5c9402180da00840778bbb02362d9a077c0670912001433e867b01de2e542a583a50ac503be113806c804301b4077800500ce191c244848d00da1af435f802116ee2e5c76991431a3e086c5c6402180da00140338647091a09241138b731a3e00845c340ef800a0474042cb95044e2eea03cc0670cf61c1a036c0670cf601b43838b3680db19ec0ea848911d1019e002864c8043001410f821d165d0046025867d1fad00160108011000a19f433d82a28043001403c88d4802301e400280410cfa19ec01086351672037403680671766005c1e78bb700220f647998bba80f3001433e83af00f101f61fe83f3176501e600280410cf623a42768023975a0fd45dd4021800a199c04292c68023010433e8bb907ae237a002c005015a01e4010801100fa008c88b941701de0dd47818115020e2d345958117169503be008807d004601e488b94170cfa445409b8138807719f433d893303ee136c57c40318e5203ba002c00502220542002c0050d7a1afc725803b003e00c408281ca8063007c5bb86bd0d7e00c49ae8199027e2d9a018ce4b0cfa027a002c0051c9600c401dc375036e04b2018c0050cf61af433e86bf0062080433f803b165a1bcc5a7403b96e21af435f8145169e06640898156800b19ec33e8005006219fa002c0310cf61af433e8201027211fc153803b06ea1e3c2cc8645000a13ac5c04111855e038406e80a70cf60be40888eaf127d054633394131bf902ae05d80ab0731051633e811716961aac5b0411182222d8a09fc6bd0d7e045c59c8f01039504e633e867b04021012096c6bd0d7e041437a4111876a2cc207fc67f169d01164ef8788808301047a080448083051408880ff14a204b4195832d1432010432c89cc808303fc022813908ba25d4020857902c104b607f8a510272011409689750a6a4ad450c813f28ba054209fc0ff0a562a42096c04103520d7c09f876502e206fa088c04501fe04b40888aba825b05440bc81bf025a06b454a4179808a46dc8ae8ff103de0e6c25e8495089d059647a9283248104e609c81650ab201120b2c04502ca0bdc0c980ff15762ab452886ed036648d440e876514323cf47c582bb065642244e64165821601120b0c13f037d0516061804481ff0544022807b037e03fc2de413f80f6011209cc045022301ec09640ff8d72011403d8581037d01be046808f0cb20aec1dd90c51bba04e42b64045808a01bc0e081be80df0114020801f04221fbc3fc87f10e861db4037824103c2032406293df0eb20e1407f8a8d141e1b9c2a88a4a80df078406280c9008a08443f78743003e01bc4e489d1128e14a484981ef036a1b9c4db8d5b02a101be0f080c50192011410887ef0e86168404e85c903de20340a8806f02222802037c045042201bc3f74111828a16e44a88a150a8214a43cb40b78a5a3922022c0b7007e011406481bf02222a9c28f8a9310a612a2041c31f01920aec11c8082808b294c05b82bb02222a9c557813f12ee05940b0812d0089058605b82bb02222a9c0b0804585262af45f1853f008905964e78a53027e01040f98c33152504fe0888aa7155e147405b82bb00820c8409f89cf19062af4062853f037e18640fc8805229e1ebc3308655091642e4667413f955e02dc0208293067618d40df82f3152502de05b89cf14360444553813f019202745578a5302ca25dc09581af1106078455e4165818a04fe50d8111154e214c6a340b7943609040888aa7027e032414e8aaf157a03144bb81f327be04ac3a092d5016e485209fc111154e06fc30c81f9286e14845494111827e273c08881bf0c3207e469f80410fc61e7435d874b10a649ea088c0c512ee05940648aaf0a5204fc4e781f302f2294c0888a1b286e186c5494111827e273c020883d02222a4a0bcc13f139e059414e81f3157a25dc00e8a9282cb25dc09f89cf037e01042bc413f9526059409f8533064e435469f81bf0c2e094a09fc16514360ad44bb825d019205e404e8aaf2126294c09f81af190d09760b28a9312ee286c15a8041037e185ca27425395ae286a0b2ca93090606fc30b82930102010402689770a5e05943f4410395b2040c26f42318b6a119a0f6c2c11ccd061634a862b2222) (ReplayFast.packedGroup 6 0x1402b40cb800a032a02cc00500b1040e0028d3681db00145d740db800a2e9a066c0050509031e00281e6817b00140ec40a1800a411a04cc0050cf102164d08c6328a6290a03ac0052185008e99c89f880131bbc020400380123d04001402180c20102001c0230042000c020806114de17f453083bd00ea05fc636829f096101d60018ad08047030c004400380064e3c004400387aa01d40108003010a008c2a08a6a810b00840428008800700840048003010b3d04530400387aa01d4010802314d6132c3448525100e111c1c3945d0f36043c18387bd051215dc2ba833103621d7400140239e820022010c021010a008c0fc800901324e3c020408580460214357861903f2054a03ec06f0665008e0108023010a1abc03e85f10c2e2afa03ec0230aa60212011c02315ca02840118b0303ee008c22c406783ee1162011c0a10046002434889eb254601044e38066804700244cc802280770cb42d54021801201ec01d8009004600844cc89ea80770214010807d0012154c01d40a180f6002203ec00913d209dc5814021801201ec0f982a10482008c05081591b1a23d403e83210576008496b81f305420ec476040a180121a44641907f00fa0cac8954009801202160c28158801302f410887f90eda1fb475587f50faa1fbc3a7801f0d02036c011814d01da040c04289bd109a26bc6228f89018e47740c1827d019a118c05081d1045e1c3c00481db025e5082042c0bd042203b408193fb09860212081c005004603b405e82110fde1abca1c819327f600843c440858fde1d0c04289ea81db001408180bd003e084406d8023020e34dc0848a6d140a29ac39180ec8213041c08180bd04221fbc3578109022212cc50f41118dfe008c19380bd003e1a0411c830b0cb104260028023064e34dc05e801f160628d437f84d3047219646908dd6820f040c05e82110ff21db43f68eab0fea1f543f7874f0e86007c3408023029a041c6228f89018e47740668183053e09f423180a1045650c44914107800a008c05e801f01b629b469b8a6b0e46295a050c32d278e0c1432f82b9056e04bc38987110f6e05f4050862100a61772081c0bd04221fbc011909303de0cec3cd8743101a493c0648193017a118481a84d3121503be7bc87f90eda1fb475587ef0e9e50ec7918c4523ba3e24063818905060334231822e81b702f410887ef054a04da05ec0db161607dc07780bd160a4e1c56680db1616185c2688c64817b001405e8d37004503be56680db1616185c9c38075286e28e435780bd00460c9c9c38acd01b62c2c30b82390dfe00fc32c8dd710ae29c205ed387159a036c585861713da07e405e8b0501de29c4a1b8a3919062b4c1ca894521bd03be06d8b0b13da07e49c38acd0c2e00fc0b340bd93da03bc51c80db161607e49c380bd159903fe002943881df0014a1c802281b74fec011833b27f6008c51c809d03c229c49f99093082a0562036c3a30081008e011803d84221fbc3a184790595008e01e80410046036c036843c81b7008c06d80c91615036e566891d007a01d40368a71132a06a440e8a390d5e2cec30b8721045a036c0aa832b030e27b206dc91d25922b32035c005213500f6035803d07aa01b406d8a71086624740d480ee81b7138c035801f07cd01ae01e8023132a09d4271869f0fde1e6c89c8661094e0e8c0648990807b01ac01e80db00d6261c266806d00460f5407f82d113260ef42fa806103ee07ec63640ff81b63fc2035c10501b6008c1ea806109b22f8401c806900d637546088d1b0026029ca3d40db80da12f406d80ff0352019c03d8a6c81ff12f4033803c81df48d438492ee81b70184002806d020a036c35184bd07aa048c3848743058e0acc0778bcb19163fac25b810281df0f546ea8da7189634bc22b8d2881b70f546918c8b1fd6036c5ea81cf00ca312468a40db87aa0174878900b02d9008e320802300f603fc4c881f7131e036c0d980ef02b21abc40e92990596255c30c874312961d942d440ff80da067c07781590046036c03d881d01fe2c0c23082bb03ee0b2c3a487430e3e1d941af8f8b065627a48cc8641024a2d2207fc02301de0564036819f01fe1abc34881c90d4a041425e81f70be208c469740ff991e00ea077c86b0045036e0368023018629bc03d8a6d10d605643578a6b0bee0bcc52b402380da008c5358a7100da212c4b1402380462c144c7872715c9008e0118995035e036c0f0815923922baa06dc0231616036c51c80ef13da03fc104815881ff265415d8cfd15d503be01192f1132a01b430c80ef054205a2077c1f90c321abc32d8ad300ea0b141c0874701021f2c9af402381b6008c077818502b208443f68eab01fe2644103894b0cb224b44c340ff84221fe43b687f70f8214a40d78f37065619648698ae7040e2782077c2110ff21db43fb87c112ae25640d78a29099215f490981588047036c011884b12ad008e0f081590d021abc2d0884b12f6189430d80231295036e15a80db03de20343a1876501de20343a587f90421036e17780db101a1d0c3b282b501df26540d78c190e8a0564195869520fd036e177843f132a036c0f0815881b706bc1dc8aea810b4f7c51a406d9e8201b417781ef003e058a03ec07b146901e691a87bc80db01b404e8b0b00f228e415a81eb159901e60368995000a)) (q (ReplayFast.packedGroup 6 0x33a022cde90bd60112011c2110ff21db43f78743003e37a4a1488510131004e56e8a2313b2071c52d400f830a003c01e833b280d003e01e8321017a08443f787a9007a0c8449782bb007e015434c806f01a2079411e80130a6604f4a3881770656008c29c8605001e3dac81f941a802737a402a803d04221fbc3d4806f002603440f282bb007e1a641718023065651bc09a9334804708443fc876d1bd2008a009c2110ff21db46f4803f007a0c844978013005207f4171832b00470a0401140d184221fbc3d4803f057600f419083190626049409e832b0006034430e80d680df0c8449782bb009a08e403790c5000649946bd8125069e18b406bc613084241aa068c2110ff21db46f48d5f0047008c5404099901a07c4077405580aa0aec46880d12866041c3148031227e177c17785330ad5015606c869701a201541b484ad040203fc17740558d2e169c04c94611be6428c24982110326035c02a88d081b3036434b829901f650ca083c263064e0bba07dc103016a098c17740d98326136c2d386970132124c838821081af1fbc3d48de900060b8c31884f681a3169c8db9433086e10347cf40cf9bd24f7c4df4085832648e2041c327020d01ce288800280d3138475d9179267e06cc27c80d104f6033c090818f0a7a073202bc07327f500e63398112806b0e7c020401d80ae00e44d0852d006a00740a34035806a015e00e81631485007600e803f14fd00e60b0801d810627dc01c8069000602144d08359003a318c64980fb26a90076041803900ae007459240838106021402b8239134200e4034800306b22c946fa8c63184e049447e408380ae00e404289a100d2035c3b28082810b015c190803900d22c9457c89410d12021479a88150eda02f479e8b16810b00e402b8321164a02f40a94057807201a41ac8b251486313c57c89410d12077479a403995f21a5401c843914fe015c58b8c59099602146268a42810b02140018057162e00e462c89a1087229fc0d482bb069a04bc23640858072015c62c8b17134210e453f81a90d6202140c080a105760d34092919913ed015e01c89a1087229fc0d48303006a000c1e286b10a460554521403980ae00e452140578d8a042415a80570006447458b40a182760944989406980d22c9405080d882ab3eb497f832b02aa056c0928251233627da06cc35900ae2c5c6318c5901b20cac15d8af9025e152c61a412f80ae268409d908913ed036602b835918c62c5c1af87631d564dea034c3591486313c0348057829a015c09780d902b200e4592412f82ae04bc0508a7e82af04bc0ab8a7e825f04bc1ac8160825f059c097415982b2290a0b3c14d00ad04be0978b1682771ae4127922d0e361c7c78d876b059609341b140358d7200d409d853100d6324a01ac00302ce290c56d8c930dfe0c7c11c844503de0b2c3a487a10b0e110c01a836482cf26847b0812b08b61d0453f874d0592324a0b1c2b5058e1d243d08c3e82c3032c53f4109964a15a406c869502060bec084415999262b6c293866f286d054615d804d218a01bc00181251af605447a1415782a62c5c2878af882a72c5c36286af06b20cac62782bb185651bc00192f5024a2be47c887af100a324c1ac86c503c6313a0a8c7650ec61ea4755925b091504ee521945d15f104be2928c93025e2c9409d8039028f443c521413b8a4a27dc6498adb089a2682097c1470d5e324c56d85690a9604ec29285690a96324c0a889a10d5e14cc86f812f14fd05463579308828f150457c413b800604e624b8525082d04be192803081af0c7c0a68743083a111200ec9f70cde03fc4d0801d15b5028629880a100d627dc649866f15b6007412a89a08143290c1ac8bc3225627dc08180698f06268202bcc8d020d00e61a6832101fe04ea012d16f09ca010402b8153007209ac012803922de0284272816b202e00ac00b914903fe137449382d31e55009601c81530142015c8b784e5008209ac0348025202d01a614880a10aae155405f80d70072054c8b7858500ae1394020826b202e00a492a814702de04ba01cc0a10aaa155c8b784e505d600e41488c28807345bc272803902a602842c2855500ae01040b583032832054409c806922d2004c00b8147086205bc1b389d7129105468b784e5189504e60ab813907da0f5c6768e17049639a209cc13902a20f84672824b1c1d055e0ab815907b6397c706824b19c505667358e19049633d20abcce91cca092c708412f820a04ba050d2a50d1a1b6c02b916f09ca01040508153110e09aa0a9d16f09ca054a050c68d244a452416680a080af015c0ab810480af015c0abc1b90d1a45bc2c192a50c8601ec8b588ff222a10a202bc68d22de160c36d858f22920b540ac84c7049245bc2c192a508d6516434686db0b1205ac247900900ae055c05f41599e6645ba0abc3510651054e03d83ae82a3382c1258ce0828f0c0c346818b28f616443328146828b2fec27a8c5a827f097c01841399cc60f8472e412f825e20dc16d8bde825f11f45f2400d801a1dca08ac115003701ec53386990036298c9d082110fde007c39f8a54825b30ac001401b8036228c34c93a104b5047626a8e2682370da40c6411594c606b452a4005800a3afa089c005034904460028c7a821f00149d44109800a0b0a05ac0050169041e00291b280af) (ReplayFast.packedGroup 6 0x15c30b810700de042404c815723aa4ee4196874104563aaca198c850101015e001809d0a3606140aa80070fd2015c3e5842128c22f4c04040578a6a061400181550a361ffc7928057011e1f7423040578a362b5c003400f802206140078057000500b635888050f5e01fa001c007002216c40a380030d62147c0168113074a058c2f0407f8b36194415f402d8c32000c358851f05bd00662108a26800702ac001400f87660062001c185013a000c03f80a3015a02bc058801901aa032c0a7400381fe02740c2800f0006030406a80d308ee3282007c32104760c6418b8675293d000e04e80a1064207b4001817312be23340168319001e10242ff400380063f8c06a4003816a0274190800301c2038c053832101d202fc81840e9862e02fe305864a800702fc0eb819528f2000a05ac1b701d1028605080b501a50046008865881ab02ac04e80d4801314ac004416782a6443a0b0cc7f12aa300a0adc153253105660a985e082af07dc003413b8276020c29d808482a30f541df404187ba01020a5c3e30081050e1f78040827b0fec020412987d20102093c3e50081048e2fe8040821f180402040f987da0102076c3db0081039e1fa804081bf136402040db877a0102001c5130005035628a800281a7145c00140c1885a000a05dc509000502d621780028167140400140ab827a000a050c49d00050276299800280871214021409b816202aa046c90f0971022e25f854881131eac020407d820e03ec0a9810902de02843578061830a026202fc0d9035e034202dc6911e661a92028c2610221012e648806e80931184a4b9436806331bc230401180620c7c195802f002209c42b280070412012435a861700fa0142024c0110aca001c018832b005e01240fb804a809300c40178239286602040088565063e09b414f81930656012400381930bee0d1a008c03104120042026c47b0081004611c80310656096401781ef00960c7c00391330022185c08481070132014402680030a7e0542028c10902de16fc07d404b8d5e196c0ab809f0e8a01340b54011a8660204003859d03de064c00881611f890046a198081000e16740f78193005e012c0088108809750cc04086870b3a07bc0c987ff1f8a498435d8dab1d56056c30e8c85211e000c33a804d06c233fa024cec10211011e0d68098806300c405d819b178e0c7c05a80ff019210c44c28444808718cc3224031863e02d407f80c9009245c4222402f864600c405a8003021e00bc020809d000e44bc1558287123249fc243848f02b20ebc14b80bf03760dec02d85ff0c1618a404085f5014900c6191802f23fe13c406f8041013a0ebc0ac806118bd00be01780430466017c05d912f055600c419f809a806300c448283231c8a010c11983c7055602cc26e4031805e010c119805f011202ec191912f05560994025804700a200c445381c3067e0dea044c0bb225e0d143158a8b02950146028809a80bf44bc4e94031813a0f1c19180310a3607bc0218081045608e4003805f0bee0584455405f82aa16742fb805f02b622aa02fd2610c2e01bc07d8563028605c490a812703d20cbc0d581290e121ef4091811f1e9e017c2a280f88097010c132809d0791010e017832305560274137826d00860b740b38204805f00bc155832304de022c9d3837302ea09b4018912f013a375c4c2820522e216bc06d85050acd00be04e82ab064600c489780d3078e079424686490c1208dc0bb808d120a039c0de87e1047202741558323006244bc069848d078e1bec11b86490c1207940bb808d01ce06f448291711a9a0f24025802f034e07bc0aa860b0182001c120836513ae022408380fb0ac61bc40a181710c461c043849185023d0236191808d01aa022c13f837b05ae0b34076853681a7034c3664177855619241918031013a44bc08781c3020a05dc72286cc82ef039c132863682571a1c64284d7102100760958bd6800f001c00e4167800e059a0b7c0070e0505b600386fc82d7001c1ef4169800e0c6a040c0070101058e003867e82c3001c53d415b800e31720acc00710a5055e0038ad282ab001c6d24153800e32ea0a3c007192504ee00392f2826f001c5184135800e2bca097c007141504860038a788227001c4ee4111800e2b12084c00714bd041e0038ad481f7001c4c140ef800e266a06cc007129d035e00389f281a3001c4e040cf800e27fa04fc007150d02660038ae2811f001c5244085800e2c02041c007163d01be0038a2480d3001c4da4055800e25a2022c00712b900f600389a88047001c4f3401f800e2632007d30b0005001e00380c90109001e01e8007064e003c00f912f0556044409b809f0dfe08146eb808f008e08cc2b881b703e9007e00f802300060114041806f1bd21b9400780551f0a281a02ac18500aa4b9c3fc876d0fee1f04386921f065a01a2041c007020600f2037c0070482003c02a8de9162a245c2308a750bf63c8c7d081d301dd011600380231bd2061401e8add02062c6417180030a4206146f48a8115f606cc3cb4023807a020c003c185001e00f410887ef0f36008c2d093fb060203242e384530c2a1844003853303260e6c30e832b16ca357c24984cf0945008e0c2800f1bd2153c10887f112a6004c01189b10c720e12011c18504221fbc0078de90a9e254c02287430046))) (q (q (ReplayFast.packedGroup 6 0x1c01b8d8500b6013c012811b0bee2bea027c02f022a01846ac804f1a5206cc0c28af4809f00bc0cb40378002016c03d8d8716b201840278037097a13940c98aef03ee006c91940378002361c03d85391b063fc404980370bee0632027c02f000215a46ac807b030a018c8c986f903920644a068d19117e027429f805f09ea2b1c6bf83a5009e35c2031c02f022a06cc6944061843a089c1118d4b17be377c6a0405f95f614fc577405b9b0e017c02d8d5900c235c4073878517bd018600383ae80bf35dc031812701da360c7ae8d7080b7016c6b880e718962f7a02dce61253d015e04e88be80ab12f4028c6a50001012e00084bd16dd012615d946f024a23940554047805e0452022c0451c8e08941118c371e02181a022c219042e085463c8f011cd500a60858000802f402c7728ef1002e0e4c032802900e5010600082bb00f6196403590c50b8a0d2c8b8947a807f01b41fb403d807a35dc0a18d6c807b052c0208d708077016c0004033817a525a017cf41000100a67728ef1005e00a4050402f805e00cc01d803d01ce015c600403d9d0a13d46df403b827a03e40a24033806604f407c8c60806731dc0738e8a805f0584052814300fd008e055946e803f06cc00ed2350065006e2da920480232dbc000400f9fe20002003c07b000100160108228800702e479f4001830a000c002800f02aa064c000802f000d00160828004800f006c0b640058006064c00d84eb03aa2d749194003800200bc0c2801b0192001c0b180050006011c357815a800b00140658000800b0324000802f02c606140aa801b02b5000600d801d0002064c72440018192004400e8185003600043a387410e961f2c755874d000a007c357802305d2000c03740058192001c35982e90d76054c0818061022607e427985c280033d8406480230002000c002806901924a54003402382a6007400d8e48803f023c05b800300790046008852b0211004600f8185013e1abc00d86bb0e960324003801123aa04ba00fc011025e061404f86af0036064c35d874b003e4754003401f8022006c0c2809f0d5e064c35d874b084a04ba008c185013e1abc00e801b0022045424a801f0192064c2a18120803f0344357801b000e000c0fc8158803b007401f8108803b061400f8001003a006c01183270206064c01d803f87360e9481a80068077055404c803b00dd008e00f8001003a0e6c00d8023206a001c03683a5007e000400e83690096020201fc01b0326012200ec3210039008e0c2800f02aa17c200fc39b030a006c0a9801f00a200fc011804503e64a62022c6af0cb6011401e84bf0f0d008e0c280cf00be47240114051803e03240b1800702a6006c0519298808b1abc042403f830a020c35780ef01ae006c2bc8d5d000e07bc2e6401f830a00440aa81530036007c3f1879d007e111c09b403f8036059a00fc0110036059c0c2815502a6006c23087e301923c6c9808006803b4354001401b8036051c064801d0c36035c0c280cf0d6a007c06c80450046111c2a08441007e017a022c01b003a186c0a380c901ae01a449b8022803f033c2d0800f0602114c2e4806901a250cc47c81ef04ae020200ec01b028e16840c280990226007400783010b9205a408481ef015d007600d81470192044c03e803f0036051c0648107015a05a200dc185005e004400e801b00de185c00380c900e2011200dc055030a1ad400d801f2126001c30b809903ee014200fc01b00aa061435a81ef003e001c30b809900a30cb415a82c502e24ee43a08811045650cc36880510101007e0f78055029a061401780110d72032481a839b056a0b143a487a1038a007a00dc02f0212185c00380c9024224dc00d4055805e0074045807100a9022e0c286b9016a424c0038617013203ec08181070222150404540b5830a07bc05a80fb007a185c00385a1081a4ee40998080816b0074038c09d000900760178011003a01bc30b8007206a0e6c0c2808f00de185c00380c908c214fc35c82f1026e10d49a8401d830a007404c8617000e40d41cd8d46803b211c00e8617000e0524064807101dd00760848107065a040c00e80fa808b02d4022408b856a022a05ac011026e023c0978461016306bc8e440afa772091c47a401f826a04dc00f808517fa0452056c9370221029e0c6854706f1028e0c286af008d02860c8906e80ff370c75184f51d3d018e5ef8d87025235da02bcc7109ea31da016c76d267d006660b87408003061400c802d0c2e001c2d08063001e14d404e80c5081617242e3809b0102013c80d93db046e43b42bd864d10b60be40008101028100b6084809900ae003c037832d013a125c29a8107025602048db81ef02ca1a2408840198a6a0274358851b0ffe003c0c284970032027c0978121056a50dc01686e103de055c34380a08033027429a86b10a36018c03f818501d6003c00c80a308c20bc409c40a38d620bf48a781ef2126055a00cc51b0d621aec3b686c100320d7404782a10b56033a03fc51b013a1ac435d876d0ffe1d34007806f021201fc03040a1a36e020203fc51b286e0ad436093c71f1200ec12181128033146c3758be30d62146c3ff8eab0dd6194c00c4063830a018a038c1210c2e186c00380d700e2424a031c5350276027200cc51b00c6006436740578a6a02740018007030a) (ReplayFast.packedGroup 6 0x746b980650156162c2c28099002e00f2005c005000200dc0bd88ef09522602002c001000a00dc4cf4005802a000e0018005004a0614000800b074a004a005c047006e064c000807f00b612fc0af4003801600140368003010a043c1fb4003801a03fc01b852b0002015c15a8002801b0004009400b8002002c006804d002700dc039400d80020032005c0010016003601b807e801700140c2806d032600dc000805b005a0632002c001006e018a000c00d000a000400980070102061402f806f0a5601c402a81031d2601a43cd811d00160132009c001001a001c035852d01020614082805f00aa48d4005812300620ebc6ba400b811601a404a8046800300140068081030a001c00981930016000458c84d500362bea000c0550002064c91a87bd102243ec195832d003213e403840198cb21182005c013000e0614005800d132e268c2a989888027001c0c2800b000a003408189a3000201044ad832d00323d82005c00b030a001c296800d01020154014802101162bec00d8b18801714b400587430f360b1c330804b0949002e00086870e121d9440886cb029a02040828055029a00a40d4882300ba008408f829f011604340328034800b00140068007001625340308013002b020402a80210051004e0038061030a27e44f180b1004a27c2005c045000b00340058081030a001c4fc805f080e0a8416587470e861cbc3b2933f1632022c09180048017001c005800d002a0cb419580810d8a0154013876500460b2c3a487a11d2604b44d882a1267e118404580090025008e0058015065a0cac0f9946d0642008c01940278e861e6c1658e9303e604b4a36401580021a1c09886cb1022204c3a187c9058e0b2c32f82232451002e003800d011e0b2c3a487a1010201f4100800100aa3a4c00a80270c5e0144015864d001600bc05183d100de14ac89e402b8c86219a013c64500760aa200ac5cf013e00546a290450af500562e781e50c5e4f540528015004e00ac8228567181233ec02380bb1a7a12d46a1400d807202040c28055001900e60fb8076801b00e42fb81f723ce06b42ce803f0b820e741d3911f05961d243d09121094a126456388110fa2000436485d90bb6117c029820b001a054201fc7cd0f9e1e843a592ae807317dc2ce806d041900d6405835b1829008e15d8023224e0122014c52d03520072008c10f007d000e01a80df2589000600885cf0c3a1914323803b01ca021c03d80250136000c0468d910af6046401c8203009e016400085d30ba2366c08b8dce8003187401280811ba200a40d98105000201c2043c61d0c8a00ec2e785f902460244010811918fe025c3638c5680f7267404d860f0b5a0f4a03cc1b309aa01e48e3401180f6011c06d81230b9e1874010801115a231b479987850c9501ee040808b000e01440c98047097a0674034807b0b3a17dc13c40398c3a191c32285cf0d8a0cac3638e430342040401c860f0c2202cc09f40038c3a191c362808701420a3400182030d8e390a014c481005102960638028813f0b64014409785a600a2027c2d5005100b625f802c808b00a4120800704020294027808b008a041415080210112355c0d480df25763e2a044cd350f0a2f32027c105032601940038089048229140274089848208040f98d1c809f0194120820116a2347404f861925310116022819303e60b2c3a487a12242011a022c1f3004a0b2c3a487a101be011c24a914b089e01b4003806a8087186407a402da16a3c3a00dc1b3088e21bc00e87a3044200b2005c01b001600dc92a83cf22d2001c044403180da00d4037401b801618fc00d800b0086001c35580451845006e00580311ed23c040548eb5208a03cc078801b042500c60058043009e00a401882cf041e19149cd80cd012e1062018c28d208a084a017c02f253900060188000802700bc0094087805e021a055c02f1fd502960178244814700bc7cb40a1805e438204fc02f0dd102660178c8a81230244000408f805e2fe2045d2a30001021601785a28107139400040818d22000203fc02f14ed01f6017889e80f700bc52c4073805e2972037c02f14b501ae017896480d300bc53a4065805e0722031c02f14f9018601789be80bf00bc540405b805e2a1202bc02f1411013e00394811846311c1118c788087002c021804f000e1aaa027c0451bda087c70c40438002002c02e807b24aa165c1724025a71e000200dc0cd0c95002e0008d87001601ec0128bdf044a006a012c001005e002c6c380611ab21244a06807b049203747de8d4b0432006e1008d408017000402d938f000200dc0c2800b0036015c012401b8002061403d801b1b0e04046c2853b1a5a17dc053403781860002012c02f039225ac694400b805e000400d805b00521b1424a807b004a064c12286a5097a12943d1879b0e961ef4987864f006e0aec035831f0c9a1914156804f02ba0c4c18a8d130086231c11a867703324e6c005404f805e000403d80250036064c01482450d4a12f424a84a50f361ef498780370c9a0ab43d1874b0c9e361c12482d50776006c0d1864508ea002a01bc201292e3502012c001271e016a00dc001005e016c0128029048a4a8c0c986c51b0e01846ac8007006e36141248b590006102415886a5034603dc25e80fd233648cc6b4869b0b6e006a012c0011b0e)) (q (ReplayFast.packedGroup 3 0x14b40c68495094a1e8c3a59300801f0014005800d030a003c58e800981060022007c1850a4a003c4fe8043074a2b82007c56900e22b8435880a70c2e04e2006c007030a2c8a005c185097a00240c684bd001e12fc58e4009800a003c244877b012500160038037001201b400280df001602740388075001a0ad47b092c50e8e1d2435c87cb0f42129c32e81f70b85003600089b3021e47ba005c0090a3e0042004c0050006000401080df001201c428f8c1d003a29040d980ff162900260008021000608044fa81f305420b2c044874922d23c2c3d08c1f001234ca002c005075e000c082800b00da14b40d480df1a4a) (q (ReplayFast.packedGroup 1 0x15a40c984d5003d002602e8037001200040058193031a0034007c00700ce2c52006c0070a8201e4001400980120012005c001001600340c2800f134e) (ReplayFast.packedGroup 0 0x1b8001000a0094001800f0319000e00380090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28829 : (runProg 6 (evenMask 217) (s28829,get4 s28829 0) p28829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h42 h64 h76 h84 h90 h91 h102 h106 h107 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u42 (R u26 (R u12 Z456 12) 26) 42)
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28829 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5509,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1845,Z6774,Z1845,Z1845⟩,⟨(R u20 Z2682 20),Z7517,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z247,Z4404,Z247,Z247⟩,⟨(R u7 Z1143 7),Z5642,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2055 u56 56),(R Z6883 u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3019 57),Z7798,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4619 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1469 u30 30),(R Z5816 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2323,(R (R Z7043 u10 10) u28 28),Z2323,Z2323⟩,Z3425⟩,⟨⟨(R u7 Z713 7),(R Z5007 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z6386,Z1659,Z1659⟩,⟨Z2484,(R Z7159 u10 10),Z2484,Z2484⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4072,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z982 20),(R Z5535 u102 102),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1871,Z6799,Z1871,Z1871⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7568 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4450,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1193 20),(R Z5679 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z6899 u10 10) u116 116),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7844 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4665,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u126 Z1536 126),Z5855,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2356 62),(R Z7071 u10 10),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3458⟩,⟨⟨(R u71 Z749 71),Z5045,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,(R (R Z6562 u28 28) u116 116),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7265,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4119,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z5572,Z1076,Z1076⟩,⟨Z1940,(R Z6827 u116 116),Z1940,Z1940⟩,⟨(R u117 Z2866 117),Z7614,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z334,Z4506,Z334,Z334⟩,⟨(R u121 Z1279 121),(R (R Z5718 u102 102) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2244 42),(R Z6961 u28 28),(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R u126 Z3209 126)⟩,⟨⟨Z641,Z4730,Z641,Z641⟩,⟨(R u91 Z1585 91),Z6038,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2407,(R Z7090 u10 10),Z2407,Z2407⟩,Z3563⟩,⟨⟨Z800,Z5245,Z800,Z800⟩,⟨Z1788,Z6718,Z1788,Z1788⟩,⟨(R Z2584 u58 58),(R Z7375 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3762⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4251,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1105,(R Z5617 u107 107),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6860,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z7708,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4535 u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1379 91),(R Z5746 u102 102),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u12 Z2261 12),Z7009,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3319⟩,⟨⟨Z683,(R Z4980 u102 102),Z683,Z683⟩,⟨(R (R Z1630 u30 30) u64 64),Z6178,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2450 u107 107),(R (R Z7130 u10 10) u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3613⟩,⟨⟨(R u65 Z845 65),(R Z5277 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1824,(R Z6744 u10 10),Z1824,Z1824⟩,⟨Z2655,(R Z7481 u116 116),Z2655,Z2655⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5516,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1851,Z6782,Z1851,Z1851⟩,⟨(R u117 Z2758 117),Z7536,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z270,Z4419,Z270,Z270⟩,⟨(R u7 Z1149 7),(R (R Z5654 u102 102) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2073 120),(R Z6887 u10 10),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3030 57),Z7808,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4628,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1475,Z5823,Z1475,Z1475⟩,⟨Z2332,(R (R Z7051 u10 10) u116 116),Z2332,Z2332⟩,Z3433⟩,⟨⟨(R u7 Z720 7),(R Z5023 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R Z6410 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2491,(R Z7167 u10 10),Z2491,Z2491⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4079 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5551 u107 107),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1897 u53 53),Z6806,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7588 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4463,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,Z5686,Z1222,Z1222⟩,⟨(R (R u42 (R Z2161 u10 10) 42) u58 58),Z6914,(R (R u42 (R Z2161 u10 10) 42) u58 58),(R (R u42 (R Z2161 u10 10) 42) u58 58)⟩,(R Z3120 u128 128)⟩,⟨⟨Z605,Z4670,Z605,Z605⟩,⟨(R Z1547 u90 90),Z5923,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 Z2364 62),(R Z7077 u10 10),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3505⟩,⟨⟨(R u12 Z770 12),Z5056,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1735,Z6603,Z1735,Z1735⟩,⟨(R u121 Z2547 121),(R Z7285 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4211 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z5586,Z1082,Z1082⟩,⟨Z1948,Z6835,Z1948,Z1948⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7627,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4510,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R Z5725 u102 102),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨Z2248,Z6970,Z2248,Z2248⟩,(R Z3232 u64 64)⟩,⟨⟨Z649,(R Z4926 u102 102),Z649,Z649⟩,⟨(R u91 Z1590 91),Z6087,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2423,(R (R Z7097 u10 10) u28 28),Z2423,Z2423⟩,Z3569⟩,⟨⟨(R Z807 u76 76),Z5251,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1797,(R Z6732 u10 10),Z1797,Z1797⟩,⟨(R (R Z2608 u116 116) u118 118),Z7410,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3778⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4375,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1114,(R Z5624 u107 107),Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z6865,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),(R Z7716 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z387,(R Z4592 u107 107),Z387,Z387⟩,⟨(R u91 Z1386 91),(R Z5791 u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z7017,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3337⟩,⟨⟨Z689,Z4989,Z689,Z689⟩,⟨Z1637,Z6238,Z1637,Z1637⟩,⟨Z2454,(R Z7140 u10 10),Z2454,Z2454⟩,Z3617⟩,⟨⟨(R u65 Z853 65),Z5285,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1828,Z6751,Z1828,Z1828⟩,⟨(R Z2661 u116 116),Z7490,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z961 91),(R Z5523 u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1859,Z6789,Z1859,Z1859⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7547,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z294,(R Z4426 u102 102),Z294,Z294⟩,⟨(R u71 Z1165 71),(R Z5658 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u102 102),(R (R Z6891 u10 10) u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7815 u116 116),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4645,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1487,Z5831,Z1487,Z1487⟩,⟨(R Z2342 u125 125),(R (R Z7058 u10 10) u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3446⟩,⟨⟨(R u71 Z733 71),Z5030,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),(R Z6494 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2501 u128 128),(R Z7192 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4088 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,(R Z5557 u107 107),Z1051,Z1051⟩,⟨(R Z1919 u102 102),Z6810,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2856 120),(R Z7592 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4472 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),Z5692,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2198,Z6923,Z2198,Z2198⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z623,Z4687,Z623,Z623⟩,⟨(R Z1574 u27 27),(R Z5990 u28 28),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 Z2377 126),(R Z7082 u10 10),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3519⟩,⟨⟨(R u12 Z776 12),Z5229,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6619,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2560,Z7314,Z2560,Z2560⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4229,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1095,Z5593,Z1095,Z1095⟩,⟨(R u7 Z1981 7),(R Z6844 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),(R Z7646 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4520 u102 102) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1370 91),(R Z5732 u102 102),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u42 Z2253 42),Z6976,(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3255⟩,⟨⟨Z667,Z4967,Z667,Z667⟩,⟨Z1595,(R Z6115 u10 10),Z1595,Z1595⟩,⟨Z2430,(R (R Z7108 u10 10) u28 28),Z2430,Z2430⟩,Z3593⟩,⟨⟨(R u1 Z814 1),Z5257,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1816 u107 107),(R Z6736 u10 10),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2619,(R Z7421 u116 116),Z2619,Z2619⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4387 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u118 118),Z5630,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2019 71),Z6869,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4599 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1391 91),(R Z5797 u107 107),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z7025 u116 116),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3375⟩,⟨⟨Z700,Z4995,Z700,Z700⟩,⟨Z1644,Z6294,Z1644,Z1644⟩,⟨Z2463,(R Z7147 u10 10),Z2463,Z2463⟩,Z3633⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z5292,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1832,Z6760,Z1832,Z1832⟩,⟨Z2665,(R Z7499 u116 116),Z2665,Z2665⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4055,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z974 20),Z5527,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1867 u116 116),Z6795,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u62 Z2790 62),(R Z7559 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z298 u102 102),Z4439,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1172 71),(R Z5673 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z6895 u10 10),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z3071,(R Z7828 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z553 12),Z4650,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1498 u125 125),Z5842,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2347 u125 125),(R Z7063 u10 10),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3452⟩,⟨⟨(R u71 Z742 71),Z5037,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z6538 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2506 u128 128),(R Z7217 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4099,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1058 117),Z5564,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1930,Z6814,Z1930,Z1930⟩,⟨(R u120 Z2860 120),(R Z7596 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4486,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1254 57),Z5700,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2212,Z6946,Z2212,Z2212⟩,(R u62 Z3191 62)⟩,⟨⟨Z631,Z4703,Z631,Z631⟩,⟨Z1581,(R Z6022 u116 116),Z1581,Z1581⟩,⟨Z2401,(R Z7086 u10 10),Z2401,Z2401⟩,Z3530⟩,⟨⟨Z788,(R Z5236 u102 102),Z788,Z788⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z6682 u116 116),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2576,Z7337,Z2576,Z2576⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4235,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5601 u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1990 7),Z6856,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),(R Z7693 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4527 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1375 91),(R Z5738 u102 102),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u42 (R u12 Z2257 12) 42),(R Z6997 u28 28),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R Z677 u10 10) u30 30),Z4972,(R (R Z677 u10 10) u30 30),(R (R Z677 u10 10) u30 30)⟩,⟨Z1606,(R Z6151 u10 10),Z1606,Z1606⟩,⟨Z2441,(R Z7123 u10 10),Z2441,Z2441⟩,Z3608⟩,⟨⟨(R u1 Z827 1),(R Z5262 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1820,(R Z6740 u10 10),Z1820,Z1820⟩,⟨Z2634,Z7461,Z2634,Z2634⟩,Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4396,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),Z5636,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R Z6876 u116 116),Z2030,Z2030⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7765 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4614 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5805 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2318,(R Z7038 u10 10),Z2318,Z2318⟩,Z3385⟩,⟨⟨Z704,Z5001,Z704,Z704⟩,⟨(R Z1655 u128 128),Z6354,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2478 u64 64),(R Z7154 u10 10),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3649⟩,⟨⟨(R u26 Z882 26),Z5302,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1836,Z6766,Z1836,Z1836⟩,⟨Z2674,(R Z7512 u28 28),Z2674,Z2674⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u84 84),(R Z5512 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1846,(R Z6777 u116 116),Z1846,Z1846⟩,⟨(R u20 Z2686 20),(R Z7520 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z267,Z4414,Z267,Z267⟩,⟨(R u7 Z1145 7),Z5645,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2061,(R Z6884 u10 10),Z2061,Z2061⟩,⟨(R u57 Z3020 57),(R Z7801 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4623,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1470 u30 30),Z5817,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2325,(R Z7048 u10 10),Z2325,Z2325⟩,Z3427⟩,⟨⟨(R u7 Z714 7),(R Z5010 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z6390,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,(R Z7163 u10 10),Z2485,Z2485⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4074,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z983 20),(R Z5536 u102 102),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1893,Z6801,Z1893,Z1893⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7578 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4451,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,Z5681,Z1210,Z1210⟩,⟨(R (R u42 Z2157 42) u58 58),(R Z6900 u10 10),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨Z3107,(R Z7846 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u28 28),Z4666,(R (R u12 (R Z572 u10 10) 12) u28 28),(R (R u12 (R Z572 u10 10) 12) u28 28)⟩,⟨(R u126 Z1541 126),Z5856,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2358 62),(R (R Z7072 u10 10) u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3500⟩,⟨⟨(R u71 Z751 71),Z5046,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u42 Z1726 42),Z6570,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u121 Z2541 121),(R Z7270 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4199,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z5575,Z1077,Z1077⟩,⟨Z1943,(R Z6829 u28 28),Z1943,Z1943⟩,⟨(R u120 Z2914 120),Z7615,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4507,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),(R (R Z5720 u102 102) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2245 42),Z6964,(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨Z644,Z4731,Z644,Z644⟩,⟨(R u91 Z1586 91),Z6054,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2408,(R Z7092 u10 10),Z2408,Z2408⟩,Z3564⟩,⟨⟨Z804,(R Z5247 u102 102),Z804,Z804⟩,⟨Z1790,Z6724,Z1790,Z1790⟩,⟨(R Z2585 u58 58),(R Z7390 u116 116),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4370,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1107,(R Z5619 u107 107),Z1107,Z1107⟩,⟨(R u7 Z1997 7),(R Z6861 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7710 u116 116),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4547 u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1381 91),(R Z5752 u102 102),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u12 Z2262 12),Z7011,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3326⟩,⟨⟨Z685,Z4983,Z685,Z685⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6194 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2451,(R (R Z7132 u10 10) u28 28),Z2451,Z2451⟩,Z3614⟩,⟨⟨(R u65 Z847 65),(R Z5279 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,(R Z6745 u10 10),Z1825,Z1825⟩,⟨Z2657,Z7483,Z2657,Z2657⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z921 20),Z5519,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1853,(R Z6783 u28 28),Z1853,Z1853⟩,⟨(R u117 Z2761 117),Z7539,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z285,Z4420,Z285,Z285⟩,⟨(R u71 Z1158 71),(R Z5655 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,(R Z6888 u10 10),Z2074,Z2074⟩,⟨(R u57 Z3032 57),Z7809,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4631,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1476,Z5826,Z1476,Z1476⟩,⟨Z2334,(R Z7054 u10 10),Z2334,Z2334⟩,Z3434⟩,⟨⟨(R u7 Z722 7),(R Z5024 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z6419,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2493,(R (R Z7168 u10 10) u116 116),Z2493,Z2493⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4080 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z5552 u107 107),Z1023,Z1023⟩,⟨(R u117 Z1909 117),Z6807,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7589 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4466,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1223 120),Z5687,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R u42 (R Z2162 u10 10) 42) u58 58),Z6916,(R (R u42 (R Z2162 u10 10) 42) u58 58),(R (R u42 (R Z2162 u10 10) 42) u58 58)⟩,(R Z3121 u116 116)⟩,⟨⟨Z609,Z4671,Z609,Z609⟩,⟨Z1553,(R Z5958 u10 10),Z1553,Z1553⟩,⟨(R u62 (R u42 Z2365 42) 62),(R Z7078 u10 10),(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,Z3508⟩,⟨⟨(R u12 Z771 12),Z5223,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1741,Z6607,Z1741,Z1741⟩,⟨(R u121 Z2548 121),Z7287,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4218 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R Z5587 u102 102),Z1088,Z1088⟩,⟨Z1949,(R Z6837 u116 116),Z1949,Z1949⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7630 u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4511,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R Z5726 u102 102),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2249 12),(R Z6972 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R Z3233 u64 64)⟩,⟨⟨Z651,Z4929,Z651,Z651⟩,⟨(R u91 Z1591 91),(R Z6102 u10 10),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2425,(R Z7102 u10 10),Z2425,Z2425⟩,Z3570⟩,⟨⟨Z808,Z5252,Z808,Z808⟩,⟨(R Z1813 u107 107),(R Z6733 u10 10),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2611 u118 118),Z7412,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3780⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4376,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1119,Z5625,Z1119,Z1119⟩,⟨(R u71 Z2013 71),Z6866,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),(R Z7725 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4594 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1388 91),(R Z5794 u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z7019,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3341⟩,⟨⟨Z690,Z4990,Z690,Z690⟩,⟨Z1638,Z6246,Z1638,Z1638⟩,⟨Z2458,(R (R Z7143 u10 10) u116 116),Z2458,Z2458⟩,Z3618⟩,⟨⟨(R u65 Z854 65),Z5286,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1829,(R Z6754 u28 28),Z1829,Z1829⟩,⟨(R Z2662 u116 116),(R Z7491 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z5524,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1862,(R Z6791 u116 116),Z1862,Z1862⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7548,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4427 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1167 71),(R Z5661 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z6892 u10 10),Z2083,Z2083⟩,⟨(R u121 Z3055 121),Z7823,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4646,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1495 u125 125),Z5837,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2344 u125 125),(R Z7060 u10 10),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3447⟩,⟨⟨(R u71 Z736 71),Z5031,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z6502,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2503 u128 128),(R Z7200 u116 116),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4091,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1053 117),Z5559,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1925,Z6811,Z1925,Z1925⟩,⟨(R u120 Z2857 120),(R Z7593 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4478 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,Z5693,Z1235,Z1235⟩,⟨Z2204,Z6926,Z2204,Z2204⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z625,Z4688,Z625,Z625⟩,⟨(R Z1578 u27 27),Z5998,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u126 Z2384 126),(R Z7083 u10 10),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3524⟩,⟨⟨(R u12 Z777 12),Z5230,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1761 u102 102),(R Z6622 u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2566,Z7320,Z2566,Z2566⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4230,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1097 u30 30),Z5596,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1984 7),(R Z6845 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R Z7647 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4523 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1372 91),(R Z5733 u102 102),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u42 Z2254 42),Z6979,(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3256⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R Z4968 u102 102),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨(R u91 Z1597 91),(R Z6122 u10 10),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2431,(R Z7114 u10 10),Z2431,Z2431⟩,Z3594⟩,⟨⟨(R u1 Z817 1),(R (R Z5259 u102 102) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u107 107),(R Z6737 u10 10),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2620,(R Z7424 u28 28),Z2620,Z2620⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4391,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u118 118),Z5631,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2021 71),(R Z6872 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),(R Z7759 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4602 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1392 91),(R Z5800 u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2295,Z7026,Z2295,Z2295⟩,Z3380⟩,⟨⟨Z701,Z4996,Z701,Z701⟩,⟨Z1646,Z6306,Z1646,Z1646⟩,⟨Z2472,(R Z7148 u10 10),Z2472,Z2472⟩,Z3644⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5296,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1833,Z6761,Z1833,Z1833⟩,⟨Z2668,Z7500,Z2668,Z2668⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4067,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z976 20),Z5530,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1868 u116 116),(R Z6796 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u62 Z2792 62),Z7560,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4443,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5674 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),(R Z6896 u10 10),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7830 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z555 12),Z4651,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1499 u125 125),Z5845,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2348,(R Z7064 u10 10),Z2348,Z2348⟩,Z3454⟩,⟨⟨(R u71 Z745 71),Z5040,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R Z6542 u28 28),Z1712,Z1712⟩,⟨Z2507,Z7220,Z2507,Z2507⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4100,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1064 117),Z5565,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,Z6815,Z1931,Z1931⟩,⟨(R u117 Z2862 117),Z7598,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4490,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5701,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2213,Z6948,Z2213,Z2213⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z632,Z4704,Z632,Z632⟩,⟨Z1582,(R Z6023 u116 116),Z1582,Z1582⟩,⟨Z2402,(R Z7087 u10 10),Z2402,Z2402⟩,Z3531⟩,⟨⟨Z794,(R Z5238 u107 107),Z794,Z794⟩,⟨Z1765,(R Z6694 u116 116),Z1765,Z1765⟩,⟨Z2579,Z7342,Z2579,Z2579⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4236,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5602 u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1992 7),Z6857,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),(R (R Z7695 u28 28) u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4528 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1376 91),(R Z5741 u102 102),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u42 (R u12 Z2258 12) 42),(R (R Z6999 u28 28) u116 116),(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z4973,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,⟨Z1614,(R Z6154 u10 10),Z1614,Z1614⟩,⟨Z2443,(R Z7124 u10 10),Z2443,Z2443⟩,Z3610⟩,⟨⟨(R u1 Z828 1),(R Z5263 u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1821,(R Z6741 u10 10),Z1821,Z1821⟩,⟨Z2635,(R Z7466 u116 116),Z2635,Z2635⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4399,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),Z5637,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,Z6878,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7766 u28 28) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4615 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R Z5806 u107 107),Z1447,Z1447⟩,⟨Z2319,(R Z7039 u10 10),Z2319,Z2319⟩,Z3386⟩,⟨⟨Z705,(R Z5004 u102 102),Z705,Z705⟩,⟨(R Z1656 u128 128),Z6358,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2480 u64 64),(R Z7155 u10 10),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3651⟩,⟨⟨Z897,Z5305,Z897,Z897⟩,⟨Z1837,Z6771,Z1837,Z1837⟩,⟨(R u20 Z2675 20),Z7513,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3876,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5513,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1848,Z6779,Z1848,Z1848⟩,⟨(R Z2687 u56 56),(R (R Z7529 u28 28) u116 116),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨Z268,Z4415,Z268,Z268⟩,⟨(R u7 Z1146 7),Z5646,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2062 120),(R Z6885 u10 10),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3021 57),Z7803,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4624,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1471 u30 30),Z5821,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2326,(R Z7049 u10 10),Z2326,Z2326⟩,Z3428⟩,⟨⟨(R u7 Z716 7),(R Z5011 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z6394 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2487,(R Z7164 u10 10),Z2487,Z2487⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4075,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z986 20),(R Z5540 u102 102),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1894 u53 53),(R Z6804 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2850 u56 56),Z7583,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4452,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1212 120),Z5682,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R u42 (R Z2159 u10 10) 42) u58 58),Z6905,(R (R u42 (R Z2159 u10 10) 42) u58 58),(R (R u42 (R Z2159 u10 10) 42) u58 58)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7852 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z599,Z4667,Z599,Z599⟩,⟨(R u126 Z1542 126),Z5862,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u42 Z2360 42) 62),(R Z7074 u10 10),(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,Z3501⟩,⟨⟨Z754,Z5049,Z754,Z754⟩,⟨(R u42 Z1729 42),(R Z6594 u116 116),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 Z2542 121),Z7273,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z5576,Z1079,Z1079⟩,⟨Z1945,Z6830,Z1945,Z1945⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z7616 u116 116),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4508,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5723 u102 102) u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z6965,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,Z3211⟩,⟨⟨Z646,Z4732,Z646,Z646⟩,⟨Z1588,(R Z6062 u28 28),Z1588,Z1588⟩,⟨Z2409,(R Z7094 u10 10),Z2409,Z2409⟩,Z3566⟩,⟨⟨(R Z805 u76 76),(R Z5249 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1791,(R Z6729 u116 116),Z1791,Z1791⟩,⟨(R Z2586 u58 58),Z7402,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3764⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4371,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1108,(R Z5620 u107 107),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z6863,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),Z7713,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4590 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1384 91),(R Z5789 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2285,(R Z7014 u116 116),Z2285,Z2285⟩,Z3328⟩,⟨⟨Z686,Z4985,Z686,Z686⟩,⟨Z1633,Z6203,Z1633,Z1633⟩,⟨(R Z2452 u107 107),(R (R Z7133 u10 10) u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3615⟩,⟨⟨(R u65 Z849 65),(R Z5280 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1826,(R (R Z6746 u10 10) u116 116),Z1826,Z1826⟩,⟨Z2658,(R Z7484 u116 116),Z2658,Z2658⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z943 u27 27),Z5520,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1855,Z6786,Z1855,Z1855⟩,⟨(R u117 Z2764 117),Z7541,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z287,Z4422,Z287,Z287⟩,⟨(R u71 Z1161 71),(R Z5656 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2075 120),(R Z6889 u10 10),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3045 121),(R Z7810 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z493,Z4643,Z493,Z493⟩,⟨Z1481,Z5827,Z1481,Z1481⟩,⟨Z2336,(R Z7055 u10 10),Z2336,Z2336⟩,Z3437⟩,⟨⟨(R u7 Z723 7),(R Z5027 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R Z6442 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2495,(R (R Z7170 u10 10) u116 116),Z2495,Z2495⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4086 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,(R Z5553 u107 107),Z1044,Z1044⟩,⟨(R u117 Z1911 117),(R Z6808 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7590 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4467,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1224 120),Z5688,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2194,Z6920,Z2194,Z2194⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨Z620,Z4675,Z620,Z620⟩,⟨Z1557,Z5974,Z1557,Z1557⟩,⟨(R u62 (R u42 Z2367 42) 62),(R Z7079 u10 10),(R u62 (R u42 Z2367 42) 62),(R u62 (R u42 Z2367 42) 62)⟩,Z3509⟩,⟨⟨Z773,(R Z5224 u102 102),Z773,Z773⟩,⟨Z1754,Z6614,Z1754,Z1754⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7288 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4221,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1089,(R Z5589 u107 107),Z1089,Z1089⟩,⟨Z1950,(R Z6841 u28 28),Z1950,Z1950⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z7631,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4512,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1368 91),(R Z5730 u102 102),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u12 Z2251 12),Z6973,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R Z3234 u64 64)⟩,⟨⟨Z652,Z4931,Z652,Z652⟩,⟨(R u91 Z1592 91),(R Z6110 u10 10),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2427,(R Z7104 u10 10),Z2427,Z2427⟩,Z3589⟩,⟨⟨(R Z809 u76 76),Z5253,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1814,(R Z6734 u10 10),Z1814,Z1814⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7413 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3782⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4379 u102 102),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1124 u118 118),Z5626,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2016 71),(R Z6867 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R Z7737 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4595 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1389 91),(R Z5795 u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z7020 u116 116),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3372⟩,⟨⟨Z691,(R Z4991 u102 102),Z691,Z691⟩,⟨Z1640,Z6270,Z1640,Z1640⟩,⟨Z2459,(R Z7145 u10 10),Z2459,Z2459⟩,Z3619⟩,⟨⟨(R u65 Z856 65),Z5290,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,Z6757,Z1830,Z1830⟩,⟨(R Z2663 u116 116),Z7496,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z971 20),Z5525,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1865 u116 116),Z6793,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7549,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4434 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1169 71),(R Z5662 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6893 u10 10),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7825 u116 116),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4647,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1496 u125 125),Z5838,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2345 u125 125),(R Z7061 u10 10),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3449⟩,⟨⟨(R u71 Z739 71),Z5034,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z6518,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2504 u128 128),Z7204,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4095,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,Z5560,Z1054,Z1054⟩,⟨Z1927,Z6812,Z1927,Z1927⟩,⟨(R u120 Z2858 120),(R Z7594 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4480 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5696,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2207,Z6929,Z2207,Z2207⟩,(R u62 Z3181 62)⟩,⟨⟨Z628,Z4692,Z628,Z628⟩,⟨(R Z1579 u27 27),Z6002,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u126 Z2390 126),(R Z7084 u10 10),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3527⟩,⟨⟨Z778,Z5233,Z778,Z778⟩,⟨(R Z1762 u106 106),Z6638,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2572,(R Z7322 u28 28),Z2572,Z2572⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4231,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5599 u102 102) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1986 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),(R Z7649 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4524 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1373 91),(R Z5736 u102 102),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u42 (R u12 Z2255 12) 42),(R Z6980 u116 116),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,Z3257⟩,⟨⟨(R (R Z675 u10 10) u30 30),(R Z4970 u107 107),(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,⟨(R u91 Z1598 91),(R (R Z6130 u10 10) u28 28),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2435,(R (R Z7118 u10 10) u28 28),Z2435,Z2435⟩,Z3595⟩,⟨⟨(R u1 Z823 1),(R Z5260 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R (R Z6738 u10 10) u28 28),Z1818,Z1818⟩,⟨Z2623,(R Z7442 u116 116),Z2623,Z2623⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4392,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,Z5632,Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z6874,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),(R Z7763 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4603 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1393 91),(R Z5801 u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2310,(R Z7029 u116 116),Z2310,Z2310⟩,Z3382⟩,⟨⟨Z702,Z4997,Z702,Z702⟩,⟨Z1649,(R Z6310 u28 28),Z1649,Z1649⟩,⟨(R Z2475 u64 64),(R (R Z7150 u10 10) u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3645⟩,⟨⟨(R u20 Z877 20),Z5298,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1834,(R Z6762 u116 116),Z1834,Z1834⟩,⟨Z2669,Z7501,Z2669,Z2669⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4068,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z977 20),Z5531,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1869 u116 116),Z6797,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2825,Z7565,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),Z4447,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R Z5675 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R Z6897 u10 10),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7831,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z564 12),Z4654,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u126 Z1530 126),Z5846,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2351 62),(R Z7068 u10 10),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3455⟩,⟨⟨(R u71 Z746 71),Z5041,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u42 Z1720 42),(R Z6550 u28 28),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u57 Z2509 57),(R Z7253 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4103,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1067 117),Z5566,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1936,(R Z6816 u116 116),Z1936,Z1936⟩,⟨(R u117 Z2863 117),(R Z7603 u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4492,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5707,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2242,(R Z6957 u116 116),Z2242,Z2242⟩,(R u126 Z3205 126)⟩,⟨⟨Z635,Z4707,Z635,Z635⟩,⟨Z1583,(R Z6030 u10 10),Z1583,Z1583⟩,⟨Z2403,(R Z7088 u10 10),Z2403,Z2403⟩,Z3533⟩,⟨⟨Z798,Z5239,Z798,Z798⟩,⟨Z1773,(R Z6713 u10 10),Z1773,Z1773⟩,⟨(R Z2581 u58 58),Z7347,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3759⟩⟩,⟨⟨⟨Z141,Z4247,Z141,Z141⟩,⟨Z1103,(R Z5603 u102 102),Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6858,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z7705,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4531 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1377 91),(R Z5742 u102 102),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2259,Z7002,Z2259,Z2259⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z680,Z4977,Z680,Z680⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6155 u10 10),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2448 u107 107),(R (R Z7126 u10 10) u116 116),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3611⟩,⟨⟨(R u65 Z840 65),(R Z5266 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z6742 u10 10),Z1822,Z1822⟩,⟨Z2637,Z7469,Z2637,Z2637⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4400,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),Z5638,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,(R Z6879 u116 116),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7768 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4616 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1459,(R Z5809 u107 107),Z1459,Z1459⟩,⟨Z2320,(R Z7040 u10 10),Z2320,Z2320⟩,Z3388⟩,⟨⟨(R u7 Z707 7),(R Z5005 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1657 u128 128),(R Z6362 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2481,(R (R Z7156 u10 10) u116 116),Z2481,Z2481⟩,Z3658⟩,⟨⟨Z909,Z5306,Z909,Z909⟩,⟨Z1838,Z6772,Z1838,Z1838⟩,⟨(R u20 Z2676 20),Z7515,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z915 u90 90),Z5515,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1849,Z6780,Z1849,Z1849⟩,⟨(R u117 Z2757 117),Z7534,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z269,Z4416,Z269,Z269⟩,⟨(R u7 Z1148 7),Z5652,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2064 120),(R Z6886 u10 10),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3029 57),(R Z7806 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4627,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1472 u30 30),Z5822,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2330,(R Z7050 u10 10),Z2330,Z2330⟩,Z3430⟩,⟨⟨(R u7 Z719 7),(R Z5021 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z6406,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,(R (R Z7165 u10 10) u116 116),Z2489,Z2489⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4076,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z989 20),(R Z5541 u102 102),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1895 u53 53),Z6805,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2851 u53 53),(R Z7586 u116 116),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z320 71),Z4462,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1217 120),Z5685,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R u42 (R Z2160 u10 10) 42) u58 58),Z6908,(R (R u42 (R Z2160 u10 10) 42) u58 58),(R (R u42 (R Z2160 u10 10) 42) u58 58)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z602,Z4668,Z602,Z602⟩,⟨(R u126 Z1546 126),Z5868,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2362 62),(R Z7075 u10 10),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3503⟩,⟨⟨Z758,Z5050,Z758,Z758⟩,⟨(R u42 Z1732 42),Z6602,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7276 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4208,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1080,Z5579,Z1080,Z1080⟩,⟨Z1946,Z6834,Z1946,Z1946⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z7625 u116 116),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4509,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R Z5724 u102 102) u107 107),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2247,(R Z6969 u116 116),Z2247,Z2247⟩,Z3231⟩,⟨⟨Z647,Z4925,Z647,Z647⟩,⟨Z1589,Z6071,Z1589,Z1589⟩,⟨Z2413,(R Z7096 u10 10),Z2413,Z2413⟩,Z3568⟩,⟨⟨(R Z806 u76 76),Z5250,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1794,(R Z6731 u10 10),Z1794,Z1794⟩,⟨(R (R Z2607 u116 116) u118 118),Z7408,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3776⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4372,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1113,(R Z5623 u107 107),Z1113,Z1113⟩,⟨(R u71 Z2010 71),Z6864,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),Z7714,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z386,(R Z4591 u107 107),Z386,Z386⟩,⟨(R u91 Z1385 91),(R Z5790 u107 107),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2289 u106 106) u107 107),Z7016,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3333⟩,⟨⟨Z687,Z4986,Z687,Z687⟩,⟨Z1635,(R Z6226 u116 116),Z1635,Z1635⟩,⟨(R Z2453 u107 107),(R (R (R Z7135 u10 10) u28 28) u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3616⟩,⟨⟨(R u65 Z851 65),(R Z5283 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,Z6749,Z1827,Z1827⟩,⟨(R Z2660 u116 116),(R Z7488 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z958 91),(R Z5521 u102 102),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1857,Z6788,Z1857,Z1857⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7544 u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z290,Z4424,Z290,Z290⟩,⟨(R u71 Z1163 71),(R Z5657 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2076 120),(R Z6890 u10 10),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3046 121),(R Z7813 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z500 12),Z4644,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1485,Z5830,Z1485,Z1485⟩,⟨Z2339,(R Z7057 u10 10),Z2339,Z2339⟩,Z3443⟩,⟨⟨(R u7 Z725 7),Z5029,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z6463,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2498,Z7189,Z2498,Z2498⟩,Z3677⟩⟩,⟨⟨⟨Z35,(R Z4087 u107 107),Z35,Z35⟩,⟨(R Z1046 u53 53),(R Z5554 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1914 117),Z6809,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7591 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4470 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1228 120),Z5691,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2196,(R Z6922 u28 28),Z2196,Z2196⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z621,Z4676,Z621,Z621⟩,⟨Z1568,Z5986,Z1568,Z1568⟩,⟨(R u62 Z2368 62),(R (R Z7080 u10 10) u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3512⟩,⟨⟨Z774,Z5227,Z774,Z774⟩,⟨(R (R Z1759 u102 102) u106 106),Z6615,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7309,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4227,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1092,Z5592,Z1092,Z1092⟩,⟨Z1977,(R Z6843 u28 28),Z1977,Z1977⟩,⟨(R u57 Z2938 57),(R Z7632 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4519 u102 102) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1369 91),(R Z5731 u102 102),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u12 Z2252 12),Z6975,(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R Z3235 u64 64)⟩,⟨⟨Z654,Z4935,Z654,Z654⟩,⟨Z1594,(R Z6114 u10 10),Z1594,Z1594⟩,⟨Z2429,(R (R Z7105 u10 10) u116 116),Z2429,Z2429⟩,Z3591⟩,⟨⟨(R Z810 u76 76),Z5256,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1815 u107 107),(R Z6735 u10 10),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2613,Z7416,Z2613,Z2613⟩,Z3783⟩⟩,⟨⟨⟨Z194,(R Z4386 u107 107),Z194,Z194⟩,⟨(R Z1126 u118 118),Z5627,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2018 71),Z6868,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z7751 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4598 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1390 91),(R Z5796 u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7021,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3373⟩,⟨⟨Z699,(R Z4993 u107 107),Z699,Z699⟩,⟨Z1643,Z6278,Z1643,Z1643⟩,⟨Z2461,(R Z7146 u10 10),Z2461,Z2461⟩,Z3620⟩,⟨⟨Z864,Z5291,Z864,Z864⟩,⟨Z1831,Z6759,Z1831,Z1831⟩,⟨(R Z2664 u116 116),Z7498,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3955,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z973 20),Z5526,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1866,Z6794,Z1866,Z1866⟩,⟨(R u62 Z2789 62),(R Z7550 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4435 u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1171 71),(R Z5672 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6894 u10 10),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7827,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4649,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1497 u125 125),Z5841,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2346 u125 125),(R Z7062 u10 10),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3451⟩,⟨⟨(R u71 Z740 71),Z5036,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),(R Z6526 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2505 u128 128),Z7212,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4096,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1056 117),Z5561,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,Z6813,Z1928,Z1928⟩,⟨(R u120 Z2859 120),(R (R Z7595 u28 28) u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4484,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1253 57),Z5697,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2209,Z6931,Z2209,Z2209⟩,(R u62 Z3182 62)⟩,⟨⟨Z629,Z4702,Z629,Z629⟩,⟨(R u91 Z1580 91),Z6014,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z7085 u10 10) u28 28),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3528⟩,⟨⟨Z787,Z5235,Z787,Z787⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6646 u116 116),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2573,Z7336,Z2573,Z2573⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4232,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1100 u30 30),(R Z5600 u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1987 7),(R Z6854 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),(R (R Z7650 u28 28) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4526 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1374 91),(R Z5737 u102 102),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u42 Z2256 42),Z6981,(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z676 u30 30),Z4971,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1603,(R Z6139 u10 10),Z1603,Z1603⟩,⟨Z2437,(R Z7121 u10 10),Z2437,Z2437⟩,Z3596⟩,⟨⟨(R u1 Z825 1),(R Z5261 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1819,(R Z6739 u10 10),Z1819,Z1819⟩,⟨Z2632,(R Z7449 u28 28),Z2632,Z2632⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4394,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),Z5633,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z6875,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4604 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1427 91),(R Z5802 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2316,(R Z7036 u116 116),Z2316,Z2316⟩,Z3384⟩,⟨⟨Z703,Z5000,Z703,Z703⟩,⟨(R Z1654 u128 128),(R Z6342 u116 116),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2477 u64 64),(R Z7153 u10 10),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3647⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5301,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1835,Z6765,Z1835,Z1835⟩,⟨(R u20 Z2670 20),(R Z7502 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4071,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z980 20),(R Z5534 u102 102),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1870 u116 116),Z6798,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2842,(R Z7566 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z316 7),Z4448,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R Z5678 u107 107),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z6898 u10 10),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7835 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),Z4655,(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨(R u126 Z1535 126),Z5852,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u42 Z2354 42) 62),(R Z7069 u10 10),(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,Z3456⟩,⟨⟨(R u71 Z748 71),Z5042,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u42 Z1723 42),(R Z6554 u28 28),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u121 Z2535 121),(R Z7254 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4115,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,Z5570,Z1070,Z1070⟩,⟨Z1937,Z6817,Z1937,Z1937⟩,⟨(R u117 Z2865 117),Z7613,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z333 71),Z4495,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5717 u102 102) u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u42 Z2243 42),Z6959,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u126 Z3206 126)⟩,⟨⟨Z638,Z4708,Z638,Z638⟩,⟨(R u91 Z1584 91),(R Z6031 u10 10),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2404,(R Z7089 u10 10),Z2404,Z2404⟩,Z3534⟩,⟨⟨Z799,Z5241,Z799,Z799⟩,⟨Z1787,Z6717,Z1787,Z1787⟩,⟨(R Z2582 u58 58),Z7372,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3760⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4248,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1104,(R Z5606 u102 102),Z1104,Z1104⟩,⟨(R u7 Z1995 7),Z6859,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z7707,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4532 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1378 91),(R Z5745 u102 102),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u12 Z2260 12),Z7006,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z3263 u125 125)⟩,⟨⟨Z682,Z4979,Z682,Z682⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6162 u10 10) u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2449 u107 107),(R (R Z7129 u10 10) u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3612⟩,⟨⟨(R u65 Z843 65),(R Z5267 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,(R Z6743 u10 10),Z1823,Z1823⟩,⟨Z2652,(R Z7472 u116 116),Z2652,Z2652⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4403,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z5641,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2053 u56 56),(R Z6881 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3018,(R Z7780 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z436,(R Z4618 u107 107),Z436,Z436⟩,⟨Z1461,(R Z5810 u107 107),Z1461,Z1461⟩,⟨Z2321,(R Z7042 u10 10),Z2321,Z2321⟩,Z3390⟩,⟨⟨(R u7 Z710 7),(R Z5006 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u128 128),Z6366,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2482,(R Z7158 u10 10),Z2482,Z2482⟩,Z3661⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5312,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1842,Z6773,Z1842,Z1842⟩,⟨(R u20 Z2681 20),Z7516,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28829 ok28829)
