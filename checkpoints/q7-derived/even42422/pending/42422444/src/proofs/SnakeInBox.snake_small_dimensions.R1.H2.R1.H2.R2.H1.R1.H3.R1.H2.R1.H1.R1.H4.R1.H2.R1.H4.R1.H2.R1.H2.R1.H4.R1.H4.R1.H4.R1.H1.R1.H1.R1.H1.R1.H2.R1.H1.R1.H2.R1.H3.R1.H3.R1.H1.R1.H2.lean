import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s36760 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539327) (lf 90117) (lf 90117)) (node (lf 6912598055) (lf 105565599039546) (lf 6912598055) (lf 6912598055)) (node (lf 1062970472298815628) (lf 1130496975025029142) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 974899) (lf 101165002588180) (lf 974899) (lf 974899))) (node (node (lf 1400971) (lf 15301959780) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 954873079279550536) (lf 3154468903) (lf 3154468903)) (node (lf 134155184283858) (lf 138001058709546) (lf 134155184283858) (lf 134155184283858)) (node (lf 14093884496544902529086) (lf 104459510726688) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161240211) (lf 126454038577176) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 9150593983432754987092) (lf 1531963) (lf 1531963)) (node (lf 12913288357382577569822) (lf 666607513789169672) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211559) (lf 828759099868315690) (lf 3211559) (lf 3211559))) (node (node (lf 14832328853) (lf 9150620983040286703660) (lf 14832328853) (lf 14832328853)) (node (lf 1646787) (lf 138001460928574) (lf 1646787) (lf 1646787)) (node (lf 131407143526567) (lf 666609716570521612) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178841) (lf 1071967769371279434) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1204363) (lf 1116987274916986924) (lf 1204363) (lf 1204363)) (node (lf 1333122666856742920) (lf 954865384040333370) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1958095) (lf 1130507970409906202) (lf 1958095) (lf 1958095)) (node (lf 1859763) (lf 909809593067241494) (lf 1859763) (lf 1859763))) (node (node (lf 647185) (lf 8264916047727113371672) (lf 647185) (lf 647185)) (node (lf 8781505959783715651750) (lf 126457259802696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287234073) (lf 138000521166896) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 828759099465662500) (lf 3350935) (lf 3350935))) (node (node (lf 10256524826167014998022) (lf 94566456131628) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956091) (lf 8486511200076538052698) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944728738600452128) (lf 7674584199774221926408) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522861) (lf 1071957878195994672) (lf 3522861) (lf 3522861))) (node (node (lf 4228112407) (lf 981894675969933364) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852041) (lf 138001058430984) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835915977) (lf 7010528436916257636364) (lf 136904835915977) (lf 136904835915977)) (lf 3440993))) (node (node (node (lf 4630683653) (lf 1008916274136809479) (lf 4630683653) (lf 4630683653)) (node (lf 783720904639398026) (lf 8265060184905422045248) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085556881) (lf 138002265882656) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988264583256) (lf 855785094336987158) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695903) (lf 7527172385566955733016) (lf 1695903) (lf 1695903)) (node (lf 3557187603) (lf 119860458373196) (lf 3557187603) (lf 3557187603)) (node (lf 122610245001371) (lf 1130514569895690302) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 936838887815807012) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346057) (lf 900814491930394668) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581121) (lf 14630764634) (lf 1581121) (lf 1581121)) (node (lf 106993846205060452603936802) (lf 8781442887394336833544) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3350935) (lf 936853188446388286) (lf 3350935) (lf 3350935))) (node (node (lf 87046201075363972919787536) (lf 1026937269984591924) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99740291179273090748661770) (lf 1103472078054785036) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176132714901618730) (lf 8781559983183671934988) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3441003))) (node (node (node (lf 79791760533807327459983364) (lf 14227767303) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 12885770304) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 1103496268921569316) (lf 1728659) (lf 1728659)) (node (lf 1711434936395595868) (lf 792718202718519322) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14026940557) (lf 116558433779736) (lf 14026940557) (lf 14026940557)) (node (lf 12819308711) (lf 13691076684) (lf 12819308711) (lf 12819308711)) (node (lf 1810651) (lf 1130534361910591562) (lf 1810651) (lf 1810651)) (node (lf 3326231) (lf 909828290939273254) (lf 3326231) (lf 3326231))) (node (node (lf 101165338624136) (lf 8265123224305089069100) (lf 101165338624136) (lf 101165338624136)) (node (lf 6644392003) (lf 136354743648356) (lf 6644392003) (lf 6644392003)) (node (lf 130307766132901) (lf 999873890375893000) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244363) (lf 127555697705048) (lf 3244363) (lf 3244363))) (node (node (lf 15235113123) (lf 125351439925300) (lf 15235113123) (lf 15235113123)) (node (lf 51132458688581) (lf 1130493676355878932) (lf 51132458688581) (lf 51132458688581)) (node (lf 69826438291535) (lf 6493992585651732906004) (lf 69826438291535) (lf 69826438291535)) (lf 3506553)))) (node (node (node (node (lf 155655) (lf 981868287690473483) (lf 155655) (lf 155655)) (node (lf 126455515504802) (lf 8265042167208377647162) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449747535) (lf 1130514567211335702) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 8560145015501272629268) (lf 811091) (lf 811091))) (node (node (lf 9887797105876965343236) (lf 868359) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449468967) (lf 8265123239698251857992) (lf 7449468967) (lf 7449468967)) (node (lf 134155184283796) (lf 138000118513706) (lf 134155184283796) (lf 134155184283796)) (node (lf 17249018049) (lf 1071984262045827104) (lf 17249018049) (lf 17249018049))) (node (node (lf 46732801155093) (lf 83571340296216) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909034) (lf 9150611997831264501844) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101321423) (lf 7674512142180183867400) (lf 15101321423) (lf 15101321423)) (node (lf 3375401) (lf 8781442906086034505770) (lf 3375401) (lf 3375401))) (node (node (lf 14765211796) (lf 94566456573996) (lf 14765211796) (lf 14765211796)) (node (lf 1892553) (lf 1130480481410842632) (lf 1892553) (lf 1892553)) (node (lf 1908841) (lf 7453160222693544607756) (lf 1908841) (lf 1908841)) (node (lf 3391835) (lf 8781695128555888640080) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 8456142859) (lf 1597587) (lf 1597587)) (node (lf 58827026571307) (lf 981886981804605498) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388905489) (lf 137999044771866) (lf 44535388905489) (lf 44535388905489)) (node (lf 958565) (lf 7010501420816051503126) (lf 958565) (lf 958565))) (node (node (lf 385031) (lf 774702707247513624) (lf 385031) (lf 385031)) (node (lf 35737416605713) (lf 136352864600136) (lf 35737416605713) (lf 35737416605713)) (node (lf 12691900403601361141784) (lf 1130534360165761072) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3383707) (lf 792723700276658212) (lf 3383707) (lf 3383707))) (node (node (lf 1252017190627065862) (lf 102266124582956) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11732417495893935505438) (lf 1008926171754922074) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1153045214564942032) (lf 6494001586253917896712) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424565) (lf 8191210149419573297200) (lf 3424565) (lf 3424565))) (node (node (lf 12819095707) (lf 1117002666804314164) (lf 12819095707) (lf 12819095707)) (node (lf 12101532535098593320968) (lf 1103496267042521096) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 136355080093896) (lf 8560081960708442816524) (lf 136355080093896) (lf 136355080093896)) (lf 3228003))) (node (node (node (lf 11074084997) (lf 981896878281670732) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 8265123235300205346880) (lf 1417261) (lf 1417261)) (node (lf 941365585509941392) (lf 134705744511008) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153058410180968632) (lf 855766397136388118) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1140957193) (lf 109961363914776) (lf 1140957193) (lf 1140957193)) (node (lf 1466515) (lf 8486511192379956658252) (lf 1466515) (lf 1466515)) (node (lf 9224362949183415074970) (lf 1103509464806129726) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 8191291207615796346916) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233353) (lf 918828889097732140) (lf 48930482233353) (lf 48930482233353)) (node (lf 175926222913568) (lf 9150621011627589025888) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 1044936277747367944) (lf 15504007363) (lf 15504007363)) (node (lf 3473729) (lf 114361557975108) (lf 3473729) (lf 3473729))) (node (node (lf 3422855203) (lf 116556688949300) (lf 3422855203) (lf 3422855203)) (node (lf 120410416455883) (lf 1103478675124649996) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742765) (lf 6493929535256949604372) (lf 7315742765) (lf 7315742765)) (lf 3309935))) (node (node (node (lf 83572548509828) (lf 1008926172627337306) (lf 83572548509828) (lf 83572548509828)) (node (lf 130304007577741) (lf 12885934144) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972369429) (lf 1130534359360454692) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105589) (lf 7674755346455666966554) (lf 2105589) (lf 2105589))) (node (node (lf 936845489248239752) (lf 981868288764755992) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12013854871) (lf 13691240524) (lf 12013854871) (lf 12013854871)) (node (lf 14832804045) (lf 138003608223832) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 1044936279760633894) (lf 3522841) (lf 3522841))) (node (node (lf 10404224882845061103626) (lf 9150566939844758159404) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 14161633475) (lf 126452293779558) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260004) (lf 5534689831825006821388) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457357) (lf 1071984267011932264) (lf 3457357) (lf 3457357))) (node (node (lf 3557138469) (lf 15435874356) (lf 3557138469) (lf 3557138469)) (node (lf 100344827939109294114947084) (lf 138001058529300) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040902862) (lf 828753600833699860) (lf 16040902862) (lf 16040902862)) (lf 3375485)))) (node (node (node (node (lf 286739) (lf 83571339624459) (lf 286739) (lf 286739)) (node (lf 3288653833) (lf 8486421110491804434490) (lf 3288653833) (lf 3288653833)) (node (lf 14027448523) (lf 1103509462121775126) (lf 14027448523) (lf 14027448523)) (node (lf 2056437) (lf 8781559987581718446100) (lf 2056437) (lf 2056437))) (node (node (lf 112711552868493) (lf 8456585227) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 8412724213885960978504) (lf 12819243183) (lf 12819243183)) (node (lf 14899888278) (lf 1130534359763107882) (lf 14899888278) (lf 14899888278)) (node (lf 3195139) (lf 747687702660694052) (lf 3195139) (lf 3195139))) (node (node (lf 117108257235091) (lf 864785690750517292) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276699) (lf 1035944470984310868) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708908190) (lf 828744803935240200) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162411) (lf 1044928579018358826) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 102261695397940) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 134699301470216) (lf 1646665) (lf 1646665)) (node (lf 8121032807) (lf 8191048000041778364428) (lf 8121032807) (lf 8121032807)) (lf 3539291))) (node (node (node (lf 872488965) (lf 12482723851) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 125356808634426) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502292496) (lf 134701180551200) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007269) (lf 6494019608349008805910) (lf 2007269) (lf 2007269))) (node (node (lf 1187979) (lf 10200973336) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 8412670172889455689804) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909905995) (lf 134704134553680) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260681) (lf 936849888569327652) (lf 3260681) (lf 3260681))) (node (node (lf 1237139) (lf 105564659515436) (lf 1237139) (lf 1237139)) (node (lf 12953575611) (lf 1026940570264436826) (lf 12953575611) (lf 12953575611)) (node (lf 140752589668560) (lf 8560036922513145774088) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359035) (lf 96762929381424) (lf 3359035) (lf 3359035))) (node (node (lf 14966841503) (lf 1008918473160097844) (lf 14966841503) (lf 14966841503)) (node (lf 15638012041) (lf 1130525561388253192) (lf 15638012041) (lf 15638012041)) (node (lf 59930564976683) (lf 936849886958714892) (lf 59930564976683) (lf 59930564976683)) (lf 3457381))) (node (node (node (lf 738671712145571973) (lf 112157300195339) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 59926403964965) (lf 9150566950839874437184) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 1130496975964553252) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 1044917583901917206) (lf 1040507) (lf 1040507))) (node (node (lf 2214731785) (lf 8412634115505134338072) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461703204) (lf 1008918475173527628) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241869909) (lf 16442392644) (lf 6241869909) (lf 6241869909)) (node (lf 3227925) (lf 828755801064947750) (lf 3227925) (lf 3227925))) (node (node (lf 101715094462613) (lf 8043735273822407524396) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115624272048) (lf 123153758896224) (lf 106115624272048) (lf 106115624272048)) (node (lf 59930430971973) (lf 909801896486141960) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195205) (lf 936859785516154954) (lf 3195205) (lf 3195205))) (node (node (lf 11208532131) (lf 119853881704500) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 1130514566540247052) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 8559964871516177481748) (lf 15906676941) (lf 15906676941)) (lf 3424627))) (node (node (node (lf 109961364504713) (lf 14630871130) (lf 109961364504713) (lf 109961364504713)) (node (lf 1062946280693907596) (lf 8412634141893413404744) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51133264076821) (lf 138001058676774) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007261) (lf 936839987327189024) (lf 2007261) (lf 2007261))) (node (node (lf 1812127763) (lf 8412724187497681911832) (lf 1812127763) (lf 1812127763)) (node (lf 101167016493206) (lf 981901274113589332) (lf 101167016493206) (lf 101167016493206)) (node (lf 53332690034767) (lf 1103512766159634536) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 936839987327434790) (lf 3277083) (lf 3277083))) (node (node (lf 10671579283) (lf 123156845821996) (lf 10671579283) (lf 10671579283)) (node (lf 46734412161093) (lf 16643981418) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012188368994) (lf 6124985642184786214924) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3244369) (lf 8781695118660283990078) (lf 3244369) (lf 3244369))) (node (node (lf 55528894275589) (lf 136347495776308) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912724082829) (lf 1103509461987557396) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407076245678) (lf 828755799856988180) (lf 131407076245678) (lf 131407076245678)) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 954857684640038923) (lf 1138821) (lf 1138821)) (node (lf 7046832165) (lf 8265096210403906191418) (lf 7046832165) (lf 7046832165)) (node (lf 1695947) (lf 1130494776270176282) (lf 1695947) (lf 1695947)) (node (lf 2056419) (lf 1044916484390453268) (lf 2056419) (lf 2056419))) (node (node (lf 13758734477) (lf 1032203) (lf 13758734477) (lf 13758734477)) (node (lf 16040452267) (lf 9150593976835685220424) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865737) (lf 134701986119728) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260675) (lf 8781397866791225835556) (lf 3260675) (lf 3260675))) (node (node (lf 117108257235077) (lf 1008900880973856812) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004372998078618) (lf 136353669906516) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332689952801) (lf 74772696530952) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 936849889374634032) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 105560230330420) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745221) (lf 1130494775062216712) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258185) (lf 8560027917512914272268) (lf 7047258185) (lf 7047258185)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 12885426187) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 102263037968442) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085573325) (lf 138000520839200) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800679) (lf 7674638250666331865110) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302667) (lf 8043645190834743672856) (lf 1302667) (lf 1302667)) (node (lf 105564995960976) (lf 954875279644983372) (lf 105564995960976) (lf 105564995960976)) (node (lf 104576584825608357357961242) (lf 138003608961118) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244301) (lf 1071957877390688292) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 8265042159511796252716) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 14630600794) (lf 12953575583) (lf 12953575583)) (node (lf 7181475939) (lf 828759097586614280) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 8560226095687728234544) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293657) (lf 1117004865827602484) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829979623499) (lf 1103463281961631756) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609034) (lf 76971720081420) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3408231))) (node (node (node (lf 1122313) (lf 112158642372619) (lf 1122313) (lf 1122313)) (node (lf 11068532859376786243596) (lf 1026926275271098432) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916739) (lf 134702523777060) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 828753601236353050) (lf 2056411) (lf 2056411))) (node (node (lf 5436088337) (lf 8265096191712208519192) (lf 5436088337) (lf 5436088337)) (node (lf 1387172460461588500) (lf 1026932873683042380) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241820749) (lf 138002265997386) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 792724799788285990) (lf 3211543) (lf 3211543))) (node (node (lf 84122707067016) (lf 954857686116761644) (lf 84122707067016) (lf 84122707067016)) (node (lf 140750441873584) (lf 126459138850916) (lf 140750441873584) (lf 140750441873584)) (node (lf 107598678058756990325784612) (lf 7674755336560062316552) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3408201) (lf 114361558040656) (lf 3408201) (lf 3408201))) (node (node (lf 11476983971) (lf 1026943867054456884) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 1130534357749841932) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 936830091722489876) (lf 1957999) (lf 1957999)) (lf 3408249))) (node (node (node (lf 352267) (lf 15033171979) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 8043735289215570313288) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632852) (lf 1130525563401519142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975227967) (lf 114361557975072) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12013707411) (lf 9150593950447406153752) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 8412724220483030745172) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451407) (lf 7453115184498247565320) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244321) (lf 8560226090190170095654) (lf 3244321) (lf 3244321))) (node (node (lf 14698111123) (lf 125355869110316) (lf 14698111123) (lf 14698111123)) (node (lf 55531042021381) (lf 137997837049864) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608643239) (lf 7010429357724455305228) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424597) (lf 1071971067906097220) (lf 3424597) (lf 3424597))) (node (node (lf 125355869642914) (lf 136347898544180) (lf 125355869642914) (lf 125355869642914)) (node (lf 990906280989769868) (lf 137998775877654) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 958547) (lf 7674638249566820237332) (lf 958547) (lf 958547)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 774702701744422923) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 864793391492759610) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 1130500273559961622) (lf 1695823) (lf 1695823)) (node (lf 1007715) (lf 1044936278552674324) (lf 1007715) (lf 1007715))) (node (node (lf 1663115) (lf 126453166194790) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 116561655005256) (lf 4228243499) (lf 4228243499)) (node (lf 1098999269653364884) (lf 1130507971483648042) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14093884496544902398014) (lf 114354578554912) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7748434236364146507923) (lf 1035911485635477528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 1008922873220038740) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101321435) (lf 6051198663690790535176) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 7674638261661448142890) (lf 3227943) (lf 3227943))) (node (node (lf 14832328845) (lf 1035922480751755308) (lf 14832328845) (lf 14832328845)) (node (lf 15503794371) (lf 134705744666728) (lf 15503794371) (lf 15503794371)) (node (lf 15504007335) (lf 8191020978444014092300) (lf 15504007335) (lf 15504007335)) (node (lf 3277145) (lf 8781695125257353756746) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335435) (lf 94566456066059) (lf 1335435) (lf 1335435)) (node (lf 1333122667527847944) (lf 8265123232001670463546) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 16040845519) (lf 137999044608026) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 936831191234117654) (lf 1728691) (lf 1728691))) (node (node (lf 253963) (lf 8412490000317058220056) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 1035937873914544200) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 1130525564072607792) (lf 66526963769369) (lf 66526963769369)) (node (lf 3416479) (lf 7010555471708161441828) (lf 3416479) (lf 3416479))) (node (node (lf 10256524826167014998022) (lf 7084387488397454164012) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956079) (lf 1008926170412744794) (lf 69823350956079) (lf 69823350956079)) (node (lf 12986944727638820388896) (lf 738665111585325064) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309873) (lf 7453340386469849055280) (lf 3309873) (lf 3309873))) (node (node (lf 6375596055) (lf 1008916274136809524) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874249) (lf 1130507969201946632) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899593) (lf 7453250294686092181516) (lf 136904835899593) (lf 136904835899593)) (lf 3490145))) (node (node (node (lf 4630814725) (lf 13422362631) (lf 4630814725) (lf 4630814725)) (node (lf 837765199746654346) (lf 8412634137495366893632) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123709085524113) (lf 138002668584992) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988130267224) (lf 936849887629803542) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695919) (lf 7822320290746845429784) (lf 1695919) (lf 1695919)) (node (lf 3959840787) (lf 9150566957436944203852) (lf 3959840787) (lf 3959840787)) (node (lf 9224371956933029675210) (lf 1130517868430622782) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 90165859614756) (lf 3211535) (lf 3211535))) (node (node (lf 18143619751945) (lf 7822338316140471222316) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356162593) (lf 1117012562812010586) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 101164197117960) (lf 15504023779) (lf 15504023779)) (node (lf 3375425) (lf 104465953390654) (lf 3375425) (lf 3375425))) (node (node (lf 1335331) (lf 116555346772020) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 1130493675819008012) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941613) (lf 936825694213242892) (lf 1941613) (lf 1941613)) (lf 3457387))) (node (node (node (lf 110510650499205) (lf 14227767307) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125901) (lf 1116998268758081600) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569923) (lf 1130517866685792292) (lf 14698569923) (lf 14698569923)) (node (lf 2105595) (lf 101165405241370) (lf 2105595) (lf 2105595))) (node (node (lf 11879456905) (lf 9150539907251877609496) (lf 11879456905) (lf 11879456905)) (node (lf 12819308695) (lf 1117004865827848268) (lf 12819308695) (lf 12819308695)) (node (lf 15101305045) (lf 1130525566220091472) (lf 15101305045) (lf 15101305045)) (node (lf 3408153) (lf 936849888703545382) (lf 3408153) (lf 3408153))) (node (node (lf 1269787) (lf 8412697176895033917484) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 15301853284) (lf 1663171) (lf 1663171)) (node (lf 1099008067021611234) (lf 1044909887320686600) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3260747) (lf 130854232637528) (lf 3260747) (lf 3260747))) (node (node (lf 8338730055520019054755) (lf 15301640244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 1130494775867523092) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291503) (lf 7010501419716539875348) (lf 69826438291503) (lf 69826438291503)) (lf 3539321)))) (node (node (node (node (lf 548871) (lf 83569997447179) (lf 548871) (lf 548871)) (node (lf 3288653861) (lf 109963645616186) (lf 3288653861) (lf 3288653861)) (node (lf 6375989323) (lf 1130517865746268182) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 909808493555908628) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 868363) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 981894677043822664) (lf 7449600047) (lf 7449600047)) (node (lf 1827027) (lf 1130525563669954602) (lf 1827027) (lf 1827027)) (node (lf 17248821441) (lf 6494001601647080685604) (lf 17248821441) (lf 17248821441))) (node (node (lf 46732801122309) (lf 136349643374616) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104751532957909018) (lf 1026937271729553492) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101321375) (lf 666607517547266056) (lf 15101321375) (lf 15101321375)) (node (lf 3408169) (lf 999900283755282474) (lf 3408169) (lf 3408169))) (node (node (lf 14765211788) (lf 136350985551916) (lf 14765211788) (lf 14765211788)) (node (lf 1892547) (lf 1130484879457419272) (lf 1892547) (lf 1892547)) (node (lf 66527500755045) (lf 6272586616372495335436) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440987) (lf 1071978764487606360) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597603) (lf 864793387331960843) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 8412724206189379584058) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750395921) (lf 1130525562596212762) (lf 53331750395921) (lf 53331750395921)) (node (lf 958549) (lf 7674584207470803320854) (lf 958549) (lf 958549))) (node (node (lf 385055) (lf 954846689523826712) (lf 385055) (lf 385055)) (node (lf 4362477585) (lf 13422805064) (lf 4362477585) (lf 4362477585)) (node (lf 1794139) (lf 134702926594110) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 8560081973902582349860) (lf 3178761) (lf 3178761))) (node (node (lf 10268893331) (lf 8043645201829859950636) (lf 10268893331) (lf 10268893331)) (node (lf 96114251527134608856825886) (lf 8486529214475047567450) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709958095056) (lf 828753600028393480) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473717) (lf 8560145030894435418160) (lf 3473717) (lf 3473717))) (node (node (lf 14966579355) (lf 109959619084340) (lf 14966579355) (lf 14966579355)) (node (lf 99135754527527676485861384) (lf 936823497538797576) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136355080077512) (lf 855785093665898508) (lf 136355080077512) (lf 136355080077512)) (lf 3375461))) (node (node (node (lf 10000375941) (lf 1008918473160097803) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 8412697187890150195264) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322190992) (lf 138004279394336) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140754200461496) (lf 855766398478565398) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 2214731789) (lf 9150485864056349065240) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 1008918473831350348) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956382669815962) (lf 1130531062570352702) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326223) (lf 8560226089090658467876) (lf 3326223) (lf 3326223))) (node (node (lf 10330573015638421454868) (lf 112161729380396) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691389105) (lf 1035951068054077536) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 1071957875511640072) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 12348751940) (lf 3506497) (lf 3506497))) (node (node (lf 2886000675) (lf 1008926169741606964) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 1130500272888872972) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693645) (lf 7010438369321756573716) (lf 7315693645) (lf 7315693645)) (lf 3482023))) (node (node (node (lf 900803498022609028) (lf 119856096428122) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130303739076749) (lf 7822338331533634011208) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132995625029) (lf 1130496976098770982) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105581) (lf 936838887815544864) (lf 2105581) (lf 2105581))) (node (node (lf 1204243) (lf 119856968712216) (lf 1204243) (lf 1204243)) (node (lf 12819161239) (lf 1117004866230616140) (lf 12819161239) (lf 12819161239)) (node (lf 1810645) (lf 134705744511064) (lf 1810645) (lf 1810645)) (node (lf 3162395) (lf 1071957877524906022) (lf 3162395) (lf 3162395))) (node (node (lf 10404368998033136959498) (lf 981879285223211052) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235375299) (lf 136354877866086) (lf 15235375299) (lf 15235375299)) (node (lf 1099008067021611172) (lf 5682263784414951669772) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3490125) (lf 936853182003937342) (lf 3490125) (lf 3490125))) (node (node (lf 6778363941) (lf 1117019159478976564) (lf 6778363941) (lf 6778363941)) (node (lf 100344827939107644646129676) (lf 1130507970007253012) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040902830) (lf 7010510426915794632724) (lf 16040902830) (lf 16040902830)) (lf 3391869)))) (node (node (node (node (lf 548883) (lf 94561490010123) (lf 548883) (lf 548883)) (node (lf 7046832167) (lf 918836585679126586) (lf 7046832167) (lf 7046832167)) (node (lf 1712335) (lf 1130534358420930582) (lf 1712335) (lf 1712335)) (node (lf 2007267) (lf 936830092259754004) (lf 2007267) (lf 2007267))) (node (node (lf 11610988677) (lf 16643981319) (lf 11610988677) (lf 11610988677)) (node (lf 16040468655) (lf 8486511190180933402696) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332425) (lf 138001058758704) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 7674593222366639472676) (lf 3219847) (lf 3219847))) (node (node (lf 14295408787) (lf 918828887084269612) (lf 14295408787) (lf 14295408787)) (node (lf 105015911211163) (lf 14227947604) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 675614716802023432) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 1071950177185234986) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 12482723892) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852101) (lf 137997836353544) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274569) (lf 8781343810401557757964) (lf 7047274569) (lf 7047274569)) (lf 3162463))) (node (node (node (lf 1409359877) (lf 102263037575179) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 126456320278586) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396644407632502259728) (lf 137999715434528) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007253) (lf 7010555464011580047382) (lf 2007253) (lf 2007253))) (node (node (lf 1302673) (lf 837753100688637976) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 954875278302806092) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 138002669437008) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 101166076330020) (lf 3326217) (lf 3326217))) (node (node (lf 1302679) (lf 864785694911365164) (lf 1302679) (lf 1302679)) (node (lf 106115691405487) (lf 126458467762266) (lf 106115691405487) (lf 106115691405487)) (node (lf 140752589652176) (lf 8781397851398063046664) (lf 140752589652176) (lf 140752589652176)) (node (lf 3391803) (lf 1071953475719954480) (lf 3391803) (lf 3391803))) (node (node (lf 999903581552459926) (lf 1026932871938015284) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128107132035209) (lf 1103509461182251016) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030076801067) (lf 101164465717260) (lf 61030076801067) (lf 61030076801067)) (lf 3506533))) (node (node (node (lf 73735) (lf 13690830855) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 981890280339488832) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 1103478676735262756) (lf 6107603027) (lf 6107603027)) (node (lf 1007723) (lf 936831191771381782) (lf 1007723) (lf 1007723))) (node (node (lf 3288473609) (lf 918817893981454360) (lf 3288473609) (lf 3288473609)) (node (lf 1387172460461703188) (lf 1026932872340865100) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241869901) (lf 134705744511044) (lf 6241869901) (lf 6241869901)) (node (lf 3277077) (lf 828759099599880230) (lf 3277077) (lf 3277077))) (node (node (lf 101715094462601) (lf 8265096202707324796972) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027620231119024) (lf 136354475212896) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731139018789) (lf 936823494653018120) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227973) (lf 111063023157322) (lf 3227973) (lf 3227973))) (node (node (lf 11476967587) (lf 14630469684) (lf 11476967587) (lf 11476967587)) (node (lf 981897982156300426) (lf 1130517865075179532) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906676909) (lf 8781325800401094754324) (lf 15906676909) (lf 15906676909)) (lf 3539315))) (node (node (node (lf 1138699) (lf 119855223881739) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 112163608428616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 1130507971215212582) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941725) (lf 101166881308704) (lf 1941725) (lf 1941725))) (node (node (lf 5570224147) (lf 8486511163792654336024) (lf 5570224147) (lf 5570224147)) (node (lf 104465954029718) (lf 119860995244116) (lf 104465954029718) (lf 104465954029718)) (node (lf 69825498701915) (lf 1130534363923857512) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293467) (lf 1071947978161815590) (lf 3293467) (lf 3293467))) (node (node (lf 12550660251) (lf 9150593961442522431532) (lf 12550660251) (lf 12550660251)) (node (lf 55530505183301) (lf 1032298) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 6272559594774731063308) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 114355115524164) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565667) (lf 8456585268) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301325) (lf 1130531059751780372) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407076245678) (lf 7674611227969055965204) (lf 131407076245678) (lf 131407076245678)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 981879286095626284) (lf 1204357) (lf 1204357)) (node (lf 7046733833) (lf 8412670162993851039802) (lf 7046733833) (lf 7046733833)) (node (lf 14966972619) (lf 1130496975293464602) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 1071938082557329428) (lf 2056403) (lf 2056403))) (node (node (lf 7527046280383705464964) (lf 774702702281457688) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 1008916276150272072) (lf 12819226791) (lf 12819226791)) (node (lf 48933972287513) (lf 1130514568956166192) (lf 48933972287513) (lf 48933972287513)) (node (lf 3285391) (lf 828755800930730020) (lf 3285391) (lf 3285391))) (node (node (lf 14295408773) (lf 94565113954348) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998013082) (lf 14228111444) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332287299617) (lf 6125057697579801018376) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326251) (lf 101166881636400) (lf 3326251) (lf 3326251))) (node (node (lf 2080595991) (lf 12885426228) (lf 2080595991) (lf 2080595991)) (node (lf 48933166948361) (lf 1130496974085505032) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032777) (lf 828753600296828940) (lf 8121032777) (lf 8121032777)) (lf 3342687))) (node (node (node (lf 2483134469) (lf 918844280247222279) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 136351925076026) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085573321) (lf 16845832224) (lf 123709085573321) (lf 123709085573321)) (node (lf 2039929) (lf 792716003695263766) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 864774698452910104) (lf 1433739) (lf 1433739)) (node (lf 105564995944592) (lf 8265123241897275113548) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584825608357357895706) (lf 134705745166440) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260685) (lf 7674701308757696561188) (lf 3260685) (lf 3260685))) (node (node (lf 48929945346069) (lf 900814490588217388) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325103) (lf 1117012562409242714) (lf 12819325103) (lf 12819325103)) (node (lf 6778806339) (lf 7674638242969750470664) (lf 6778806339) (lf 6778806339)) (node (lf 3162431) (lf 1044931877553242160) (lf 3162431) (lf 3162431))) (node (node (lf 10625612834976808763408) (lf 112158642372660) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 58829979639883) (lf 1130484879725854732) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176133265261609002) (lf 7674755338759085572108) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3457383))) (node (node (node (lf 1677860873) (lf 981901273039798283) (lf 1677860873) (lf 1677860873)) (node (lf 97318390292645) (lf 125357211287616) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 138001058660388) (lf 14295916691) (lf 14295916691)) (node (lf 2056379) (lf 7674611231267590848538) (lf 2056379) (lf 2056379))) (node (node (lf 5436219409) (lf 8412670144302153367576) (lf 5436219409) (lf 5436219409)) (node (lf 12819308723) (lf 126457528238156) (lf 12819308723) (lf 12819308723)) (node (lf 15101305051) (lf 1130525565817438282) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 8560081975002093977638) (lf 3227927) (lf 3227927))) (node (node (lf 101165338640532) (lf 116559775957036) (lf 101165338640532) (lf 101165338640532)) (node (lf 1597507) (lf 15301689444) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 936823495189987336) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490121) (lf 1044949475108126800) (lf 3490121) (lf 3490121))) (node (node (lf 12013854883) (lf 15033172020) (lf 12013854883) (lf 12013854883)) (node (lf 51132727140427) (lf 1130485979774369812) (lf 51132727140427) (lf 51132727140427)) (node (lf 69826438324327) (lf 81369766297620) (lf 69826438324327) (lf 69826438324327)) (lf 3424633))) (node (node (node (lf 614411) (lf 125353654567012) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 8265096218100487585864) (lf 3288719399) (lf 3288719399)) (node (lf 102762974708232082422267924) (lf 1103509463195516966) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 69826975096895) (lf 12348751904) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14161191059) (lf 1026904285038542872) (lf 14161191059) (lf 14161191059)) (node (lf 16711622809) (lf 8486511196778003169364) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451359) (lf 7674476113383164837896) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277089) (lf 1044926379995103270) (lf 3277089) (lf 3277089))) (node (node (lf 14698373275) (lf 9150611975841031946284) (lf 14698373275) (lf 14698373275)) (node (lf 97926090784102505085681668) (lf 137999045009434) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 666609715228344332) (lf 16040927463) (lf 16040927463)) (node (lf 3473749) (lf 130849266401348) (lf 3473749) (lf 3473749))) (node (node (lf 125355399856260) (lf 8043645209526441345082) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062963875027697804) (lf 1103472078725873686) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1007735) (lf 8781442893991406600212) (lf 1007735) (lf 1007735)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 918817891967762443) (lf 286725) (lf 286725)) (node (lf 11745419427) (lf 7822320309438543102010) (lf 11745419427) (lf 11745419427)) (node (lf 5436465227) (lf 138001058545686) (lf 5436465227) (lf 5436465227)) (node (lf 1007699) (lf 7674701299961603538964) (lf 1007699) (lf 1007699))) (node (node (lf 1155085) (lf 15435874315) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 9150539933640156676168) (lf 7449468971) (lf 7449468971)) (node (lf 134154714497172) (lf 1130514568553513002) (lf 134154714497172) (lf 134154714497172)) (node (lf 14093884496544365527102) (lf 127550328700960) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1220629) (lf 10201415704) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 1026937270387376212) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195727) (lf 6124985639985762959368) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 792726998811541546) (lf 3260711) (lf 3260711))) (node (node (lf 14832279693) (lf 11543593004) (lf 14832279693) (lf 14832279693)) (node (lf 1695945) (lf 138004682154094) (lf 1695945) (lf 1695945)) (node (lf 16040911015) (lf 8559955859918876213260) (lf 16040911015) (lf 16040911015)) (node (lf 3342681) (lf 1044949469739286608) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597579) (lf 105557411659787) (lf 1597579) (lf 1597579)) (node (lf 1333122667527831560) (lf 981886980462428218) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1712209) (lf 1130514567479771162) (lf 1712209) (lf 1712209)) (node (lf 1126034062429536434) (lf 82469277925398) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 385035) (lf 774702705905336344) (lf 385035) (lf 385035)) (node (lf 4362477615) (lf 13422641224) (lf 4362477615) (lf 4362477615)) (node (lf 66526426767385) (lf 1103509463866605616) (lf 66526426767385) (lf 66526426767385)) (node (lf 3449251) (lf 792723698934480932) (lf 3449251) (lf 3449251))) (node (node (lf 1252013892092182534) (lf 7822257251347178405932) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 69823350956063) (lf 123159932829786) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025212113) (lf 8560027915313891016712) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375413) (lf 7674701315354766327856) (lf 3375413) (lf 3375413))) (node (node (lf 6375858207) (lf 109958276907060) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745161) (lf 134699301765128) (lf 57730333745161) (lf 57730333745161)) (node (lf 136355080093924) (lf 765688908372852748) (lf 136355080093924) (lf 136355080093924)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 13422362635) (lf 9463472261) (lf 9463472261)) (node (lf 837764100167843978) (lf 112163071557696) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1008921229322191048) (lf 16845045792) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956185273) (lf 101165136805910) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 927837191354318986) (lf 8265042148516679974936) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1532083) (lf 981896877409255500) (lf 1532083) (lf 1532083)) (node (lf 9224371956933029675162) (lf 138001460691006) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244303) (lf 1044925280483311652) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233365) (lf 8265060173910305767468) (lf 48930482233365) (lf 48930482233365)) (node (lf 175926223028272) (lf 125359358771296) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 936849886690279432) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 999903583229689918) (lf 3408193) (lf 3408193))) (node (node (lf 2617548835) (lf 14227767348) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 1130494775330652172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742821) (lf 675621310113693716) (lf 7315742821) (lf 7315742821)) (lf 3506539))) (node (node (node (lf 110511187370117) (lf 116556688949259) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390243469) (lf 105561572851776) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 1130525563267301412) (lf 14698569875) (lf 14698569875)) (node (lf 2056429) (lf 1044936278955327514) (lf 2056429) (lf 2056429))) (node (node (lf 14026940553) (lf 954846692342661144) (lf 14026940553) (lf 14026940553)) (node (lf 12416508055) (lf 112158642618444) (lf 12416508055) (lf 12416508055)) (node (lf 15101305037) (lf 1103509466014089296) (lf 15101305037) (lf 15101305037)) (node (lf 3424537) (lf 101166210547750) (lf 3424537) (lf 3424537))) (node (node (lf 50031738740763) (lf 981879283881033772) (lf 50031738740763) (lf 50031738740763)) (node (lf 1728707) (lf 1117018060370149476) (lf 1728707) (lf 1728707)) (node (lf 9003074085041039229092) (lf 1071931485487562760) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342667) (lf 1044957171689521246) (lf 3342667) (lf 3342667))) (node (node (lf 1351717) (lf 1117018059967332404) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1130496974890811412) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538449985582) (lf 7674584206371291693076) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 83572212711448) (lf 155659) (lf 155659)) (node (lf 2617548809) (lf 7822338323837052616762) (lf 2617548809) (lf 2617548809)) (node (lf 7449731147) (lf 137998776336406) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 936830091722784788) (lf 679987) (lf 679987))) (node (node (lf 11611021453) (lf 1138794) (lf 11611021453) (lf 11611021453)) (node (lf 11879702699) (lf 119860189937736) (lf 11879702699) (lf 11879702699)) (node (lf 1728663) (lf 1103509463463952426) (lf 1728663) (lf 1728663)) (node (lf 141303889002688) (lf 828753601907441700) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10182981044251920580612) (lf 10201579544) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104751532957843482) (lf 1035944469642133588) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14967070927) (lf 8559955857719852957704) (lf 14967070927) (lf 14967070927)) (node (lf 3457321) (lf 1044936280029069354) (lf 3457321) (lf 3457321))) (node (node (lf 120956615032972) (lf 11543756844) (lf 120956615032972) (lf 120956615032972)) (node (lf 1892559) (lf 1130485978969063432) (lf 1892559) (lf 1892559)) (node (lf 7047274597) (lf 7010456379322219577356) (lf 7047274597) (lf 7047274597)) (node (lf 3473755) (lf 1071984262045827160) (lf 3473755) (lf 3473755)))) (node (node (node (lf 873787397950750852) (lf 981886982677020730) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 58827831894059) (lf 1008908578226700346) (lf 58827831894059) (lf 58827831894059)) (node (lf 101553310987325458780586000) (lf 1130531060154433562) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958517) (lf 828753600967917590) (lf 958517) (lf 958517))) (node (node (lf 647199) (lf 1026904284635496472) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 8043735291414593568844) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52233044189259) (lf 138001461477438) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211529) (lf 8781442902787499622436) (lf 3211529) (lf 3211529))) (node (node (lf 10671562903) (lf 8412580083304722071596) (lf 10671562903) (lf 10671562903)) (node (lf 11732696719620923834398) (lf 1026940568922259546) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140752589668572) (lf 7674593206973476683784) (lf 140752589668572) (lf 140752589668572)) (node (lf 3506485) (lf 8781505959779352690736) (lf 3506485) (lf 3506485))) (node (node (lf 12819095703) (lf 954875276826345524) (lf 12819095703) (lf 12819095703)) (node (lf 15638077641) (lf 1130517864806744072) (lf 15638077641) (lf 15638077641)) (node (lf 61030211084363) (lf 101164465553420) (lf 61030211084363) (lf 61030211084363)) (lf 3391845))) (node (node (node (lf 11074117765) (lf 1008918476045942860) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 981890278997311552) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322158224) (lf 138004682096672) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905574121656) (lf 8560145016600784257046) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 3288473613) (lf 900803496814116888) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 123158993305676) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 1130534361105285182) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 1044925280483475492) (lf 3178773) (lf 3178773))) (node (node (lf 10330573015638421438472) (lf 9150503889449974857772) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 141300197744817) (lf 15033253984) (lf 141300197744817) (lf 141300197744817)) (node (lf 1035953273856082082) (lf 7674701293364533772296) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522881) (lf 127555697705028) (lf 3522881) (lf 3522881))) (node (node (lf 3422904355) (lf 1026940568519524404) (lf 3422904355) (lf 3422904355)) (node (lf 120410416439491) (lf 1130507969470382092) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315693613) (lf 7674521155976508391444) (lf 7315693613) (lf 7315693613)) (lf 3359091))) (node (node (node (lf 109960827576452) (lf 14630469639) (lf 109960827576452) (lf 109960827576452)) (node (lf 792728653582860428) (lf 8043699260418551283784) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 1130500274633703462) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105565) (lf 90165859352608) (lf 2105565) (lf 2105565))) (node (node (lf 1543675923) (lf 9150566928849641881624) (lf 1543675923) (lf 1543675923)) (node (lf 104465954128038) (lf 8265123246295321624660) (lf 104465954128038) (lf 104465954128038)) (node (lf 1810637) (lf 138004682096728) (lf 1810637) (lf 1810637)) (node (lf 3195163) (lf 855775194571587622) (lf 3195163) (lf 3195163))) (node (node (lf 10404369013426501148682) (lf 8412724198492798189612) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 55530505150531) (lf 15436071014) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 666609712812425228) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 1044939574134636606) (lf 3178833) (lf 3178833))) (node (node (lf 6778429477) (lf 126452293746740) (lf 6778429477) (lf 6778429477)) (node (lf 100344827939109294114897932) (lf 1130514567077117972) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407076245678) (lf 7674593213570546450452) (lf 131407076245678) (lf 131407076245678)) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 837764092583575563) (lf 548899) (lf 548899)) (node (lf 7046750217) (lf 112162668904506) (lf 7046750217) (lf 7046750217)) (node (lf 14966989007) (lf 137999044313114) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 8560226080294565445652) (lf 2007251) (lf 2007251))) (node (node (lf 13758472325) (lf 16643981323) (lf 13758472325) (lf 13758472325)) (node (lf 11745452199) (lf 1008916274808094792) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 1103486374122078256) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 747687704002871332) (lf 3227907) (lf 3227907))) (node (node (lf 10268876933) (lf 954857684640104492) (lf 10268876933) (lf 10268876933)) (node (lf 102816351084699) (lf 1117009263874359380) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018385) (lf 101164196823048) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 855785096081817648) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 102263037575220) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874309) (lf 1103472077786349576) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 909804095509102604) (lf 66527500738633) (lf 66527500738633)) (lf 3211615))) (node (node (node (lf 2483101701) (lf 102263910547514) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 12483117114) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396644407632368042000) (lf 137999849668640) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523817079) (lf 792716002353086486) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433745) (lf 102264782405656) (lf 1433745) (lf 1433745)) (node (lf 105564995961004) (lf 116561923440716) (lf 105564995961004) (lf 105564995961004)) (node (lf 50033349713947) (lf 12349038680) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 999900283352629284) (lf 3178765) (lf 3178765))) (node (node (lf 1253401) (lf 7822320301741961707564) (lf 1253401) (lf 1253401)) (node (lf 106115691405471) (lf 9150621008329054142554) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 828755799051681800) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 8781560002974881234992) (lf 3440955) (lf 3440955))) (node (node (lf 35736342749209) (lf 112157300195380) (lf 35736342749209) (lf 35736342749209)) (node (lf 127557309112456) (lf 1130531058946473992) (lf 127557309112456) (lf 127557309112456)) (node (lf 61030076604459) (lf 1044936278015803404) (lf 61030076604459) (lf 61030076604459)) (lf 3539301))) (node (node (node (lf 188423) (lf 13690830859) (lf 188423) (lf 188423)) (node (lf 11068532859376786292772) (lf 1008911876761583680) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1745107) (lf 792723702625468452) (lf 1745107) (lf 1745107)) (node (lf 1007707) (lf 1044917583902081046) (lf 1007707) (lf 1007707))) (node (node (lf 5435957257) (lf 112160387203096) (lf 5435957257) (lf 5435957257)) (node (lf 11363716796102272647188) (lf 125358016593996) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321749) (lf 138004682096708) (lf 6510321749) (lf 6510321749)) (node (lf 3326229) (lf 7010555472807673069606) (lf 3326229) (lf 3326229))) (node (node (lf 101715094446217) (lf 8412670155297269645356) (lf 101715094446217) (lf 101715094446217)) (node (lf 140750441922744) (lf 15033417824) (lf 140750441922744) (lf 140750441922744)) (node (lf 107598678076773038304280644) (lf 74772696825864) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260741) (lf 999910180299456586) (lf 3260741) (lf 3260741))) (node (node (lf 12013838499) (lf 1117012562409111604) (lf 12013838499) (lf 12013838499)) (node (lf 981897982089117834) (lf 1130525561656688652) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906480301) (lf 738671705165398036) (lf 15906480301) (lf 15906480301)) (lf 3252619))) (node (node (node (lf 106507) (lf 119856096591962) (lf 106507) (lf 106507)) (node (lf 1062946280693858444) (lf 9150503904843137646664) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51132995510293) (lf 1130514568285077542) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058959936815324) (lf 855780690384781344) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 10134659219) (lf 1008889886529028120) (lf 10134659219) (lf 10134659219)) (node (lf 104465551376534) (lf 9150566961834990714964) (lf 104465551376534) (lf 104465551376534)) (node (lf 69825498701903) (lf 5460866824533992112136) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178785) (lf 936839987864404006) (lf 3178785) (lf 3178785))) (node (node (lf 14698143899) (lf 1008900882987483180) (lf 14698143899) (lf 14698143899)) (node (lf 55531042054213) (lf 136347898544234) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238713586335782) (lf 6493920523659648335884) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3375445) (lf 999913472794427460) (lf 3375445) (lf 3375445))) (node (node (lf 125905692565637) (lf 16643981364) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323533) (lf 1130534358286712852) (lf 130306155323533) (lf 130306155323533)) (node (lf 974965) (lf 828759098391920660) (lf 974965) (lf 974965)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 1008900880973791243) (lf 1335429) (lf 1335429)) (node (lf 7046832137) (lf 954865382698156090) (lf 7046832137) (lf 7046832137)) (node (lf 16040714443) (lf 1130500273828397082) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 101165136347158) (lf 2056371) (lf 2056371))) (node (node (lf 139275) (lf 7084324427007554584600) (lf 139275) (lf 139275)) (node (lf 16040452263) (lf 125357748158536) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865689) (lf 1103496269726875696) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293443) (lf 765702102512386084) (lf 3293443) (lf 3293443))) (node (node (lf 954846693886673028) (lf 11543150636) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126002723126591642) (lf 1117009264277127252) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12986944728738600517712) (lf 6493992579054663139336) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391789) (lf 999900284157935664) (lf 3391789) (lf 3391789))) (node (node (lf 4228112411) (lf 918844280247222324) (lf 4228112411) (lf 4228112411)) (node (lf 57729259970569) (lf 1103478674856214536) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835916005) (lf 7453232280287582666764) (lf 136904835916005) (lf 136904835916005)) (lf 3375457))) (node (node (node (lf 4630618117) (lf 954873077803057159) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649251) (lf 12483280954) (lf 102816082649251) (lf 102816082649251)) (node (lf 123709085556937) (lf 138001460477984) (lf 123709085556937) (lf 123709085556937)) (node (lf 13872496543863466164312) (lf 8560081966206000955414) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695883) (lf 105563317338136) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 8412697194487219961932) (lf 1466419) (lf 1466419)) (node (lf 104576584816600607743361050) (lf 138004280049768) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293453) (lf 855774095059959844) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768329) (lf 109962706092076) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819325087) (lf 119855224012890) (lf 12819325087) (lf 12819325087)) (node (lf 6778806307) (lf 792708307113869320) (lf 6778806307) (lf 6778806307)) (node (lf 3277119) (lf 1071953475720118320) (lf 3277119) (lf 3277119))) (node (node (lf 10625756950164884619280) (lf 981901273039798324) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 58829979607107) (lf 1130488178260787212) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288176133265261412394) (lf 909804096448970764) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3359083))) (node (node (node (lf 4899086345) (lf 1026937269984591883) (lf 4899086345) (lf 4899086345)) (node (lf 97318390292621) (lf 1026926276613275712) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794259) (lf 1130507971080994852) (lf 1794259) (lf 1794259)) (node (lf 1007725) (lf 7010555466210603302938) (lf 1007725) (lf 1007725))) (node (node (lf 9731940489) (lf 8486457120597125791768) (lf 9731940489) (lf 9731940489)) (node (lf 12416606375) (lf 9150621000632472748108) (lf 12416606375) (lf 12416606375)) (node (lf 14832853205) (lf 1103509465611436106) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 855785095410728998) (lf 3277079) (lf 3277079))) (node (node (lf 828746454143238280) (lf 9150539918246993887276) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 5033730115) (lf 1117018059967381604) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304034852) (lf 8560226073697495678984) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162443) (lf 1071971072872398928) (lf 3162443) (lf 3162443))) (node (node (lf 15235080355) (lf 1117015860944044084) (lf 15235080355) (lf 15235080355)) (node (lf 59928820162635) (lf 1130488178797658132) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438324303) (lf 1071938082556870676) (lf 69826438324303) (lf 69826438324303)) (lf 3449251))) (node (node (node (lf 1155211) (lf 15301640199) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 8412670170690432434248) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726246480931749908) (lf 1130534359494672422) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826438225983) (lf 122058139484192) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403111059) (lf 125354526933016) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184537) (lf 1008922871877861460) (lf 136902151184537) (lf 136902151184537)) (node (lf 12913153249393756454942) (lf 630578720528236552) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293473) (lf 1071947978161979430) (lf 3293473) (lf 3293473))) (node (node (lf 8043618172539877081226) (lf 1026915281496997932) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 97926681079912863791333380) (lf 137999716098084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 7453151215494289850380) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490133) (lf 8191291228506517274698) (lf 3490133) (lf 3490133))) (node (node (lf 125355869642884) (lf 8265006138411358617658) (lf 125355869642884) (lf 125355869642884)) (node (lf 8707854109071898132620) (lf 1130493676490096662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 855785094202769428) (lf 974947) (lf 974947)) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 954846689523597323) (lf 548869) (lf 548869)) (node (lf 15503515811) (lf 8043681238323460374586) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 1130507970141470742) (lf 6376005711) (lf 6376005711)) (node (lf 1007667) (lf 855765298966937620) (lf 1007667) (lf 1007667))) (node (node (lf 9887652990688889487364) (lf 15436177510) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228243495) (lf 954873080621727816) (lf 4228243495) (lf 4228243495)) (node (lf 1098999269653364884) (lf 1130517867088445482) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249018081) (lf 114355115524128) (lf 17249018081) (lf 17249018081))) (node (node (lf 46732801122323) (lf 1116976278525526040) (lf 46732801122323) (lf 46732801122323)) (node (lf 32439015923739) (lf 125358553464916) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195679) (lf 6493920521460625080328) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309863) (lf 8560081977201117233194) (lf 3309863) (lf 3309863))) (node (node (lf 10335977612) (lf 1116987273641803820) (lf 10335977612) (lf 10335977612)) (node (lf 15503843529) (lf 1103458883646619656) (lf 15503843529) (lf 15503843529)) (node (lf 1071984270166999206) (lf 8781316788803793485836) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3359067) (lf 1071971067906162768) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 425995) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 119859250413626) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 1130517866014703642) (lf 53331750395977) (lf 53331750395977)) (node (lf 991349) (lf 1044917583901622294) (lf 991349) (lf 991349))) (node (node (lf 647179) (lf 94568200896536) (lf 647179) (lf 647179)) (node (lf 4362477613) (lf 109959619362888) (lf 4362477613) (lf 4362477613)) (node (lf 12691792317210304249880) (lf 1130531061630828592) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3514795) (lf 7674638258362913259556) (lf 3514795) (lf 3514795))) (node (node (lf 1252017190694215686) (lf 837764095804915756) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 69823216705583) (lf 9150593986731289870426) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345490641) (lf 8781388844198808289288) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391797) (lf 855780692129726512) (lf 3391797) (lf 3391797))) (node (node (lf 10671579287) (lf 13422362676) (lf 10671579287) (lf 10671579287)) (node (lf 12101532530700077006856) (lf 1130514566271811592) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 128108541542600) (lf 8560054939110678544396) (lf 128108541542600) (lf 128108541542600)) (lf 3539297))) (node (node (node (lf 10000343173) (lf 13422911560) (lf 10000343173) (lf 10000343173)) (node (lf 837765199679471754) (lf 116561118134336) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8265082710607389065360) (lf 138003608223776) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140754200461544) (lf 1044936278686892054) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1187857) (lf 8412616101106624823320) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 8412724216084984234060) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029609626) (lf 1130525565012131902) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260687) (lf 936838888352776228) (lf 3260687) (lf 3260687))) (node (node (lf 48929945329673) (lf 8412634126500250615852) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926223028256) (lf 126458870415456) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 101164197281800) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 111063023042628) (lf 3440961) (lf 3440961))) (node (node (lf 2885984291) (lf 1117009263874179124) (lf 2885984291) (lf 2885984291)) (node (lf 113813212455107) (lf 1130496974353940492) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315742797) (lf 6051207677487115059220) (lf 7315742797) (lf 7315742797)) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 1008926169741606923) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577765) (lf 136352327729216) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 1103509463061299236) (lf 1744981) (lf 1744981)) (node (lf 2056413) (lf 7674701303260138422298) (lf 2056413) (lf 2056413))) (node (node (lf 14027202705) (lf 8412697165899917639704) (lf 14027202705) (lf 14027202705)) (node (lf 12819259543) (lf 136353133035596) (lf 12819259543) (lf 12819259543)) (node (lf 1843421) (lf 1130534362313244752) (lf 1843421) (lf 1843421)) (node (lf 3490073) (lf 999900283486847014) (lf 3490073) (lf 3490073))) (node (node (lf 50031738707987) (lf 119858310889516) (lf 50031738707987) (lf 50031738707987)) (node (lf 1859779) (lf 15435907174) (lf 1859779) (lf 1859779)) (node (lf 1099005867797004452) (lf 8781695088973470040072) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3391821) (lf 1071978769453793374) (lf 3391821) (lf 3391821))) (node (node (lf 3557072931) (lf 125352782102580) (lf 3557072931) (lf 3557072931)) (node (lf 100344827939109294114947140) (lf 1130500273425743892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584176538181550126) (lf 738671708655091732) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 10200743947) (lf 286731) (lf 286731)) (node (lf 7046750245) (lf 8412634134196832010298) (lf 7046750245) (lf 7046750245)) (node (lf 7449862223) (lf 1130525562327777302) (lf 7449862223) (lf 7449862223)) (node (lf 111830139851395718072385586) (lf 7674755343157132083220) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13758505101) (lf 136348770959466) (lf 13758505101) (lf 13758505101)) (node (lf 11879702695) (lf 9150566955237920948296) (lf 11879702695) (lf 11879702695)) (node (lf 1826967) (lf 1130531061228175402) (lf 1826967) (lf 1826967)) (node (lf 3187075) (lf 7010510435711887654948) (lf 3187075) (lf 3187075))) (node (node (lf 10268876947) (lf 1116976278928293912) (lf 10268876947) (lf 10268876947)) (node (lf 11585104749883086422042) (lf 126458065109076) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967070879) (lf 675614713043927048) (lf 14967070879) (lf 14967070879)) (node (lf 3522857) (lf 8191264189316566958122) (lf 3522857) (lf 3522857))) (node (node (lf 14765162636) (lf 1116987274044571692) (lf 14765162636) (lf 14765162636)) (node (lf 126457663258818) (lf 1130488177992351752) (lf 126457663258818) (lf 126457663258818)) (node (lf 66527500755017) (lf 7453178237092054122508) (lf 66527500755017) (lf 66527500755017)) (lf 3490139))) (node (node (node (lf 1089541) (lf 102263910383674) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 123157785346106) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396576851988690042896) (lf 1130534358689366042) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2040053) (lf 7674593214670058078230) (lf 2040053) (lf 2040053))) (node (node (lf 81605370723245044590002182) (lf 83569997676568) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 8265096220299510841420) (lf 106114751783085) (lf 106114751783085)) (node (lf 51133398212635) (lf 138002266783818) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227913) (lf 101166076166180) (lf 3227913) (lf 3227913))) (node (node (lf 1253527) (lf 864785693569187884) (lf 1253527) (lf 1253527)) (node (lf 11732696719070832476190) (lf 125358956118106) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1153045214564942032) (lf 747672310840082440) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522869) (lf 936845484885573680) (lf 3522869) (lf 3522869))) (node (node (lf 14966579351) (lf 981896874993221684) (lf 14966579351) (lf 14966579351)) (node (lf 14027399305) (lf 137997836812296) (lf 14027399305) (lf 14027399305)) (node (lf 61030211084331) (lf 909828289194442764) (lf 61030211084331) (lf 61030211084331)) (lf 3424613))) (node (node (node (lf 11074183301) (lf 112157300195335) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 119859653066816) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229187940496) (lf 1130494776941264932) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056315) (lf 936831191234412566) (lf 2056315) (lf 2056315))) (node (node (lf 5435957261) (lf 7822338305145354944536) (lf 5435957261) (lf 5435957261)) (node (lf 29140480991253) (lf 9150593979034708475980) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510321755) (lf 138002265882692) (lf 6510321755) (lf 6510321755)) (node (lf 3195157) (lf 8781695104366632828964) (lf 3195157) (lf 3195157))) (node (node (lf 84122774184073) (lf 918828890439909420) (lf 84122774184073) (lf 84122774184073)) (node (lf 141300197695665) (lf 1117015860944126048) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 855758701897170952) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 130854232637508) (lf 3547567) (lf 3547567))) (node (node (lf 6644129827) (lf 1035947767908483124) (lf 6644129827) (lf 6644129827)) (node (lf 8043708269824413548682) (lf 909804098395127820) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 675621313871790100) (lf 7315497005) (lf 7315497005)) (lf 3391859))) (node (node (node (lf 109961364447364) (lf 14630469643) (lf 109961364447364) (lf 109961364447364)) (node (lf 1062946280693907620) (lf 8265060189303468556360) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51133264076869) (lf 134702523793446) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007277) (lf 101166210138144) (lf 2007277) (lf 2007277))) (node (node (lf 1812111379) (lf 981868290106933272) (lf 1812111379) (lf 1812111379)) (node (lf 104465954128022) (lf 8412697198885266473044) (lf 104465954128022) (lf 104465954128022)) (node (lf 1826911) (lf 1130534363252768862) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 8560145025396877279270) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897410068490) (lf 1008900881645305900) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042021443) (lf 1117019159881777254) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029942616103) (lf 6051198665889813790732) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211601) (lf 1071961172301512766) (lf 3211601) (lf 3211601))) (node (node (lf 55528894341157) (lf 868404) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323595) (lf 1130525562193559572) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040706222) (lf 747678907909849108) (lf 16040706222) (lf 16040706222)) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864785690750451723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288637449) (lf 918836587021303866) (lf 3288637449) (lf 3288637449)) (node (lf 16040730831) (lf 1130493676758532122) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 8781587009179482718228) (lf 2007219) (lf 2007219))) (node (node (lf 112711552835717) (lf 16644137080) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 123158724870216) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332377) (lf 1130507971886301232) (lf 53332287332377) (lf 53332287332377)) (node (lf 3252619) (lf 8560036937906308562980) (lf 3252619) (lf 3252619))) (node (node (lf 14295441557) (lf 981879282806980652) (lf 14295441557) (lf 14295441557)) (node (lf 1126004372998078634) (lf 116556689129556) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690018337) (lf 936823494652723208) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260715) (lf 101166881472560) (lf 3260715) (lf 3260715))) (node (node (lf 4228128799) (lf 1026926274868150324) (lf 4228128799) (lf 4228128799)) (node (lf 44535120437257) (lf 1130493675550572552) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032805) (lf 738667310608580620) (lf 8121032805) (lf 8121032805)) (lf 3277151))) (node (node (node (lf 4630585349) (lf 105560230330375) (lf 4630585349) (lf 4630585349)) (node (lf 96218878664867) (lf 1116994970223198266) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912858317001) (lf 138000118136864) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147495) (lf 7453277321781414592534) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 7527136356769936703512) (lf 1695889) (lf 1695889)) (node (lf 97318457409680) (lf 9150539935839179931724) (lf 97318457409680) (lf 97318457409680)) (node (lf 104576584825608357357961290) (lf 16845832280) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195149) (lf 1044936279626416164) (lf 3195149) (lf 3195149))) (node (node (lf 18143619768341) (lf 8043681230626878980140) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575599) (lf 1035947769519194202) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 7674611221371986198536) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 936845485422542896) (lf 3506491) (lf 3506491))) (node (node (lf 35736342700049) (lf 13690830900) (lf 35736342700049) (lf 35736342700049)) (node (lf 1663051) (lf 1130534357481406472) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 7453340366678639755276) (lf 58830516477995) (lf 58830516477995)) (lf 3359079))) (node (node (node (lf 319495) (lf 112158642372615) (lf 319495) (lf 319495)) (node (lf 11068532857727317475340) (lf 123158187999296) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698586323) (lf 1130500274499485732) (lf 14698586323) (lf 14698586323)) (node (lf 1007675) (lf 8781695096670051434518) (lf 1007675) (lf 1007675))) (node (node (lf 3288604689) (lf 918817895323631640) (lf 3288604689) (lf 3288604689)) (node (lf 11363716796102272647188) (lf 9150611993433217990732) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321741) (lf 1130517869235929162) (lf 6510321741) (lf 6510321741)) (node (lf 3162391) (lf 7674638259462424887334) (lf 3162391) (lf 3162391))) (node (node (lf 828746454143238280) (lf 8486457131592242069548) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441922736) (lf 1117015861346893920) (lf 140750441922736) (lf 140750441922736)) (node (lf 107598678076773038304280612) (lf 1044909887320522760) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342661) (lf 1044946176573243466) (lf 3342661) (lf 3342661))) (node (node (lf 15235063971) (lf 119855223881780) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 1103509461450686476) (lf 1679437) (lf 1679437)) (node (lf 130307430383788) (lf 855765297221861396) (lf 130307430383788) (lf 130307430383788)) (lf 3375481))) (node (node (node (lf 221195) (lf 123152416636939) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 918844283602698312) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 137999850078246) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826975227999) (lf 1071953475719790624) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10403094675) (lf 123155503644696) (lf 10403094675) (lf 10403094675)) (node (lf 12953526425) (lf 981901275455766612) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701855) (lf 630578719186059272) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211553) (lf 8191291208715307974694) (lf 3211553) (lf 3211553))) (node (node (lf 12550627475) (lf 1026915280154820652) (lf 12550627475) (lf 12550627475)) (node (lf 55531042086981) (lf 16644030584) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257891) (lf 828743704692031500) (lf 15638257891) (lf 15638257891)) (node (lf 3391829) (lf 1044949469739221060) (lf 3391829) (lf 3391829))) (node (node (lf 94569074278532) (lf 1032244) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062970472298815690) (lf 1130488178931875862) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 958563) (lf 7010555462912068419604) (lf 958563) (lf 958563)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 11543085067) (lf 1597573) (lf 1597573)) (node (lf 1333122667527847972) (lf 116560715481146) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1827023) (lf 138001058578458) (lf 1827023) (lf 1827023)) (node (lf 1859795) (lf 82467935748118) (lf 1859795) (lf 1859795))) (node (node (lf 385041) (lf 7527046284777389129752) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 9150611991234194735176) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769417) (lf 1130517867491098672) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 8560054952304818077732) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 1116987273641361452) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 8412724223781565628506) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517664) (lf 828752500516749320) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457325) (lf 1044936280431722544) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 954873077803057204) (lf 6375596059) (lf 6375596059)) (node (lf 57730333810761) (lf 1130500272620437512) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608659657) (lf 828755799320117260) (lf 128108608659657) (lf 128108608659657)) (lf 3408225))) (node (node (node (lf 2483200005) (lf 954873077803057163) (lf 2483200005) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 109964048269376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724066449) (lf 16844881952) (lf 114912724066449) (lf 114912724066449)) (node (lf 1693419988264583272) (lf 8781442895090918227990) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433759) (lf 864774699795087384) (lf 1433759) (lf 1433759)) (node (lf 3959857203) (lf 981896876067078220) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066955) (lf 138004682702958) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 8560145024297365651492) (lf 3326221) (lf 3326221))) (node (node (lf 48930482233367) (lf 9150485875051465343020) (lf 48930482233367) (lf 48930482233367)) (node (lf 864796144299262110) (lf 136354072559706) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181492323) (lf 8560081958509419560968) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 8781695110963702595632) (lf 3309887) (lf 3309887))) (node (node (lf 10625756967207516225552) (lf 1008922871206674484) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 99739700883462732043010058) (lf 137998104789004) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288167125515646877738) (lf 8191264172823892541452) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391851))) (node (node (node (lf 4899151881) (lf 116557561544788) (lf 4899151881) (lf 4899151881)) (node (lf 130304007577771) (lf 126456722931776) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728707) (lf 1130514568150859812) (lf 1728707) (lf 1728707)) (node (lf 893021) (lf 7674638252865355120666) (lf 893021) (lf 893021))) (node (node (lf 11879456909) (lf 954846691000483864) (lf 11879456909) (lf 11879456909)) (node (lf 12416606359) (lf 1035940072937799756) (lf 12416606359) (lf 12416606359)) (node (lf 14832853197) (lf 1071967769841221706) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 101166210383910) (lf 3293463) (lf 3293463))) (node (node (lf 101165338640520) (lf 954857687458938924) (lf 101165338640520) (lf 101165338640520)) (node (lf 5570650179) (lf 125352782151780) (lf 5570650179) (lf 5570650179)) (node (lf 128108474425509) (lf 8781587002582412951560) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195211) (lf 122058139484248) (lf 3195211) (lf 3195211))) (node (node (lf 12013887651) (lf 123153758814260) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 137998641659924) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324271) (lf 6125057704176870785044) (lf 69826438324271) (lf 69826438324271)) (lf 3473785))) (node (node (node (lf 1269899) (lf 15301640203) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 8486457146985404858440) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400518164) (lf 1130500274902138922) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14093884496544902529118) (lf 104458168549408) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013756563) (lf 1026904286380720152) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261784) (lf 123159530176596) (lf 136352328261784) (lf 136352328261784)) (node (lf 105785658228184424664121374) (lf 5534689829625983565832) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326241) (lf 8781695105466144456742) (lf 3326241) (lf 3326241))) (node (node (lf 10403094669) (lf 126455380754476) (lf 10403094669) (lf 10403094669)) (node (lf 97926681115941660810297348) (lf 138000521404464) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 7674512144379207122956) (lf 15638257831) (lf 15638257831)) (node (lf 3539285) (lf 8781587038866296668234) (lf 3539285) (lf 3539285))) (node (node (lf 1368103) (lf 864793390150582330) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464460) (lf 1130494776001740822) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974931) (lf 936849887495585812) (lf 974931) (lf 974931)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p36760 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c05780d7182a12cc623400b98ae305c6198c6518be03c406b800aa1430a6c331865b213f0cfc1708358a137324c10b8ba0a1330b841758c04a1034204600508d8cc6196c0598982a10330dc63f8c1b1916321406b827f00ee03c4005c40f0966002a839c65b03b2091a817d02f0c951bc61a081ba8c97192c63490730de231f4106820f176e33cc0229061876201b2347c4130189192e83986f10c960984132804d192232a403c82790d1e06440d881ad035233bc6098c2f189a414402a80d7015e40bc63e8211176e01a409a908ca0bb066c090504585360bc2347cc4d20e6192c1328ca90cb2418406b908101860a6c63e805721362edc84c8135197e0b8c6098ced208a048436b868f0dea06f4289851720b9427634786d70245426e840829b18fa41cc3258265042232a284cd073009a1bc40345081a0e6192c1328ca9009a1bc4331865b067e0d6417b908100d22eda839c66720e6425e0d4818aa0e7192c84582910cb641cc19f50958fce1bb2845c6650cb609c413a8081052e1d8a378c64b0cca196c05880b3016a0cfc15886f104e209d43b1c1d3048d1bc6325865b016602d419f82b11952198c06e908b06b11a6e3f386c2801705ac37686f10d261a6c3618763015e002c1df464b8c9632fa849c6f10f8e1d8a848c68f211f1bd40de508d81e2015484250338cc6196c81950798cb60cfc062834108062f660dd80af20b21bd2325c65b20f2192c654834b067e02cc159464ba0e23244325824b18d209345ec907d211742045db508981e2421e05790858d8a420e34b86db02454206170907f842231f283ec04d0cce03740fb8069004e05540c4907b835240da83cc0b520e2324432582911952092c634824d17b20a6c63e80bf009a07dc013903720da08445db907782aa01a283ac6dd0f8e1c12836c6670311418e36b87e50d55414e37b881b8fce1b3a325c81b197e0d2c654864b03f231a410582e118f9206e40d865b20a60cfa40dd06d1035414e325829b052231f4654820b03f231a240dc6591036418c05981b1035a06a46778c13185e03c4829904ea0e70d2c65f50718cb607f604081fca0df0fc41e9504581d603c48224fdb81063f6a383c69f0e0d41b632c81b1035233bc617906b8966413a834c04500d1419e3fd87bf8fda1efa832c0df056d416e32d865920b507f614b824283f307e400e81fca0c73134830c1910cb619640c98195185e304c82fc07f20b541762888ceea0b703f40be50598fca1b0282bc51120ab144c0df5053985e414403b8667096605ac0c581890de2012c04d869b07ae1d8c1df835d19a9414632c840b209f3fa4670504d836206b4825c61b0921411e14d904183a20822819c0b501c6260e1ac833e8c97199430c86110ac6411c4c190410cc61844325859d05c6199430c8611206615a4824c01f005607da823c9831315411681b8c2ea08703740365041a072168c4c5503f8c7240f6340903b8fee1aa43f4c7e90cc140e633286190c22158a81bc65b0cb240d603f817c9307199430c8611063e260c2b14b859f7e14424c1cb850c9e16247cb8989206a25042cf89830a7e18dc31f87d70d521edc2b8503599da129424c88a90906257a7cbc6351f2d40ce30d9031871e107c248502f85c232fa816c0c1067d40ae17b812f058e0bba814c63309d21202804d0090e610776319864a83b7076c0ee86248d4f18bc2d086468c8311e43be86410d4e1f82813c12f05e1409604784008b1f18dc2c7863ca04718d48064fff9ffe1cc2810c7d9203f1fb4393500f8cc2148480787eaa03b18bc34482f90c95406e3d186a70e960d1a80cc1d70059405e3548742a02b06e41a350138a3a40463bb900f8fda1e7a241c63308aa13ac08b8482a01b194434146a58e520d1c3528746a0171fdc804c7f90e49401e1698fdd8cc23f7439450058c4e19023e8c7d10c1d1de63ee87788dcf1a9c37350038f1e1e9439b50018eea1e1e3fc87869fff1fe43eb4ffd8cb60c6418d82cb04813fee3ee87289ff3009c014854c9fef13b47fac08f03153fce30c86131f653cc614a82408f431474227c7db0fba1e82222c445016e113a6dccdb904a63cc20eac1d503a60c727f8c319063a3fbe04081d3052e09027f6c0e300d13fae1b18fc09fd3020c20c836307a90c7632d831c8e771f9439d4fe78f8e1b727f2c38f0aee18927f1c0bd00593f86314855d1fbf19843d78fdd8fba1fba0ebc1d503ae18927edc41b07a93f6621180c49faf13941fe4fd58c3e12427e9c4f30a411e4e3f287929fa313942004fcf876601b27e6c62f0c953f2e20a844c9f9316ac32586630c493f1e071806c9f8b1f943b64fc3852617c27e0c08308320f3a7dfc6630cce14ca293c5270a4a19d27dec415089a02cc2884fbb974e12cc5d84fb788263eda7dcc413075e0e3a7dbc3af08993e3e33083450fd61fb43a246a38fde1a9439487eb0d461f647c74fb58c3618547d9c4ed0ce93ec626986550772171c25b8faf8cc21e1c7d6c7f90fd116f632a85c7077216f27d5c6270c7e155c7d4c7d90f5b1fb43d64fa78caa134c2e78fa584aa198438f87cb0fe13e8e2ea8fa189ca19d27cfc65509a60ee425e4f9d899e12e27cdc0fb020206227ccc43b088603127cbc63f0d023e563eb8f938ff21fda7c8c45908b600b27c7c6410c020b4231ec6270c79) (ReplayFast.packedGroup 6 0x1902227c44f0a3d44ee1058c5ca27306c424851378c6a18fa89ac5330a2144ce03f86590cb605f43338027003603dc0fb8265031d42ee85d8c6c8f131fb43c45131875a1122897c61b09de1242896c7dd0fb544ae36480aea253308482d8c06a24f416c60f47778fda1dda892c62d22470afc16951218cb628d2497c65b124e2624190892ea23f187417a511d8696307a80bc345202e1cc288dc2bf05a1446686a8cc0a22f33042068ccca22b01fc32d82450486009c05f90368d471a8c330505b834e416a889c03100662f340bf8beaa06704f409c8bde997b105c2f747f78ff21fdc81146cf8d9e1f9c3564983983616d461241658546260c005816518e2082c108821318b62e8465e910b016640ca885c04920c1260e0b282a30cc6196c14f910b13053eee7dd8b8ea223108c2f7510b853e059406081ad0be6161485e50db882e0312826c27904f631aa0b2c2a302ca42ec14f904d222241b4170910b1732085c627804f03ee009c86d510b808e442a888c2a321760a7c83d802700360b848858b9903ee443e10b8c4ea21b0a7c2f750e981ee41ea826c1650546413485d507183a207da0b2c66702ca0a7c83890e902aa43b40d48188a1db196c876507d8c5a41f2874d07102ca0a7c874910b80d202dc2f750718cce41c400d907b21de4426026818aa09b0a7c32d904ca0e3059414f865b20e2413682690ed85ee0cfa838d07120f6436e33386110c36062486bc4810239433e06085eea0e3009c0fb90ee8d27100c2f741658d26433c0c8865920b60594817907117c216d47f490a79882065460441658d26064432c865b12ca249c1058165214e433e1718c4aa14f196c493831f0c9e40dc013801b03ee2df448d907d857e436a625d0cf17ee064c5fc4be1832230dc0c981951836416c600469384260844105902f20e2312c5f08b9b21ae1a4a5f0c20b0426312c1518bc3131a04d481782e304f6015c838815520fa31445fe8be100f2072c07690a721d541f61518bc30cce055483e50eb80ae1b1c38280af0bc2080a83ed07d031d312e06390d301b6035c6258c43216630ca845c5b518812fa611880af0d361c4a388c7e50e212f0e87590bb205e002c33286190c22441c034806f01ba0ec484585870ac641c45f481f921da082c5e151078cce0114023818ea20b03740345103875e01c2880c40d081243545e88cd721ff0ebc87ec0452085435e20690d6a1d740bc85d82e321d608445c690fd22022e6a349c057205e09fc03c80af0d861a4c38981cb21fd440686a8ba70b6a241409f8baea1ff08c42da90d6a1fb196c04082970486422c13090eea1f7196487ccfe9190943ae85d902f21d608445c950f79fd23102381c7d50e0543d60788696a1e730045f28b9b21e304e409050ef841608445cb50ed84a6093462850eb80ae09fc32d90e900d202cc05a80dd01ca0cfc8458bbf18860d0483880752156093461b50e98cce006c022907b0315439e0a98068a1cb1be4357c7d50d5d435e32c8fe9174d42ee171800b217643945ff90d7032a30d285dc65b00e601dc03c8c1918d606a485d50e581ae30d286bc00b17fe435c81790df04fe1a5a871c0550245438609e81baa1bf19642068fe918e91a5e02a8696a1af03ac07890d6a1bb036c05750db85a2402418550d98ff21cc286bd07b1831435632c8fe8a1a7035c0698b92a1a318b416890210c7d433e0ca819b1829433639382d08d6f1f9c35b4fad8c1e19847d687cca07740ec34146a98d521fdc80650cb891e338a864c7e70e25431e0c980af0112431636087e50d69430e3338045008e0632837c41120dd1a8605786a10d95430636280aea0df01f432c906ea17f08ac51950bd8c3a0bc285dd037052e42e60138246a16f0a5c12350a98cb210347f48c9aa0b701fc82d4be992fe2fa44c2509392022434649c5db12092fa62ed898c8017002c845907105c2320481782e10536198c32d807919260d6419f82eb016606440d881a9180a30ec84990a9026a04dc034804717d142d67f48c24a16701247e750ab81b610243914c9385c2324a852c04700d1423604184110189002e170800b053640bc84690a5032206c40d681a9215542c685680aea15f1f5436d50ab80fa41cc84d8c93215601340348135212709fc6028c3b183e015407880d70242424c856c6db0faa1b12855d09b180a42a65d0805504fe034c61d8c1f212604f40789084a14f3f9c09050a58536198c32d89828d2f02bc36286970db604a2391c0af0d920ab434fc69f0e45428e8518c2b03462fda851c19b033e303a84fc5b51811426e03b80791835426602681f680170a6c331865b0016427a1c1c7e50dad002e005829b00fa41cc8178667016606440d881ad0352420403c828521320824170909b008a01a40368189021e0e0c01650a183da247284ccc5717fa305c6198c6501ae103c8448135026e04f45f08b97009601a2844c0552111416605790590d55424e6028cb900aa103c057508185c23202005c665053601f4839826f205e199c32c801d004e00ac83d90a1016603040c881b101360f540c483d7001606b4840400b804e41ec0e1801d0cca0a6c839826f00f20a1484c80550016428c60e8ca3193603c420784b30b6a0f0c849816aa147085c12590a3195e41dc5d350a3850a01e432c840d0b6a259411887130d26)) (q (ReplayFast.packedGroup 6 0x1c9e32d82cf8352079e148833e82af01e4117405b85ae016c39881570e2e40e40fd4157859e055c0f386270cb616242a087d90fda1c9c4f7911b14691506313913680b70b5c82d873300fe016430e866500b603cc3ed82f50d06150413947db8cca06a487682970fa70a44137473382ae0b3c16b80590e66079c02d80f305ee1f4c17081a921da313c148821118ad1f4e88a8c5116fa416c30e865b05ea317449787a918ae0874153913713fe26643ec83030fda43323d4c667051e0acc05980df206e03dc0c7473385ae1c5c0fb8731a0b6187401381d120f60bd2394c2a706911c5e333870d809e01340c74611854e2982167c15703ce189c10d821705ae016432d91370fb61f743a3805b059e03cc17b8991133213c6190834483cf0b5c02c805b03ce03cc17d89f083cf055c02d82d700b203cc17d82f70c9e196c5318a370642079a167c1e90436085c0f2805b05ae016407982f70c5a055c82d807f0c3a199432d913709e21f6c15f82cf0fba27fc4938747068a0c7c17a86830c2209cc0bf8be489e3086c31682d700b2016c0ab91370fb21fb4393905b09e11a0e32d91548c231994341415780b60b5c02c905b0cb628e44f9862d057e13c40ab864f05ae016402d80f30cb628e417b8a6513e6079c15f905b0cca1c9439487f90fba1cc43a3830f0692089c15182a7125e09c42a0c17f02b1055e32782d700b2016c079865b14720bdc53289f305f62dd40f3905b0c3a055c17a81ff057e18b430886190cca0d0c2a082d10e561f2c386821f0b12165c2b18b5e8a83193c16b805900b603cc32d8a3905ee29944f981e720b618740ab82f5057e19940f281e9125e15043fc8731061e1a0e113826f04e6037c8b145418c5a1c94278c2d3020a05620f3c2bf20fa0c2c10b901682af193c18f82e1035241f48768217041a0a4463640f3a0b618740ab90e905dd016e02982d720b601fc32c861d0d060d040f380bf032206a40d582f520e603cc02d8541167a224438b813d2252303c6008283065a1cfc3cc86c90dfa02bc27881be8e2f014c61e8c47186e0a0c196873f0f321b24057840b0c9343546204541835206ac06080bf0a8230f4623867d04a231322a0d05b035206ac06080bf027a44a4607867d182609462c285f281e70b5c0f381ab03520644341864905f20d0482d8659121223a4457890704a203cc8948c0f09e619f447a913f182503ce06889090c6a196c45982bf0c5a193c5ed8013002203cc07691230e5e06ec3a786f90fc61f4c3ea91370c1e1ea42cb85910a81094632c88e9121230f462384f30cfa23d489f8c4c83cf1a0c32482f90682014c02c82d720b601fc32c861d0c9e196c81b80eb01ee28b448488b3101623a44578907057e29545ed8bdf0e66048436e82510f8e027c869871718720d2c89982f518660a3c0f381e920e608c461b473383460684811830b0ff60c9e3f6873284a300cc15f862d00a61b5c36e87e50f8e1aac366871700c204342cd84d1226e1f643f687eb0e4e1ccc33082d106160c3c12881e7064e08c25edc05301a206548414b7ba15e1be252ac6830c920b5c51688af1016196c459890920b6193c3318bf901a229546018357042e0c7c83e4a5585ae416c5fc807f068218741a5913305ea44a45fe828f032e0c9c0f381e920e606ec600915f0df528b681b80f720b628b2324c68305ae416c30e866306b20bbc87481a922661924516d03317b622ee0a18bf88c93187416b905b05de0a44178907b004e082432d8611063e193c3318909116622bc15f830b0e621fe43eb88bb120e15fc32448bb8c5a44dc10d8c5a8d070b5c51690d711761a0c1a2821722b222ba341c65911d2196c45989090cce193c33187450e9a1fb43a7873310020c2c300868309de13cc29688f4945b016482d8c0c85af198c16b8c1d145a305452a8b8f0422307c60c82e105ca30841ab8bf7027a435a52aca2d20da2f743338047220a062a516d06d17ba0b5c09a8c1d025e2fdc6258055024e1b5c3f286ab145a2e3c6149161006e308a516c155183d0b5e8368bdd0cce196430e866305ae011c071806d00d205540a782ef14aa0ce48978c2b070a0ebc89a42d7971e28b488e8a2d0c3a0b5c5fb82ef05ee305409e890485af28b48368bdd2282453c14782d7182a052461442d78cb622cc484906d16f618741768c1905f2083410a8907115e44dc15f902105ad453e33391571832083460b818b01be453a8abc2e5183d44e63b987410d7d435e32d9156945b28b452ac65b0c360a4419f81ad227128b68368bdd0cce184430e861b184228b48b182ed1832447c10680f502a2305c02790d68d7b1c643cc86bc945b30a433386630cb6039c6138c150a66146c5168b51064229528b2c0df04ca0aca8b1c28f0571458606980610736308a8afc7c70e2e08c28aec1050311456e89687468d431a843b951598c9e196c48488b311760c8483e5157921222cc19088baa0db0414836515583b20a541235153883e14428a8d05b20951a7638c80170f321a728a7c265056d453631f914b8cc21f643f687eaa10706ec84186f8a2931cac8a3c7cb0e1930366228c0ca28b1f1c3634c45988a2fe40a48b8c988b050409f8b92981b3034622813d175d450e05990a4a283198c0a88354a27f199c33183570a5e44f61498cbc8c83189c229849d09a2) (q (ReplayFast.packedGroup 6 0x326c1de8251195216d451c8a25046a08cc1e08679095e12d40e781cd0b9e3eb21dec283060a004c00a816f077a08d2324c0c1017e17bc88c904b001630f48bb904b1322002c88c82290cc6196c6268c15186e0d5c182864913fd45de88c8c4d00a608a48259119001626448ac8c3d22ee30dc324c5b50c9145ee32c9154865f1b1c3e3873d065d45de84d82d722ee30da8bcd0f5180145de0c8830522ee1c4c3f386c3202e02ba8bbc2a7046545d611a801102d14466331904b018202fc2f7800b06ae264411486590cb644641538a69149e2804530822b1922306c641867d02ce322c0d78c0122d304f45ed5119a096264406080bf0bde002c8ac866306ae08a40c880532232426c32d872314d2280453085dd18b6333288cc343199a45a42069118a2d30d0c1148c212096264484d819100a602bc36291690faa301c36d9173827a1cca8b8ccc7035e301a8b7c6c1015d45b61a18305124545a61728caca2b3455c13e8c82a097030405f85ef209544fe32c840b2169435e2bd8ca6a0e30c1451150519fd23302825d04b035a4144835d06b05120a2c639506b98fa0a1c6665051a1ae412c0d69071017e02e432d913f18fa333467790511922091c0e9820d18d141461148c2f00ee06440299051015e1b0c3f386ed0cb20c14835816ca27f435c82581ad20e208a432c913f18f2331c615915919160c148b4916b881a45528b4d1591916072c1148c2b00ee06440298659015e1b0c3f38713046a457e2da9154a2b302fc05c865b048e31960e9820d18c944fe82581ad0cb2198c8af8357227e45a48ac916d186a31cc63a8c6d0cfa45aa8b6c0bf04221d8e1068762a2d70d0c2598a52a2d308a48b3513fa2be08a489f91679832084460e515f845219648af805b1832459c7f48982a2cf08a48b0c927041a305a8afc40f21ae06440298077015e44fc8ac86c70f8e1e5c36087e50d6a412c0d680bf0172196c8b0867d22be12cc6428243189e092445d8bd0a2c301dc05f80b90cb6320c1218c4f049222ec5e6515f832214028acc0c1017e02e432c865b076e0f54015824721f544fe20790d70322014c03b80af0d8e1f1c39e86c30fce1d7c376904b035a19647f4912f80ee103c0c890f9198212cc889c5b5213a0f1287cc67d060a0cba866c6590cb6433461e50f78b6a289286bd04b035a41c411480bf0cb2196c06880d30192035460a8c3d188e313461c8bbf1886313c8378c37219b310418285b509662892825d07120954276009816aa0e318740d89033835e0bd280bc659081a43da5f7c5b519051f3e3f687cf0c1d2f8e0608bdf817e17ba532c0f100ee3f1252ac05300c2427435548bb8062021a38bcc91124e31a2114c191018202fc05c86590cb606a486b9017045229946398c35226e44fc6359115048e092401583d518ea01ec38b834318da41c462787c7178a1aec0434717827a44dc53281bb17b61bec52a87c717c61aec0bf8087178908a606080bf13222fbc378912f04511bc632c807900f643e2114c991035206440298229190630dc06887170de202ba38bc991018202fc145825119211bc680b8991186e04f48194229a02e06a482d819100a61bc411488bb027a30f45ef8283006202bc36087e50d6a021c124824f0e2e30ca114c6f1202e06a40c880530452000c8898121050642c2378c0c90de108a602c8229219a06a411491570322014c81980aea2af0a0c13c8c96845306a40c880c1017e014c11486f1206602bc81cc283050a09446665033a02e064402990330d892f7e5df817f17bd1bc60b1805b018202fc06880d518862efc8379039188108a64c8816300b6064402980850192455c1248229049e02bc36087e50dea1bc438bc1d10e2e07da8abc0c9202e064402980870d7240ce3ea86db024d2fbe4c89017035606a40c880b3017e014c6638c471916034409e80790506455c05786c10d8a1f943ea86b50dea1b6c819812106820d0c00180ed19462fbc159817f0492021c5ea5157835619648a7d14f22ab3fa466d514f818202fc206825119dd45062da8cdaa27f435c0b1805b018202fc86a8c750b6a17bc63e5137806200cc5e2817f17c544ce0298037073a0182897c40f0bde4142874c28b192140e62da9038a02f416c0d58c0f202e06a460390d717fe2644600828317f203440c8805300f202bc36387c70e7a448c609867d065a0d0c8748c02a247030405f8250a1db146421950e9832202cc05f867d065a0d0415c50d78352416c30e81ff05e9433606890d3187141ce2079050a0e31b740c8906d80a604f409350398bde3132819c19121c1408605980bf0571405e32c840b1fd23022378c191016602fc332827318661bc41594fc582d21ccc65bd0af0ddd1a6e00b80af0d361a4238cc7990e31315e0a48cb68ec7196c62b8c7f01021d8a62dcc5b185d249e0e9892698b70c1464846f3833a01dc37947538faa1d4a628c1d304e1313e03e865b04ba090a614c2930bdd1bce19481690e7e1e643794c23a18a02ba5fec1d303ed2fde36180ae96fb02bc5be842c97bb02bc2198b7d9f8a1b02532c0d11869295607780ed1832416c5ff4a3798fe0c1464b499181021a0a493c65b0102096c12248bb827222ea483c34b05e923d6170835691d3013c83848af80a6032404380610fb71abc35c473381e20482398c305045d) (ReplayFast.packedGroup 6 0x45e68c2828b033a06cc03b8053015e1b143ea86db22f22644644c48f180203c40918141191145e68c281b322f2462c0d9819d051601dc02980af0d8a1f5436d918d18ef014c2478bff01e2048c0a08c76a31b0a2c02980af0d8a1f5436d848f042232860298ca118060504093518b810206cc0b39189851a461e33386590cc6107c28880c501ce14ca8bcc28b00ee06742479178a30b06cc8be831f0c3a324404086832303123c17a4717992202043418c7d041a1c5a8bec42322fa45fe14e85eea2fb108c119822922bf31ac1088c7e989f09f41438c6c8467108c61441b38cb23fa40d9823301a2311a11ac28d189d08ce0d98cdb046a331c8af823318f1457e0d9917d1973059c32d829119720cfa8a0c193188d08d68a081b319de103403b8053033a0a2c05786c30fce1bb438982351322322c2da830522e908d68a081b319de103403b819d00a60a2c05786c30fce1c4c63c915f191616d418281cb0469457e0d98c79228233bc2068077033a014c14580af22be45f61088ca2a2bf020436087e50d6a06cc03b865b051a313c1218bd51177092445d50f9a17631c241ac0831069333606f8400906b104407380c4895f40bc66641b38cb23fa40d9432f8062022a0d9c4b3036645fc8a084b319c212bc64281b304ee41cc0cf807700a60cbc63280ae865f19f4182819f065d12be0d984b322f906ce8af914109663384839819f00ee059c02984af190a0a148c088351982319405786c50d8e1f543e386db0e7a06cc87c4c6581a2310241acc850cb60c1433e8835018a039c63251818826457a8b6c0b7057112be25984aea2bf4504259915f22fa32148b6917f99820a6c14890cca2fb02ec341828d2199457e2598cd701aa45046709073033e01dc02984af190a0a1405786c50d8e1f543e386db0e7a43e48af8cc103670bac0d99171a2e6310287cc1670cb631d487c8cc122e20cfa87cc285033e43e2257c65b010212ba8b8c211195e0d2c64d516d8966457e67083050cfa196c51e44af8d06091c63a81d3095d45068a0904b05260a74651821118f132e61a58cb897bb196c3418bdca283412c25986591fd245028a7c0d301922f2a8a0c29d0526433664d9099842231d2840c76d085d412e21085ee98cb326c642831f0cc6199432d80e118820d5c61fcbd104e209348b646798cca196c0408243048e03140e9867882cb092c0b24bdd848e319463c469d883a17ba33cc0e104e912be1068c5e84a3105c114c2990bdd059e05f80c10452059c06480d504a22ef4613906f0bde2f72128c16701a2412c12882e1187509460b380d101922efc06a8c4320de3104128835d187d09460b380d101922efc06a8c4320de31048258991186e2f8c62685b501a630e404f8229213630f48668305188e06bc5fc80f104a230cc0e88265213109460298035038e1a7411a4167a096030405f865902ce3fa41288bdc82cf059c114904b1322426c0c880c1017e014c32c865b210206c40d7903917c63fa433c91410dda1f9c36180af21d2445c1828a29144a12bc2ee8c4ca28305ac0b680f1060a301a33cc0bf0182412c0d890390452264484d819100a608bc33c80aea103412c4c8914117c602fc0609039205e0a14840514197c6412c8a781670452264484d819100a602bc8a082e1035a40bc114904b1322426c0c88053015e1b0c3f3875f02ce19648af8fe922e2004c07883c5181145c661d82292096264484d819100a602bc36287d50db645f28afd04b132232028a0c6c30fce1d7c376909b032219640b6816b0026448c1828ccd1fd20f1466051238d8e1f1c3cb8c83186e322c648867d09fe145c64446cb8cfa4502195c6cb015d06ce60784b31811059e8258191018202fc32c81b3036206bc81c8167213e3fa41289117060a43a4257832aa1d3304c2068c08895f014c257509f932209441175039a072264464182510c91059e0d981af0452412c4c8909b0322030405f80530cb202bc36187e70dda1c4c7f482510cf2059c0b4801101e208d484f8c1282cf06cc33c86c50faa1b6c0d884ef0322059c1829171187919e636287d50db6412c4c88679186d0cae80b8c4c845f43ec2068c90839b19248bf41b38452412c4c8909b0322014c8c0914f039a06cc117902f050a02bc36287d50db60cac6079173188d0cae8258991230208a40e681b3045e40bc142914f2136064432c84b31fd23104604813d211108be891904a839b412c8a78991230208a484d819100a619640d69183060a0a0c05786c30fce1bb43898be302d200441178235049207348af8cee839b08a482589912136064402980af0d8e1f1c39e81cd016602fc259904f0cfa43a4195514f818202fc32c85ef20e6453a827c659209d460e32c8cc71fd212cc6605181a1f612cc645517f99060a146665171a2ee45c28bed1771809140633e8500a2ef014c09e8122a23302cc05f82b6a1d30d041594bdda09626441148b7f80b629964c18c2e878b16d41e246798452412c4c88c1b0322014c0d791731801192614190e8896b199c0c544af827a29921dec51917b908ce1708cb8839f1abc3b841cda096030405f8649039a325c128800a839b192406080bf039a42a42f78ca8839b412c4c8864918fe0a0c1148c1d060a2dfc84d8191018202fc02986590c9e196c05786c30fce1bb4389875f1fd2)))) (q (q (ReplayFast.packedGroup 6 0x40e405786c50faa1b6c183917f170212bc6638fe9230e2efe5f78cc097030a3c4c881b302ce196432d83c307b619de182882d230d0f6e0298c888787196432d8c8b19de3fa418290f719b50c1e03b805306be001c1479039015e1b0c3f3875f132206cc32c864f0cb60f0c1ed8b81190612bc7f4830719810f6e36387c70f2e13bc00389910366196432d8bbf0cfa28a427f83050a3230da1e1c35f2322001a1afc00713220d7c18f82e123460bac210902f06c301dc0298c81050a02bc36287d50db63014399813d18750d7e1af841f0d950d7e0038991084207340d9807700a61964327865b015e1b0c3f3875f17aa2e0464184af1fd2107c6608cc7060f16d46748a25167a0f0c1af8361060e19dc1ed83dd1f592f5600389910842073403b8053015e1b1c3e387970366196432d90bd0a022f541828a2697ab107c64546cb833a067c663400782ce187432d800705220cfc1a582f10d96100c5ea8c29052240bc839840d219620d42478cda97ab100c2128b8517a91b2e00381b318ae1b2c614902f0cb60a440b3833f069619646598fe901ce32bc062808110d616d464046cb98ae001c0b381b30cce19643318425170a14bc3658c3518f232e628c8b248d971b2c148831f1972444e2f784ae997345040b382910cb60cfc1a09113197145060b382910cb60cfc1a58c3aa22701dc0298289015e1b043f2876d0dea14640e0805f21d9315e00381670522196c19f834b18ae064c61d4c578842001c817865b0522059c19f834b18e2059c00382910cb60cfc1a5834100ee014c14480af0d821f9461d86f518ae06ea365c19f2281001e32c86cb000e100c61491a8800f001c3658cc300ee014c8898cc7187a10540c98c2920d602bc362848f0faa301c36d91b0a227001c3658cc301ce06cc03b816700a619640cf9155185241ac25780af0d861f9c376875f1fd233045f780c5051a444c6414bef8cb202045f7886aa2ab001c36590718826330a365c61d0d96460432c907120e645ac6775071880630a2365d18b0d9522ee0a481bc8d97067403b8053000e22ec614906b015e1b1c3e387970366196432d8fe920e245541828a250d9628a28aac16722aa338c64580e71f8945560ce909d83661402838c19d00ee014c05786c30fce1bb40d9909c9177067400381b300ee014c32c865b017a030c210906b015e1b043f286b50826338c673867d14520c1464391931176090a38bc7e70ebd001e003842502ce199c32c86630e2e44d27e2c081051a0312622c08307a51c5e20f8007836601dc0298659000e2f5438b8cc7033e3fa46608c2920d612bc05786c30fce1bb43af8c4519d12f5632c8407080a455238bc007185241ac03b819d00a602bc36187e70dda06740d980771f8a41c432c8fe90d861f9c3af81b300ee1c5c5ea8bdd8cfa2d020b7c0df0189001e0d9807700a6196432780bd0186100c5ee8cc71702067c7f48421198241ac25780af0d821b0c3f287e70d6a1bb4389875f19d2001c009801506be0d840b7919919060c1c2da8b3d04620f0c33b85cf07b63eb28ccc65b046a090c5e6824907be022a674c3c5077e320c1ef823517992f5666d8c8b077e08d41ef8bd497bb014c0d98421080601dc0ce906b015e42f436387c70f2e2f741d0819d080614046744bdd9f8a2f7285ec6c30fce1bb40ce81b300ee427638b9071860a05b25eec6591fd21b1c3e387970d861f9c3af81b30cb62f7438b8305070a281a5eec19d0806030c05e81b300ee14045ee8cdb078a322a7e2c6c30fce1bb40ce8c45836601dc84e4bbf884a198c333852f0366196432d8cef189a1c5c28c90708367059c0d98fc5188a031c06880d30192035461e8c39177e0a4403e8c43217710540624c45836642ec85e8c450536444400550bda17619640d98167233a14440b186671f7e039c8d59196a17706cc0b191a70bb246948d79199091e312c85e90bb2366084485451b380ee014c05786c50faa1b6c1088c39180646c60789176a35f46940d98167233a058c3338b85052246b607380c5235701f40c551a5a34e17647e28659234a46a67f49116a34f46747e284af221a31160d98fc5233a19640b385110a2601646628c3d091e31140c98c0701e245dc84886d6a34b41ac8d24b858cb22e128d2c1b31f8a01dc029848f180e3314078819b0282421a8d1c1630326312c1758c3ca343037c8cb519f8cb20f5604183d4a33b107c0d9519b988245a4604519984fe0a246364fc58366059c30e831f1f8a031c06880d3019230e45df807d083e46048cbc28f0189465661b8235177d464e5e98235190d3f1632c8fe91f8946368bf904ea2f30e5c2165171810619641e98665051e20d406280df1fa13f168bc8305033a06cc03b805322e2123c6048cd901e205047e25171a2f245c4182865b077628d28bac34313fd45c68bc8283033a06cc03b8053015e1b0c36287e70faa1bb438986db231a45d42479171181146368bc828300ee067402980af0d8a1f5436d81b3083e464c8bf918ca327014c8c780f1024605046765191851e17ba8c6d18d0365435e2f48211042a435a8c7c48f182543d60ce807721e9463618f918b8c3a46028c4c0b701860ada8bac3050506067403b85b522e9461620a842319cd45e632c8fe90366059c8be918522f2103411780810d06437c10891891935) (ReplayFast.packedGroup 6 0x28a4835822f000e016c0b380530cb2196c364807f20b605f432580eb01ee0a346028c010b6a30245f680330272336409286d70fca1b340868473199d300682d8c85180206845bf4c0598262fd40d080330272301467686d70fca1b34086847319a92dfe32c865b00fe059c0be80f701d6416c003805b00a601ec20685b517ca300409c81210dba1f1c36380af01a230da364c007183245842f3464b8cce196432d864a8bcf001c5bf422f9452001c2f386c900ba08bc4c88649018628a44c8898320b6196432d80bd02ce05f40758403180e20d44168c0b190e01e434b4c07816e030c003805b05720d045de8c070b6a466a603cc1322d231325decc0122d230da4c1c00700b6059c6138c2f106a260a117c0070bce1b2402e80c3017a28a40b386590cb641ac5de905b02fa009c07580f7048e3fa4117841310592ef62098c268d93030c05e800700b6059c32c865b082a461420d8c2719ae05f42da8027048e321a2f3c0c3017a28a400381670cb2196c20f805d180e26443248bbd20b605f401380f7041215b44c88649000e017406a840300b6014c2bf8387185201e405786c10d921f943cc86ab0f92315c2da917b0cfa179a62bc0d500a6304c5fa8cf3006604e41d18060985332446458c8f0cfa0e8c5554c07800e107c02e8a2920d6035406180bd02ce196432d8bbd20b605f401380eb01ee091c7f4822f8806001c02d8053045e01e405786c50faa1b6c60285b5181243c45f64c0580a6304c5eed0f117e908be20180c3017a014c02c822f00f602bc85690f2977b035420180c3017a001c02d80530cb2196c6178fe9130630944938235048601ec60b8bbd049202bc01a83df218a022a5ead05b223d2f4e0d08c1318122efe2da8c0094530a4c8254a07850e31aa325c07f02fa03dc32580c4905b034406a8c428c97037c0c743c3800e059c32c865b1842320c0d9c07f036508be00381670cb2196c6128c85036742e40be405d83420694607905b1855001e0b386590366001c06380d301aa08bc325914f193e01f48378c650ec640bc0058c6d08260f0c63f85b500ba08545148a8a8ec70a7c86d464b845e001c0689140845f001c06980d1187206cc003822f0c9603540b38a07051e41c45df464b8ec60c140b381b3000e034c06480d5045e192c0638a070cb619644168413232d281e5038c730ec608bc25781b3000e034c06480d50c962f348378cc10b6a196402e821515160eb46654a078ec606cc00380d10cb2196c1828a251fd2422c3b18305045e31f40d9800701a6032406a822f0c96196432d805d042a281c1d68cf28ec7001c06980d11872001c06480d12329192e32c865b193e330c6739193060a28942da8762845f001c06a80d3018e059c11784171852192c8a78c9700fa0c14062829d18da001c06981b30cb2196c02e8215140e28a61d68ca6845f001c06a80c901a6031c0b38c9f17a60a4c03e81cd88420312003c007039a08bc602902f001619e4349c21121bd08be0e6800703661964331865b045e2f5433c8693060a289451485dd06ae31345c0c34313f51a4e0e68bd50cb246a2341c29d0d2519de8c08ca2845f0734003861d0cee41cc33c8875081a08bc0408683230245ea43acc9101021a0c83f47639fd2335a33cd0a9195119de0e6867721f6102c8be8c8a8cef100c114464b993e31fc14c867882db01dc0b643db87ae11221e1c2970cf107360038c05039a002c1e1821121f10f0e0038c05039a002c3258c6d078631fc14b8762878719647f48c9b036621d20e6cc05036601dc02986590cb6301c4c881cd1702067405786c50faa1b6c33b8bdd144e0f0c18283da8cef3014603899103662e040b18676980f0d7c6038c57042231ca62bcc0520d601dc02980af0d8a1f5436d8c070366315c5ee821118ee31e262bcc0520fe301a5c0c659095e320c7f48b808cef316c33b4bdd8cb22f72603c007180a01dc0298c971952067414580af0d8a1f5436d8c57180e328a62bc48f1941301e0ce807700a60a2c05786c70f8e1e5c84e4c0597aa10848864bd597aa2f6e210917e86bf06740cd835e97ab10840038bd521ae31ca5eacbdb180a10842f7829917a93016003842122fe435c6364bdb860a19da5eac21118d52e0666088758b6a2ce233bc1b30cb2196c51343618cb22d0459c85db16650c1e826828118d9001e0d981670cb2001c4c8828f060e100c1b0909f0bde41cc33b84af081a2e0407380c510ea17744354677a0e606cc0b386590cb619dc1e14b818cb2338c66b91710a210d862018409080a4632183c00706c20c1c003828f132201dc0b1816700a6199c32d8b81067e0d041758c050bde40bc5ed8285015e1b143ea86db235a2f525edcc37180204f40788bda980b01dc0298c05180e0a1405786c50faa1b6c2098bd580a6310c8b98c0a97030c1c003828f132206cc03b816700a6315c2f79039015e1b143ea86db177e2e045ea8c80977f330c25780e7106a2efc0624bd58cb2196c1828c3b105a2f52640c6591922320c643867d01ce21d40624c57883e10846028c0720e20f0c61dc6590cb60c1433e8a28980f10842098ce6980b104c6434bd5818a039c6734307800e0c1c1b0c19d23450d7e365848f180d0c1e1838007051e0bac170831f06be26441b09112860f0d7c003828f036601dc0b380530cb2)) (q (ReplayFast.packedGroup 6 0x2e7c61c8ca301ba12cc06284170a5e327c28c8a4914460c84594472797c601743938c85060a001c5d38c9b0cce1964331835718820d0c41680dd008a21d421189278a2214cc45cc3af00d921d632c865b13f6280c333866319b613cc29689fc905b321464d86650cb630fa393c66300ba0d5c62786cb096a1c9c182882d0d92001c32c865b1726434c1a189ff13f60eec87a848f171920b602e84b5000e1b245cf4727800e1b245cd46d38d8e02ba365c66300ba0d5c36284b50d93011430e868305ea054c88246c5800e196432d8b9b173e2e4c7dd830517011a4e20290dc8d07187417645e7880a02bc06d80d9187112c633186670a5e196463f8c371916321c1a184b30a3229221afc0ef02d1017630e805d05e908d60038667176e3eec5d88c3b173608d40c5405d82660172119c4b3187612c202ec61d05ea08cc0038b8f0cb60174040828d048e0d7c60f42338bce196c02e8081051a091c00e800704662e8c25780e3018a461c349918306c108ce03b85e70cb60174040828d0486092411a8927033a1a3c34182328d27038c1c3806c8467001c1198ba68d1f039c347468380ba020432d828d048e007407180c5070a01b2119c007176e10345cc805704650d7e071835e8cf7039c85d45e780ba108414685ee86bf00748734233800e2e645d68b9717120a1c01d83df019e059e611808a80bb059c02e835f0c9501762f38c21046601722f3c2330d9512b60038ba32306179c1e9c3af218601b20b3c61d02ce0bd2181c67b060612b20b3c16714520f4c32545e7998e30f433386590cc614bc6618519164512c667786670cc6179a1e9c4b101c6199c86183d28bcf14bc2f38ce68c97299416b46498b6a28d22f3c6590cb60c1461d8a230a323132258c0070cb2196c5d18ba7176e0c142da8a25091e3eea117c007172603645d64167990a28a4648840d18d6015c0038b9b01c6306c0b3909b0cce30dc11780af01962f1c02283d383120c1e0a78068845f123c648840d191612cc891422d808a44120b3c16705060a046394167940e320a079c2930571002e28c84fc800f196c0b3822f01e60c1c14d833f06820bac003800b189608b420d864a8017001c183800b045d001e117830702ce196c14d82e1067e198c1ac83d3045e0c1c0b3865b05360bac19f83411322192c003822d084640ba1e9c22f060e0bac4c880f3214622fc2f343078cb23fa411781670cb2196c258807f02fa009c85b84b120b608bc1838007205d016e3e386d2800f03cc003805b17c216d48534307845e059c32d829f067e0d04888822d8cb2196c03f816702fa03ac82d80f3045a45a40d18c46845b2fe40cc8c0e80171b2400540f3a1aa08bc003805b02ce196432d830713220a6c19f834105d603cc4168c650c9201fc0be83d301d644f45de85b5205d03ce117830705360bac17089910d06196432d869300fe059c0be80eb045e0cfc1a0800700b6016451680f3177a08b445a4693a096179a341c22f060e059c32d829b05c20cfc331868306b2196432d807f02ce05f4075822f05360bac19f83411322014c3258a2d177a02dc201807920f202bc5bf8bf88d0708bc18382e1000e307a183c22f0c3a0c1c324905b07a61c9c1a582f08c9303440038c14860f08bc0b386590c3a196c3248277067e0d04341807f20b605f4178802701d60d2c123830717791a0e32d822f02ce09dc19f8007183209ec88e8c1c8c9308bc0b386590cb612c403f817d004e42dc3418649045e001c02d86c5205e1a4c36b46c58d06100c886822e8d07001c02d8649045e12c43418297053e1b5c817915f0b6a4262341c6590cb601fc0b3817d01d6009c82d822f00a60cfc1238341145a2ef403c80af0d821b143f287d50dea1b6c0dd812117f112c62588649845e001c0b3861d0cb60a4419f834b224e0bc2117c6590c92414400386492252308432c865b00fe059c0be80f717d604e4075822f07a6016c03d887518e6264464183c30b6a12bc34188b90346331c45fc42322fd22e60298b7f015d21d611786490422325a324c6591fd21922364c41d22fd1926003805b0d9221d44c885e720b62f4c36488751322179c32c865b00fe059c0be80f701d608bc1e9905b000e016c36b864900a6016433188b9209e30245f68c85027201e45bf80af0bba0d5c80b834302b222fa5bfc053210922e636488751322179c32c865b00fe059c0be80f701d608bc1e9905b000e016c36b864900a60164331807b13062dfc057840d07762fd409c8357189a05641a188b896ff001c02d89911306014c36287d50db62dfc2da8bbe96ff1b143ea86db00a62f7243ac22f0962416c43a81a1032e2fe243ac22f219a1b24835822f09622dfc1138bc50cf2103443a4bc5a22a092403d86590cb601fc0b3817d01ee03ac1e9905b00a602bc36086c50fca1f5435a86db17ce084489b8087178a09848874be780a6300c8788be696ff196432d807f02ce05f407b80eb20b62dfc6024be5868606ea5dfd0f117c9260e5df8c128daf326c63f85b519511b26210917f045e2f54258c00722cd12b625884ad1f590f4e06880d318710f0e8ab915918fd08be003805b0cb228a411784af078616d482843c3845e0f0c1468c82845f28a40b386670cb2199411786c913220a3c32589830bce109404183d3199a465a364c6591fd2) (q (ReplayFast.packedGroup 6 0xc0c25a813509fe068402a910700fe199c32c865b02fa063c07580dd00da0944057812284a3100c062829d075e0942057c6dd0f8e0ebc36380ae89ff01ec00a89910786198c1ab800b20b62fe460183430b6213fc5ed90e88b63264441b8bdb13050c0e82d8007173e434c5c68b9303420d0c1818b8b01da04dc003905b171a01548414303800e2e6c5cf8b790cb2193c332865b02fe03dc5c48271206e0934497892b035624cc49185b10b6e0c0c5d845e781ae01ec349851b21221b02057c07b0bce02bc64f80d7188513fe82d8bf91806065c06b834317b112d68838667220a063a090c0f702aa450c81b405d81da04dc0904015846a005402e44b181c601a414783d2802b002c82d861d002a0bba257c27301be0ae200ac235051e0054071910700d20f4e17b82b8802b08d414789910016001c5d38b9b17b62edc00a80e7045e2ec433e82b90b6a1034141800720b62e3402a8b93032e01ec17b83d3121202bc09b80cb171605fc5c4422f80fe06ac33d4015800e26445cd85b5081a0a0c82d8b8d00aa2e4c0cb807b051e2eb411780af0d861f9c389875f07a61ea41248231002a071c1e08b9707be45945c443d38d8e1f1c39e8283000e2e4c0cb807f06820cb433e8bb10356461a16bc007174108d65ea800a846707b47d5400b801626441198bdb0c9508ce11980071746199c25a80450d9232b2119c663046a0d5c00589910cb608cc64d8c41190a0d0c34142338cc608d41ab800b05ae08cc07283d2895b04ac0814251880a10346734233801608d4331835705ae264412890c30466199c30e84ad00d2123c30882ee895b199c32c8663016602dc89a4233896208cc1828ca3188e0d0c36542d79322001c5cf86c5117e1b5a11ac23500160176003805d174508d611a8007174e01740054235801608d416b805d81c60a3c02e42d7800e2edc00389910c9108d611a800b051e444211ac00b1322001c11a8ba31982320c0718bdb095e16d425642a1815e1b1c3e3879709f908d6005828f04a208d4071805d8572038c14789910cc619941aa805d054209cc15b42a181c60bdc834425197b6002a02ec04905ee3fb2005d18b00ba002c610866306ae30646278c1d182a035c612807b032e015c615913f015e1b043f286f5068609440038b8f01ca082c1098c17216630b2128cc2b182a035c0038b8f184a0b5c33386590cc61994613852f0a3229240e083b9026a290411683fc801713fc02e8cc100ee30f40c9800b222e09443768cad192e30f406b8c7300ae09ec05786c30fce1c4c257800717460a8407283b30db601b464180190ced1bb664b8c730426332a36dc27b000e2e8c33381cb0b6a08c4125824d18ba2f3402486c9a20a18460aa81888543325c61e8c73095e198c1ab865b05420204308824703a644ea308c0bf01862e12150c0d700ae09ec05786c30fce1c4c64181cb0b6a18441184251895e33040038ba3198e12cc5f78251054219dc25786190b0e0d8233bc0e50cca196c1d990b300da0074022827504890a860038ba31982331c259825101ca10942578bef187a064c03b8c9701ae31cc02b827b222e02bc36387c70e7a1b0c3f3875f0dda320c150912f20e20312128ccc7187a199c32c8663198614bc65c400b992e31cc0038ba30016094407283af0ced19e6024806c8cef001c5d1820b00da012462e425188462f7c5c2400b998e12cc00582511906001c5d180e5192e1964332865b144e2ce4115896704de084c8598cca801730f40c98077192e035c02b827b198e102c05786c70f8e1e5c259800b1985192632d8b9b060a192227fc72700ba313c30e867709fe31d464d8c4100ae0d0c06b882d2066336a27fc6770c3a40cc331805d06ae1c9c00386c9173e31b461c86791952328c02b84fe8d97196432d89fb13fe12cc2da8cee8cef01743938c4f033a01dc00386590cee2e9c63a8c9b19c2310402b834301ae1b2c4168cdb096a021436d851120aa1bec3e386c7220202ba416cc41033a01dc83980af0d821f9437a81bf0a2e3362365cc9b18820d0c33183570cb63214341c305140119de331805d0e4e001c33386590cee1a0c36484b50d9630d45c9804501ba249c040865b0186090c130820b18651b2e627819d00ee19641a180d70d9631f486f841f0a22415437d87c70d8e02bc02a848f17fd1b2e06b8343033a01dc32c80570d96103405786c10fca1bd482b86db80ae020432d80c3082a090c12482612156082c63146cb80ae035c1a1819d0cb21b2c28890550df21f5436d918f01e204a2365c0810cb6030c1218261041631a2364c66300ba0d5c39384b50d92001c32c8bb717263eec5d883430cfa294a341c66306ae313c00386670cb22e7c6368c390cf232a402b84ff19461a0c02280dd083e249a341cbcb019643d42478c0289ff313c0ce80770cb21874259867d0d06294c17a815311de06e40db84ff015e45143cb46778cc601741ab8727054219dc36586d7096a01f406e841f01891b5e003865b176e2e6c5c985b5060a45d233bc61d0cb61b5c51b8ca9147219f433b47278e4e196c14c8081048e074c02e882d18ea326c1058c5e905b01743938299219e199404082990cb6090c12381d304ea001c4168423018a037443a8b9e905b198c1ab882d10ea03740e64875800e43bc5cc482d800e199c32c86630cb6) (ReplayFast.packedGroup 6 0x317662e835898bf3e4c33f4c5d8cf614ca62dc5370aad315e3448674989f138c2404c4d8b46191a625cc250901311e22b8480988703842254c418d120bf47e64c3f86c60e3a61ec78f0f8130ee16a860b0ab530e6070809a986f1df43754c3589e6133c28f4c338b8a2f72617c7770f5a15543048476985b0c841864c2b89be02640bd818c985311542424c278db61dcc2df4c258c3e158a611c4e309111cd639a8ffb2249308609782ee983f0c7c18c4c1989c2306260ec79f0a39306e0978490983305ec2624c1789e612ea60ac77908f1304e31a9004981f0a5c19f4c0b89be18c427f4c098372148a603c11b090d30162a385450059300e212851c9803125423c8105031d2ffe0bd8bf988ba13125e5c4d117952fd63b986da97df19842fd900497db1fa415f90d9061d2fae8a5863c97cf1d943c64be1857e0c3a5efc1d304812f7603d807917992f568a5900497a71e2c8969004979b14e42df4bcb88a612f25e2c07b081a1d725e1c01b03ed2efe26f84c8932306ec4c88086977b3f446224bb7809e07ea5dac27d06860ca25d8c4e7031d2ebe286845d098514c62ea83fe8a5714c4336852a975b06848714ba788ba136c28184c297470adc06184489743039c15b4b9f89d619d25cdc2df17330d9c5cbc3650c492e4e209838e971f04745c6c4eb03152e2e22a84808fe309a43f84b89808a099404d84ed03112e1622984b69703039c15c4b7f880e1d725bdc1ad01892de603087db8fb60222532c0e314a7011c83b4a4994460cfa520c4cf0d3128de14982b2945b0a4c15b4a29850a4302511c2c50639281e1a582910571280e19a80c48cf70a440d8867a93ff06c449949fd88aa40a23b1c1ad0ec527ee0de808913231adc37b498389b21982499c29f1fb124be36886b892570afc18449278d964024184492387ca0222477c1451b7922fe0728fce9173146c0de48af84d619d236bd0af0dad21d628b81bd106f2dec871482d8eba423a3fcc75d21011fd6239810c83ab07540fb4727a1c632dc0b545e58e4e17923f9c473148d1fc61fa809a8fdf3f7c2ad47ed87061b5a3f5c0fb0c491f9e85790e28fcb19843a683468fbb418c36b47d58d560e0c87147d18dd61e1428e47cd8e0a3f9c09447cba15e04a20b3c07502cd1f26328903a8f8f0a2487547c38196431a398c0790e611ef606a91788f77101c87643c580f60f12280c40f0a011ede03a88ae8f630a8c5e147af8ca23e5a3d4c65b1fe101760ca805c8f4b038c83447a3832a45da197c075065d1e6e32b907c80c3014c03045c18ca617022dfc6530b7d16ee32985ba8b73194c2dc44bb8caa12ea25bc655096d156631485588ab718a42ad416980ee05a2045c075011508c603c823082d701dc0b5408780ea021a1e0c07b0781080e02b820282530154094412580aa0492093c055024d0efe03d83be811301d404442d58c5a0b52169c62d05a50b6631682d888f718ac23d447f8c5611fa23ec62b08f911e6315847885a318b4168463f8c4e18fa33fc6510cfd0c2632b8308897b195425e44b98caa12e23ccc6551f390c3e32b830e861b195c186430b8cae0c2a321c6270c8511de31584768d03194434046858ca21a122aec6290ab9155631485548aaf18a42ab47978fba1f42372c7dd0dc91e3e3ee87ae8dbb1fb436e47678fda1d9a38ec7ed0e391a563ea86948da31f54368475d8fca45ba3a7c7e50eb91d363a7874c8e731d3c39c472f8e9e1cba390c74f0e411c3e3a7870e8dd31d3c37447858f4a1e8a3c1c7a50f1d1df63d2877c8ed71e943b5475b8f4a1d6a3b9c7cb0f851da63e587ba8ecb1f2c3b4475f8f961ec2307c7f90c1d1d5e3fc87bc8ea31fe43db47418e821e6a39fc7410f091cf63a087728e671d043ab47278f321f2238fc7c70f2d1c4e3e387828df71f1c37d46918fce1a42376c7e70ea119863fa86608dd71fcc33046dd8fd6198236dc7f10cc11a663f786608c1f1f3430740178d32005a34ac695002d1a4634880168daf03c402a905c86bf064c1af46cb8c5a446a364c0811e611b1e0728fb6879f020c1e7409b80fa026a2b2c6310ac90f4604183d0848f0204123423f810208fa120c0810481090e0408242848b020412243198cb60c62323c62f0c8d131632c84c4898f196426344c98cb21322261c6590985158e31885628ad718c42b545678c62159a2b4c6310ad112263198488890b18cc24244818c661202243c633090d1936317864c8637196c18d43178cb60c5a265c65909951b160248fc68d87039485946c1800e2eda349c007175d1a0e0038bac8cef001c5cf464f800e2e6a325c007172d19260038b928c23001c5c645b7800e2e3a2d8c007176913fe2e8867486bf01dc1af44b58e560f0e3e5871e860f1a2c7d143038baa0fda0cec19d00ae1cca128c51108ba132211ac7990e7d05f63a08764824701247f64121808e0c1a00ac7e50dd5002e005905b002a187417740af80ea0334129803b010d00560058007046a02bc5d18121198a002c0b19129187a2fac09b8015192e33040038ba3220e065402a89910786199c0c785e701ba22e466140af802a002c00380af174e326c620812101ae0d0c82d8c0917da03b40038ba7096a04d402a8c41214e420a057c015046a2644331835700160c0c09080af03564542057c00b002a198c1ab89910786))))) (q (q (q (ReplayFast.packedGroup 6 0x117460d48bb81a222ea8acc5c5234524ce03e8932807700ec8ac505d89a2417285dc5c52175431631990c49247033c4914ccd81ce33320b4c0f102d1463601c8086982f133c60b473185061cc23ddc0d90f750f1620683c48a03069428047b780621eda3d7c6270f5d3f4e2678fd2a30b13748c6516f807245ba897c4ed225d330e2e28cc297ff13845ff47f181c21fc202ec05500b941860719060865f032419750b580ee196403d90b48af315e48c251c98d0e3f328e0d1c10136007400f824101860f428e3c609097947160bd84c50c460c728e1c07700f22f828e0c0b5016e090401583d097bb222c5ee8826a37f108c14c80c497bb18b45ee86530b86207c36d807500f20f0c8dec1e904ad2f7632985c30ba621fc5fa8bdca377194432a8872a37307bc12b518d82f646328dbc59d0c8d46d63168bf4a3670b1417651b18b1a07ac2e68c5aa35f009c00d81faa35b418c03051a9883a469e14c85eca1bf072c86f51a59eae3da42da8f0ca3470ddc661519da33a2d6c2e58ae0a33b171c2e28ad4a3372ab42e78950a333138c243519591fa23541bb88e0a327038c15c5191891e0bc2499c0dd1265463e83a8126a08701141d99042a31b115c262518b8a9600b28c3c57b21d91b260ec86c88bd7010c1ca855306f917a62f480c30bd5461630986190c3e460e0ed9181851e08228bfc07701e2066c34d517d8b9615528bdc4ed031d45e6268845308ed3d562298f549f2b19fc7ca9004a2ef00e44fd5175820a308a650cca10a4520de0ca88369323032c4c84f558eee11da785cf671eaa16d478551738346438a8b8c0ed175945be0658088a2d700e408651678da21bba8b2c039019624ba8b0c61f090d457e2748488a2b3094c04551578a86158a8aac34f0ce910c63508430a2a31cbc16c514fa0f215723fbc7f70a81193e22a8c4e82cb059432751459ab20f8c67d514382f643ca82bc4d120ad42068409124a2831804169513f8a7217142ab4d3f8a861592698cd3f1a6144f62d585a90a8615a23e1c0770f8544ee80f82d89b9f04f46e751378c6a19fa89ac28718fd44be2ea8099080144a61909022a113066c84451278fb2448e80f82d0a23f07b4365511d83de17342ae492f811224bc08646918d22018288dc4d50a3d42662e69098a22f174c33a5113821211fa888c20b041a34f2688d07905a1317e6a3813f1a211f363e682028f3b317c3ce510f868a441e3a688009a7f082c69f510589c205ec0c4510189c219d287dc211041a3a8287cc5d30ad52ed60cb8bb4a1ef2e647dc50f5a0c6049a879c2c5063143c602280dd00d543be3a98760a1db10841c750eb8afe410235ec2790d7943a622f836b0c49439e2608feaa1bf0a0410150dd834204a25d7c4df07922eba86bc4e70a5943560c58bb101ee40d2869c41d06d60f42867c7730f19433610480230189432e32d8674a18f173c1f350c588aa1892861c68b0ce930ee023806e8eff169c323447b86ea1dfc23d86090c1a156c83c82d28eff1dec3bf875f0e5e30ea85ec60b05a942ee1ba90b98a72155285bc5ff0c024142297c4e70a5d42ce22e8c3f098542c6300863ea05f40bc14f85eaa15b19cc855c18b0312012c04d509b8a86426a854c4cf09e612da853c5d5013209c27eec62d1fb9428e7688ee10b6a3baa84fc07d00fe061a84ecf0d1b6a093478f509b8b3e158a6cfc2531b3d42660f5855c83bb1a240ee50918a6e18a47d6508f810601fc27084c6a117328428f5087887a14ca842c77d08ed420e03e8021003201fc08e818c87fb13b41fe4837906e0702840c72f0fc6401283fc07d010209c413685d31fd941f62ab90798ebe1caa83bc10503193f767ee86caa0e71f6480f86caa0e314e42ab506b877216e2834c3b9096d417624b905788a611e2825c08300fe13748255055877216fa828c479209f0b4c826c72f0efd2e3e03e8021003201fc5c78186a097115c264503f803240ee01181f6a0730ae413650338db61d7c2aa502984e2405e05d80b105713fc62a186249fdb006401181fa9fb32fd42dd488d8cae1b72440c8810b8a22327e7c44d07f93f1e15f90069f7713cc25c4fb7810601fc7d1c45d09913e7603e807f09ce062a7cbc0bb01620ada60acc150d313cc661b847699e70a540ec82088fab1f548994cef851e4102676c6510b92176c81f4ce983be07843124ce78c4a078418e4ce38f121e7c28f4ce181ce112a66dc3d107aa137c5fc4cd980f6102c3ae4cd781be097404d4cd58c721a02667c28d056d33362098448847f0a3412d81d3047d1fde3fb87d6998f3ea431f4cc5870200b2661c5390ab5330664d80c500fe0c7265cc3df07b235ea65bcd81028235a2657c73f0d651af612686bc9953013c08e46bd810e1af40ab4ca78b6a0f02651c4531f6132863c286ea993f10143f347f580821fd264dc081052e0312648c473094d1b3e1cd84730d9e0182647c0ed01e235aa367c6cf0219322e07f90348d231a4435647e780aa421a0b4c19b0fce1bbc0b44c898a921892643c0b7016a17ba641c279038e092c1184c81818602dc104801d00d930fe20c8c3e98ff0654858812698fb16ec63cc31f044e0c5a63bc5fd0cfd31d619f831114910aee06f809a856b0aec05a82b498e73fec3a34c6d866231ae162831698d313b404c818e98cb27d4631c59713c5) (ReplayFast.packedGroup 6 0x3fec1e182d504ae021483b5213876e4614909930f169a2ffc90d52bb8caa4aea98bc6dd0e8a0d22948c5890acd484e5ff9185169a4a449099313262d486e316921aa4272d34318865b0ba213b433a8b1324261a245b8521396e61a348ab83b716722d9c279920b0c721e0c3ff900d063e0b1418b91f50186484c1ea53178c5a0edc90dd31516262ce490d8b72a52346149488b4ca62b13542678af0a5230edc5898b39245a2dca8c2d1851fd1311e63683312521137626e8c46a6272b842e78984a623058c940530f96b617344c2530d8a823eae7d587d90c16448a985c6011a214c263c185cb0dd54c1e0828488a60b26242e68b5ea60741e462d52eb8cb64baa976c1e925d92af626b84cf15794c060f792a4a5ff4bfc26984cf159d4bfe59384d715854bf627992bca5f7152c312444f8372113a97cc6c9062d4bde18e8319052e0902562d2f7099e135c56252f795a2134c59452f5884e1472979cac709a62c7a978c227184d2fae3138beaa5df0c7c18d52ed8c6a4982227c44f20094bae16290c4a5d307ac932520da00a07949064adf8c6a18dc56f52a5a53a330a83ec5c525492d5e83e82d896930b1419d83168ffb2d5c9438b488f1713cc3c587fd182e408e8118163183d4b9e1538f8ea5cb176c943906719a94b8e57b84d315714b86317865b058a18928fad1f504814b7e0628241066a0c5a962c5c525894b7631686dca5b7194c57b8b0315722c4454384cf0b8e18dc24f926e998f171466390b8a5b34a1c83392bca5af1d7c8d85085a17242143d9502589da409296ac4d109b22af2969cfdf21714b46268929aa59f134426c89aea59b042423c51f58a8e47d2351d2cd0c562cf44f9898916ea2d4432a85cd03de125435152b58e5e4ad2966c4d109aa2c8a965c65b1f654b2626884d915894b1e3c78746a58b14e40f68556a58707b423d52c18b921baa95fc7ff257b176c31c867ea577114c79852b986ee30ba95bc49525354ad630082d0a5670af418b52b189a213544e552af89a2136426a8abaa55b134426a8b28a557042491252a982c60c6a953c1ef24c94a962e4892ca547089c5e652a1a09e11fa94fc2c518da0cc417c86c905d94a7683c82d8a537194431a926e994306e465052998c421ea294bc74d0e511b963a386e502993cc63158f30a507196c9415295a00a1f643d6901f198611d416c528382f64a0a949cc7305b14a4636491b293d727e42ed89eaa177165485d52738c6e49ca4abc6531286255c2e3928aa51f11cc661528d86ee171c31586eb0d32475c3b5878f07d6093c8ac51c589c247128a8d1510cc14a2e36d8773250d4a260f782d8a4fb171493e52878a7e176c2dc52858b92171c4895283898a185433a5281858a0cc418c4ad395a617342e5894895a725dc2e78ad2a4ff07bc8ac527d8b92171c4a3527b8f661ed4397877d24f60b52912d0b7244949ee306847ca4f30dac2a6527783da316a93ac41107a149ce2c5863ea4e31cb4397877d0cc2181423e526f8c5a2f52907c5c7241d49b61b1841907a112ee0b184baa4d70b14934c33d062d499e0f692658ca614e42e292639fbe155a8f0c82723c221fa22cc4e90822120422c845707a949869069004a4bf16544d3525d8ca2328292dc3d50822100292cc5ff2019301e2748c06a4af1f043c790b8a4ab189c31489e4a4a744f42b55251851a091a927c0270052091c06183d4a45f02fc060922ea49b0a5c925c1a9067d4926072806c97c3058c5f052478052007c08e4c01892a30043215245892a190a921c10505a5490621f80c4a47f18d4320523d8c5e1a1c33a523b88be00b2320c1090c812f362e28bcc96cb18b48eb8b64a47318341685237820a058c0c6523582e6062a600c4ed0fb21ddc60052218ca614fc31b87cf24414026804892aa467195c7e3c62d1f8d3ffe19085411ffe24aa8e3c77d0f6517e620e8299245d17de8e385f70bf216fc86784bca38f1fa46138787238d3ebe7d78bcaa46307840e98564a45f091c01583d4a45b18d424a8bd3241547be8f787fca457125424c8a94a453125424c8a96a017402c3405227892a2f52912d00523b31f6480f877723b1488e3068478a24f449c32151eb8ca247aa910c7d90c7d486e328921aa43f1f6432151418dba1a643ec8ffb228218fa90ed0e907a9455e2ce9156986f30dc23e521b9f5e482a3cbc163063e1e5c15e8318a433176c55042fd85fa0d5290bc5db168d48562ed8b0ea42718bc32d82c521d148462ed89e8a41f14fc613520da2761f62905c4532151482601682cd240f1184312520588a62f2c8008476a407187c0988102a40313cc3fb51ff81b61fe2119c597046547f600f81faa3f70ac413a51f99f8a0d5a62bc62f18ad47de5f090090d95170629f85db0b8147d60e98568a3e710f429451f183ea15a28f7d12d0a8147b6313862b138d47ae36e87d90a8131fe02a8c7e984f194c613479b86421e6a8f4c28d0571479e3ec863ca3cb11fc82682d8a3c718a48eb51e18c5a475a8efc1d9052a091a8eec5c51689476e2e28b06a3af194c2e291d6a3b311e430682d297db195c5f651d78a72309a8eac65123a718d45ea51d1a296190a8e7c493092a26a28e6c6510ca627ca8e5c9e30b8a27ba86ac4e721a921d60cc88749713037c5c44cdb883a336a8bbc0cb22ed1af606686bca347)) (q (ReplayFast.packedGroup 6 0xf7698c83dd11c62c9c2d688ed23da4b3c5289357058a196c37586dd0efa1e0c3ec89a30b1e27524d1c453134611e40b1810514ff27743d48569139f19cc0c4458fa59e26bc4d083710b1e3cc455189ce94a34a149a8891a93473eec5e589bb077227ca476d2cf1362268c4e592db06e24aea2d6d31913890f7659383dd263216b49a092ff264618b45289281188e058c17b8a9916a61bac3be878314f22b0c54788ed06e2444a528d3190b5a4d0497f93230c5a0b14375877d16a629fc3648a5125ee08f48fa8673167e114c0c4810526de11e2528d3410dd61e0c1628163062629e45618a51151e109c65088ed152704bc17a4a7fa64618b49a086eb0f060b1432d831d062e058c18f8a7915862a3c9b38371092619fc2288f3094f33eec5e58aeb07722dd22d6d3230c5a2bd45808b15156e0ee49218b1c87bb2c9c1ee8a79255e4a0453f8a930b592abe19891b29537114c7cf4a93892a058c999931f0c6a2a4a53fcc6d0d920cc431682c514fe4b6c95791d5153529fe57682f494f30f749409319164e058c6368227155e4dec556862d14f24de455c8af714fe2c5a5e9c6550ca62c8a576c499093a04bc4624aaf955a4de45578aed15fa4d8453fc3b90bed0f761628b27263229fc2e185ad07b92a8e228867e8b5b2cf431692af0cc21cbc2d6858917a62a6c24a8bd50bfe180431b8f3105a207942b3854315be0dc45514bd3a55e48a48ea45ad967a4abc36e87d90b5a47ac321849527050f7659e862d155a2f4c58d8aad0c5a0f7453c929b073229ea556cf5509ae133c5564f55955e134c5764a6b8bfe3cc23c5c9dd0f52159233fc6311fe116b69578b3d0b5a4ccc92245ada55e47ac2a092db263e1f6424a8f5487bb18b48588a7923360f7424f8a6b0b8e2a021eec4f30c6a40143eb87e1225a3e4c3c2878b0cfe14742d683dd156529e68ea849f14d629e499b8a80a16318b4557895314f62bb457e936125360ee4375839f218d2f4e59e8bd326662a1c58186dd093e487a5e9c63523d615048cd93610fae44b4279878b1f2619fc2d689590b9e2aca544ca6b09ae29ea53fcb27058a449c53f92af003a4bdc0b18b3d0c5a4c6498986610dba4d9439787d90b1242c42b58c250a86079454482d117a61804913522d877248b29b2d2af167a4d94922c6dd15361f649224b3d8ca62cf254dd2af15362ca49c1849925752fbe5f7872f05a2181c3008bd497a7166c54d4a89a55e18d454492db263e1254549cbd31f752a26328862d23aa1fa424a8499093a48ac5448f9318362a4c27792bca6cb4abc8f585410fb21e2496d931f1f77114c7dd52dba5b6171c2e48944a5b72b2c2e7896e94ff18b498c86310cb64de4989868d0cea133433086dd0e5e1f64858854325b647ac2c88a7ea6c32abc2e38afca5b74b6c58b5127858a2c9c98c86310cb61a3433a84cd27024d842b185890ad20794318865b0d1a19d42669313058a189422893650c5a47ac9c18495224d4e0e568837115354e06989862d26b64de433086dd0e5e1f648e790b18ad2158c0f2858921620b429b0d36113b94dfe99386dc95332a64465537d892a126424e88c4a6f72c4c2e4895a94ff166c53f53798caa194c5784b27964e277427685d10ad2075404a804f03194dde04a8400a6eb07542b44b2782f64da45935373a6c2158a9b8c587071a17ba9b4c4ed0ba2007c04a925a964f2c9c9b09368a6df124c5544a99892e126c54c536d8c464dae24682f4a6d317442b48bfd03ee0b2e1658316a6cf18b45a18b3b12d233b459a5365a452190c3ec877708ee13549b1c4d116494d8603f91cf8a8e15149a64b2786621a3497749dd8c42151c97b49c789aa134459349a9823a06224cfc63713d923e6153834491c7238c4d489dd0926271a471c8e3239e127c4cf48e3934612644df48cb91f2232c24988e295132a2424a849f11852a26544849911b1484e05c92129f9f01f404180b1017a3f3a9afc07f269d48162689204a6bb078c11e80c4a47f133c57a4a89918a2a6c53d8a99247e2a229adc07f00464bda4e8c9f309e627429acc6270db94d5e32a865313a14d5698989b713a627bc99b89f6a0cb0c5c1ab828d20c94d4e2cd89a6a3a3189c8e853518b9e26d29a7c319063602049a450c78ed6431a9a6d349005a4d2e0bb92f6a6930b2c166802ca68f01fc03e818ca68b063c06e8158a687151c0f14e6d9cda0d0c75450078c5a401a9a0c6550ca62cea5f7c7e317dd449e321912d224e181c34c525ba4b60ffa99fc3ff01c2113299ec28d04814cee086905303794ce63f487871f3d4cde1dc9242a66b18c432d82cb0a8e1892999d3330b8e17244a753339312173c572533196e617244c6532f95be49ba989d3130b8e17244a5532d884e2a32650c4a119414cae24188eaa65314fc2ed8c7d19a94c9e59c85c912cd4c965b885c913154c8e99185c70b922532991c9870b9e2b8a954c22725514c862ce864ca63f4c4c2e38ac0a4371144306921aa21f443c340531d83d20b4294cc563253215aa98dc5c912e14c662758b8aa42702fc0d88ffca30b46145ff895b230a2c6c909918515fe172431683b724862bca977c6310ba24b2a921c4cf0ca61fa43c386db0ee613cc60b90a902c618242ff85bf0f92089c977521ba486121a25ec16309792cf63288655167941de31686990db6) (q (ReplayFast.packedGroup 6 0x25840b449dd8ca64b024d2c4a115091e2e31391d48ecb277455a416982d21e2c4ed41698eca26949b485d102d2168c9b99298954729a44c6890d135f06e494b8660934b1e2c98c89a513891d963b28168933b058c7dd47658f164c6459487650b3a1e2c98c89db138a27dc4f782b50bd248444d384931e7a2474153899a8ecb1d942e884ed1f9e2b223b2c7650f1626744d849a38f0e12e24ced3190eca1e2c4d687650f1626bc315931913a21d9459e878b133a124c52887e90dd61e1c3be82c5134526763c5899c8ecb1e2c98c89db07ae1d944de89a58c564d523b2c3d713a227141eb8a510eca2a8c4d24b298d124bbc4ed89b714a227444e989a7138a1d96249876495470ee4315845324862a8c4d54b21a02645e23c5cb21253e1e2a4eecb1b266e2bca4abc42715052516084904f20b9250e2138ca08f17255c4a1817b09c22ffc5e982c5166e1e2a4a1c957165227744ab89450c5a2c8463e9319058a311c0b18b3d262627444a14c7d92ae31f2564d3690ba22b227aac2fb0c9927764ab894513ba2c82710d15d08f12ca6590854316524b826e1c2e1062d33b62e8856293bb4c643168c7d2626311c0b189dc98fb0b142e8936926b62b268e7856293bb4c5459e86eb0f062c4c59c8fbb16e5255e4b0931913ba27445648b210b3a251431682c512ae058c71049578ca64c4c4a1c6eb0f06250c4ab8ae915362d024abcced12bd250e32986eb0f06250c7f88ffc928733b44ab8943077225424eec5d118fa05ec4ee937509da02540c54c7da6d22c84977864509da2b242ce85a3128a4c641628c7d02c6370a63ecc7d0cbe4dec99893270b923eec279897f0f064afa63ec6530c5a3d5426a86eb0f0631f44c68ffd89aa3eec4b34c7d8c5a0ad47f88a6918fa2aaa7f8c65309aa1fa43ab86eb0f0612ec7dd8b329eab18b460e895b19db2c6c32987e90eae12ec5874c1d899e2bca564cc1d12c305ec4ee84e116424c6416292e112c24bdc23282fb159125860bd8b21058a25843358fcc983b2c846769313128a18b498c8b13183a058c1628e219c42258497b82fb0ce626a600e80271351388698c82c512c24bdc339801d1b8533b64a2931916424bbc3228b130b4633b26e1c2c5063a4bdc364802705e204bc4d44ced856a26145308aa518fb0a9c2498f1a983b2cf426a86eb0f062dcc26a8fbb16712b2600e89a8928b2d5456489450c5a2c845a68c1d188f311c94c4c1d8ca24b6c590859d183a1b743f487fb0eae31f45ff84ef257a2d1a63ecb25159a2d1c1dc9286983b4c64593cb2715fd2b26590894515924da44a285d113ba4dd25e9c5d125312b462f48eac9593277422e92e0928b05ec5e981630c5a2c8498c8c1d25b6274437587e90f061d5c5a68aff15a22c94162862d0cb6114c7cf894509762b242ce867f16532ca4623c66b0c8d2ca62ce8c2495a32b4454d8b28983b05ec59085d126d230745a6862d00fe473c4b88b5502f62f4c98d87e90eae0b1497084bb08be2d1c9a6859d040e48c42c38317053e4dc260ec17b26c62ab25b7c4d709aa26b25a7c66b06b12cde909865b031642b403e80b5016e3ff452491c104a12c9e26c8acc96432c840b44b238ca2194c5ba4b2182f60b1497b845d266929e622e86249387106c1e84961863a0c6414b91f491bf135c55a47fda3aa275a0b4cb2702d24c648f6935513b51c564e189f3092a47521eec10920b905a659383dd02d22cfc98c89d126821c544b0862d0ffa4d0499186eb0f0629e40b182c5063a089c46f8b211299237e1dc920b241e237a590c2c526824c8c3f4875715d612ec1c48adc8ffb4c644e8934126461fa43ab8acf07720e243fe4961a64618b434c8ffb0fd23e4c3758783169e2dd453c84f311db058c4c382c506320c7c80686012639237e1c48b6e8e2b4c6458c4169964e0f740b488de82af071c34a871502ad237e98c89d1263e237c4b0931913a223b253fc66b0ad523b698f84950c5a2cf434c912d1ff629fc59086010c6e2cdc2a188ec96432cf49374a7f8c5a4c7c8ea49cf83a64cf24b0d31915e5237e46f8b2891c7127495548df8c5a2f4c4b087e90eae2c8c31682c509760e245904169964e0f740b488df2632274447148ed8c8623b416849098a86159a471c49511c64c4c16284530caa18b4318865b0dd64aec3be878308f204140848a7f02c63eec5e58f9f12120f8c1ec812f02b20e24033806521ee026c6e148e3a626125432a8389265d237e162931913a2195431692db0fd21d5c3758783169a114c46f83b91f3e058c18e8227184e17f4305862d0d3244b431f90070b1204144e7878a91bf0b14316894515a212ec1c48ac8897733b42ed853f18f905a65ea8aad2632163c32a862d13a20b1446f83b9183a1bac3c188e309462394097816908a24cd460d92f709de12ea0b4c3b90c5a0c047d88f9f09de145c0b491851c41238e31686550dd61e0c1dc8c4702c6238c7cf4c47858a18b418e822724de17f46134c1d8c5a490a46fc2c50c5a2c5c31a84f30f920c7c18b86c905ea04bc8ea84a311bd2f5698c8ab495db06e41a44aada6322bfa4e8d2af15591d962298371084e1d948bc83b90eee274460e4ab988a60ee4551c4930ecb0dc4213847707ce1d943bd48ed83ca4a42471c5ff24dd1e863d090048b1f163c2e785c712b1163e55985c91285) (ReplayFast.packedGroup 6 0x1ea497b86c902f60c740f0802b06320cd42708bff08ba1434264935d1fee0f421eec7f91f52135415491cf0c522c8c47683dd0e422cec3f4878726223eea390c2a9239e0f74591830118da089c4fa920503de18a426a86db0ebe330c1bc836f06ea1fa43ab87870cc21cbc390853923ae16ec8dc82550bba033404486b50d7e00543a7873d077e10bc2798fbb201e0d7c16c43dd89aa18a459189f9168607bc33086990e421de41ee890f18da0cc417b822706a20a8c12a48ed82f64a023fccfa909aa0aa48e7862916462d94476898f130e20844b493370fd21fe44a687870bb613b47dd898102c60b1418c831d0f524bdc19e86c903c23fd41c6935c91db0b1415491cf0c522c8c7d484d50fd21e1c330872f0dba1fec5b289d516ea27c459d84f311da3eea4eac62905522c8c8e78fa909aa1fa43ab87870dba1fec5b28b77265248144ea8ac313722b743fc8fbb133a4a9c2ec81630d9216242c381e125ed27561548fa9239e2d945bb8629164613543f487570dba1fec99486db0ebe1e1c4f581631f76275459a81ef19860dd41c48a8e93d70aa47d48b6516ee4d6c8e78b23063a1ea497b86c913d5481626a8629266e41de5e981ef13a927ae29c862909aa1fa43ab831d044e16ec36e87fb06320c7c0f0932909da3fd419e935d240a13cc3e4860120ee0e344f55205871a2cd25b2c2a91f521354314817b09c20b1418e8b65044e261c8eb83b71f452d961548b230c52473c7d484d50cc21c840bd831d044e2d944f88c7714c52d960bd831d25ee0784364822706320c7c15491cf0c522c8c7d484d50d321de4270816916ca2efc5ff818909de041419285d90bb648141bb87c90bfe11f2902c62913722b7495385890b0d2efe9ad817b06320c7497b81e10d921ea42708ff5067a2ebc9ae4b6582f627e40f78b6517a60edc575845d177d47d638e8744a39f17342e28986a30b05a41548b60a2bb18a42e681ef25124a3c5f75159a27210b2889c49509aa18a45f786dd2576154c90f508b83de2fba833d2572239413625188e09f530aa458c4af7a52a11bc23892a49577330c551c47305b1297631e8fa920e12746826847c93970ddc1ba8a729353089c2df42a9855205a45a282a9169a297488982a9263225c431486530b8a274436d875f15fe272c4d48acc9397272c93f8aba9353194c4d44a5d855225c415484ed22262d544ed8a5d17162bfa52ec1ef164a1714329862909a21fa436d8f930eae1d7c66182c506ea4ca454b8389168d296616292f92365292e9568b029487009c9a549e1812a45ea4dac083018925de90b8b5485534a7c154494989aa2712490c4d5099e2bda3b2c16303110eee0f68920864b44748338684855305a48898b3d05522b4c1928abd07762cbc5b18ad50eca27844bb862d0fd21e1c162899d044e07a41538fa68ecb4cdc31689e28777296452e8a4314964cdc3168996864b05a41548ad322262cf4314876521162a8c1929337099e18a459e87e90f0e1984390898507764d52192c4cf0c521fa43c386610e420c944da894907770b144ce822718ed0c964a5862924860eec27984cf0c521fa43ab8c33136e214c95383250b123d5446a4aa3855205a456991131545422e0b482a90eca18a45698a69148a4cdc5304c7783de0a9c12a4765a226259c8898b3922260aa40b48ad31582135c3148b3d0db61d7c4e9915d03de13ac8ac876493530ee4946499d89e6133c18b831d063e058c3e485ff0f3121860a282d88553444c59e816907ae449c1548b6314b62cbc4bc887f10fa2d6c27984cf13c618b44ee92430f060eec19288fd0906473c4ce8b06864b18b436e874503724054845900f06920c8c19284a123fd1fe6279862b0dba46143fd8c76855305a4276912722262cf43148aa322ba133c15484830ff2218458947f98906133c31487f910c31fa43c38fbb02c6473a3fcc629138a47d44ad42a9a22613b40b4912715462cf48ae84f3099e18a490282a9120a06e4845849713fa2c4a154d113167a13b40b491271546457490284f3099e18a415487f9114e06e424b908a8ff3119c267862913ba1e0c7dd8163058a26a2154c2a913fa256a154c4f3099e18a427683d7248601ec1dd8b8b0dba1d144708861202a06e419183252116403c1a484a105521fe2902c4cf0c5222f44cd86990ef22e2c1ee8a46a2bb18a44b38b3913a607bc8ae88eb265630748fad2a70b123d528aec629171630748ae8af2954718a459e8b41131a2dcc26789f7254e162432682fb1545473e16282fb204e1b2418e519b892e042434c90070ef2488a8c2c4f3099e1b743f487fb0f0e1d5c3428fbb0b760c7c954515d82124542893d30f0b9217144bc479d8f3a147a83bc1ef20ed447629c85baa09f297447f897d209e2cc2889c17b0c5e11741628ce78cb6339c97b50f785f63f32867c65325a5095e0f7911d04ae1c843da4c1d89aa307282ec4d5099e2bba800d00120b9431e26a84cf137942c668890708dd31ba43d3504f899e26ba7fed0151fe331cc16949a993524bda7e7c01d004e047221bc437248132865e590cf0b712566241895887cf0ee41f34c7d87720ddc8bc92050ef6058c3b992a3063927364e692e9122d2b4e93e8ad2988f18a49324bd38ca618ac7ef9158966f454c2484b298312062c564c04b0239258608492a082d3)))) (q (q (ReplayFast.packedGroup 6 0x5a458984bb16e22ce44f786871f9a13440f782fb0d3219844828ffb0e9a218439444bb8c5226645318a4d03de1a1c32384d10b121a647f08ffb1545023e893844f0a7212ec047891d130e2632047c9a1167a0b14314816909ce196c48789d5087a259431a878f13a614ac04789168f1f07bc57b878e92cb27dc4e68b40921f14e458d8987138912ee4d081690976256c4c586290d0e191c2c4891d12ce134493344bb93ba113c893853913422cf4162862902d2259448784d10db61d7c3b98b7713ea12ec0f78b6b0ab60dd41c48aa892cb18a434386470b12259426892e892cb259423784712602274a4eed1270a7205a4273865b163248f434386470a6616241fa818f138a04144ebc1ef16ad26861628bbe811f023c27788fb0a12268c0b189a0878f3f5c5de83c71fb5275624c89a7151a2736268878e9347114c26887f893430c6464d831c933b453c168498f83de4c324b1c22712c525d60bd84c892df193c0b44963876e16fa227c16909ce2e2c22746bd807a1af22cac5390b71162e1628a4302d21a2c636833106ae0d5414682f70482419400e811d176111e626884d9157d113e23c9127089e2cf42ca89630b1627bc5b992d11671258e4c6863512c5162e314858b03de2fbc2688af712d318d45a0458b93ee274c31a84d117d6162c92f838913d1165658d8b1312b6271431a81ef14ba162c2ca8b0f07122a0a4b1c91d12ce134493749598ca2194c58b491b95e6134c55a42a986ee0aa223cc2c50c5205a423c891b12760cd44ac934112c62b8c59d837722f21de4569869892c705a423c891b12760cd44ac816912762b4c4b18c7d15cd258e4b490771585256623c891b163124ee2818bfe923705a4273865b0bae48f223cc479123524de4c581ef13e91dd6345877492372dc44c58b191646473c314890f09a2114c79886db16ee0dd43b984bb15520e245b5490f921e2cfa48bc52b0a6614243358669243a3f5a351c4ef0a5511e6521935b02d2139c32d923d0d0e11e462086a30a5a14cc0b9850908820fd48bd811d003a4b7c19991f9062d11e60b4865b09ce449c91e890f12b20ad40fc8479122e10f41fa917b020a24dc49d92c3123524de4b783751549245e0b4877b8d0e1dd223cc16903f2196c27382b50d0e191c2c49127247a258c21e83f50a5a062c8bd84ef02c604143bd891709a2114c23c4917922e4b0c49b477b8ef625bc1ba8a8c92df36e476149658c524a9c4e6477b89a2114c3bd496382d21dd6273853288f3421423c83750eea268c49b477ba10a11e41ba877b0eea1d7c3c39071097207bc4d04959856a07e44ad8a47138a07bc1538ea8929b1cbc91c48fb82e6484a3fcc9a30fd11c8688386808d4705a434384e70cb648f40c583f50a65114634386a688731a1c8434335866a13442698ab6866b2bd426c8ac285530dd453a41e1888210e40624169866a07840b48b4483c30cd4154816903c22d743908451099e135459686a316091c8624a84a3160a120c47d4451a6321142351c2c50e4111460b482a9066a07845ae8b0516be18d4162844f165a114c4a6444f858a243a0f0c2c52632113c19a816908a2078482e444f858a1a8c19a81690cb64d6c227865f099e2564319872108aa120c55e8b3111ce301c31a84a3200a1f643eb87bf1f264ca43fc8b2a92b30cd40b4890f20b9113e351833502d21144390848312b241f42e4897d12c6228c31a84f30946113a4acc6270ca6256425188e711fe27f499b88d092b3189c8e98627209d1146351833502d2243c22885c912aa25f44b1849508a618d44a6c4f312c911463138653129a1254251895516162bbc46d89dd0c6a13cc09787830f92267418f8450929b189c8e9862713ce25f40f48bee866b0b1419a46f3851603bc37948a58ca6134c99c4335a6320cd238ad30b0aad152631283dd8a92462a19ac71507ba22944b781ef0b9a0cd45a886350b2e4c323c7c5c50ca618a40f786991ff61e3c55d48a587ba1c5419a890f114a17143298629160625d452586991ff61e3c8ae48a58b8a14e44c347218c66115c0bd8ce68e2b276c1eec6a30e42133c38a894d094612544c783dd09e626044ac88a4930318d432a86290b9a26024c7c6a30e2a171429c83dd130f18d4119498183de1f2434c86eb063e3fec3c1831905a2058c30684b892d73fec98382d8929b1c5439086a302d20f7489384f30c6a133c802894d0c1208ca1eed31907b925964a6900492a3114c4a6c7d90fae1e247c9902309711c5698c86a30e2a1ff624a89c48e2b1c8426786a30c521ff448d85cd26321c523fed3190b8a1c84351862907ba133c8ea4721a6321a8c1ee890f0ffa1c8431a85cd129a12544908af0929b173431a862923aa4c54490c53904651ff63148917137a431c2e684950ff9243e0bd845d17fe138418c92f70992143c286833b00560f447fa8cc08ff3322497d934c8e4325944a885c509aa4ada351d3190669114636482f483c34d6c0f043dd866a189c15483dd167a248422886a30b8a198436d872f0ebe1c8488989f68e4325ac8ae89d688a32484313895f162e27242cb92a687bb0cd431381691636135424a83dd13124c1484589f287bb0cd458d849509aa05ec18e822709c2189c32985c50d32475c3bc83b7099211447104335a30a0aa45a982a907ba262a0f0c17b063a) (q (ReplayFast.packedGroup 6 0x4b04463818f21fa0562548ca9125830e2495f4a918ce218c4334852d15214afe318862f250d4aee3188633160e18bc319859716314ade2c392af871216aa956c1ed133d2e7e3198b9ea55307bc38a4c2f985e479a953c23b06394a960f68714a0e3174c2b24edba0e200b274bc45d165934c674b8d311a493a5e74b8211041a3aaa74bce97042e3b6a0dfc519037d4a8e339818aa54307445db498f8c6a17344c7513789e644da94fc0ed032a4cea902c4eb240943be1ae83c121de0df2811c045204530e60268c38a537097c15a529988464432455c62b0c5a22aa94bc5d10ad54a5607b80fb09894a4633881889e3f0a641234eb7a5223adc78f820b1dd14a469488219041e3b4a948cea104263a32947c653099e17da946c01f00d94a1e944928693cb07a40f589e4a51316442cb8b58a50f2d842c68b6a9c8b16645b04c5f98be052409e8e44a50b076c104527f8062021a93ec1d7176d49be078816aa4cf07642be8208a4bf497c3585265850e1d7292fc713094d495e0188060a4ab02cc0608448a48b3f14636524380f201dc6c552418e661afa91cc04903f607dc918c5d30ac548ae07283b3089a43f4222841107fd489e34385329173036445c516381c6458a911c0470239341610d8d04a4430a4c8b68fc28af315e46778568a43f485c2b34fab881e102428e47159f5617f438a4fab9f5618fa90ec405085d485e30f84c509920dac4e1521388360f3a907c6230921482e27e816b212a1e52902cf9109010d4617b835098870fc462151fb8d0e191a8fcc5d50569005e1ae8043002d17ae1ec85eaa3ef03bc0c9816a96f30e6c1f18b78a3e7145c0cc88ba8d9f00cc36751ef88e60dea8ebd1d70e890ca61438328a3db05ec18c51d7864e0c2e15f830a9fbf3f7c8be51d58c420bc28b0c5d322c215a28e9c58515450bf634482fca39f13948f949dd8132277221cc4e5087116562e2859492eb13844ba511d8b8a44728dcc68b0a5d46ae2ea91f0a173171485c49338ba215a2066c1b1126500ee066803a999b0eb4666518d819646326d2c4db1b49259627089649fc3174c7f04a398ca228e28c5c62d24a92cd632d8b34a26b1a1c87b492f80ae44d21fdc039125d0fe61fd867307f146161cb803700c1422603b9088a2bb012480c514f85620abc062511389a61a6287dc04700d53fc611c831a95fb3fc45814a81a4562a0424f8afca18f2dc42e38ae6a12f09d413982af048d422e04691faa10b01fc8d5507d80fa020c1ff507b80fe020c2645031826240c283bc13105e141c64ae9206a0cb188c17746a5857e0c843524a4980fe020405c80bb14924d7a827d349005a043c0bb84610959408e06e809aa01f134495d500b817600b2802c62105dd3d7e2708f5e9feb114c23e4a8989de14b2537ca8909aa1364537445b88ae116c81a4b8fa12e303a08bc4eb268e045c5c74fe18a8e07cc2b24fa98626062a7cac18f031603dc6544f5f9f6e27540164f31805a05dc9a74ec3858a409a74ec545172d397e0bb8e21821e12b26edc1f703a2409a6e7c32120161b2a6dcc22b04a936962818bf898fb0afc63e4af783d22bda51cc6570ca628e24cac6571329367e113892a9b2f01fc040831c99870c8447c4cc19e02367c74d4bed8cb22fb2644cc890496094c6d24c899b2e093474e4c7d86420c2a0b2c677001605943254c1b82aa0bfa603c2ed15260bfa5f6c95d14f125960bc896497870a34121425184a2131a159c0c3016e0aca491c03d12452efe3108562977b04bc0af4a19835240d2504c027178528165028a0909322862502c49514092dd67e08b698a8a15a25b2cb431bb6373c6854b5da1c62d5e006875c968704e468981431c4904e609b81391a312cee14b824682cb07f40b242318b6a08c259ac02b004e196481a907b01822cc68cf800a965b0da41e746a58d4a0b42595cd471e3608447724b279f622da2591c62d23d92c5e097902705de2c2e14d8208960b107c1c7417182e20622581c321068d2bde47c8c730d95275627089d495e33d0c7af867d1ec52756232817913aa270c26449d589c2275426283d102f23f8a571c95d0c49250e26b894295bb07a48fb49f393e6347c87d8e8c940b127c5024ab983d21b2a4b9c0b501660cfa49ac939092a24d24aec2c7157124fe49f897309262572561c12b02b117ce05a80b70be52aee313922094bb11744ea49f394ba27ca55cc2c90059111e20a844695470a741044a7b9546230c2518a7a9547127424a88c4953318d47ca49a589ae109c29148cb9532232c4d28b00951f04bc0ac4a759eba19f47a04a638b8e2ae252ec217041634aa526cd491e3e0844774499988c22662510cc1b08be0e3a4e4ca210d962722525c09907f9290e09782f2940718b45f6430986420c224fcc1091bb527ce76990fb1a7127c6555842715d127ae273923c8fd703e43f5490f921e3b4c10a8d3893bb13b429849d589c2130a4e6c6cb064240224cfd0730a81237e59384d511bd26661648624930f03dc0c54981860a397a4b7c08d0315259623284c4922f18fc2a0899e921f084c10e8d2a90c326dc21389a68f1f47bc89b46a38666280a2c5d2c925c5023e04784bb92de162a047c96f011e2614227808f13420b140b484bb1626126459c8b7313de2a94268843d0d46260225dc44f011e449c4d08b3d0c52) (ReplayFast.packedGroup 6 0x35b263fc7d51b0a33d40688d79017e2eec5dc92e31b0e0a2c2bf820919e635cc98680791b06103c63f52e3818202fc5abc57d0bd91f5667a87d51b0e086c9b98d6e8fab33d406893611ad606ac6c1840f25c606440298d7b22661f545ab86aaa6e702fc2c29040a6e3096c15b536181e2064467a87d51af54b8e67a8285051609fc6b98d791aea4b8c10d8d6ea5c70cf411f5103a67635e2478c27d051635d46c380e7082e465a258c1a126c10f4e071828f04120f4c03484b102b50f4e6b480e3051e36140249123121235dc88183d301c60a3c0388d7f1ada36144438d810a3604fc2c2838711e2361c062852b081206ac9718d6aa207038c88180e307a54dbe202936786ba0f027dcc3af251a3ee299bc29f230e108401280c48f9b068402a800f21821a5c38180110405003e006800f0f993f2e6c380b50812103c2068d7f1b0635f41c48fe90a063f2a991c0e71afe101c99b5063a0c641b21dec4070779463e2c186249d2f0ebc072806d16fb01246b7820b1aea4c8c6b480e300e235b40ca8135041e36140e280571af6007c8c38d8705122df46bf8b930ada463c1014b7d9ad2065403881351b0203645be83930a3610246be8419211235ac5ae842d07ae439c74b849096bb1dc43b690af16b92df6202807b01b20ec4038806d1af632e400f91871b0e4d946b88057051235dc0a98d811ad2146c1c9819516f94d961d8857f19020e3a9b1c0e301894d8603c828321814d7e1068d7705ca35c2933c27704f209ec13f8d731ae2499c6c3535d869635da9adc4091b0d4d5e6b79355843235d29a8c0b701c635d49a883b126994d46015838f0afe4d3610c8d84a6970ecc038534781b610ca9a0cd69267b0b946bb533b85c235da99cc4c11fd14cbe0ca932ea66f123c6c1533585c635da999cd6d01d2065c4ff8d78a65f123c6b4532b868635e2991c0e314f701c40a98d76944b23e4639931c91b3194c51248cb919629ec9be84a5093e236298fc8a3262b173c468494f8b9a172c4a753118b96227a987c21d042e3b32986c48b03b5387673d8d1502823872985c141028e05246e250e181a24382982c4ed08014c064ae82ee944b195432b8a24a5ff13b41fb52f999723832974d2e91c1e0f8c6bf52e987ca0f646be52e381b204fc28d839f08661b5c3b852df803e0e3a8ebc07923ad4b2620480d4a54b0f6490e85b525231dbc38b83c0a43b0f6490e4a778cfa29da06ac0d5074210cc0e78060a4bf00fc675442fa27210ba745ccf319de09ca526c2ff05dd243e1f8926c888f243c52643f381c20fcc2234d31841e08546934d298a2209440624d1b9a6234a47458d1b1a6234a47458d1ca1f7039487d4a7d8aa629f2694cd310432086c1078d289a37084c68d51f181c601c2452c453112f171c4524887a3e20e2444b8591110d47c6423859b112d21a632b8653105d213622583b489d31744274907c909321a442684cf109121a626984d710d1225e8f8889684a3196405e80b9010601fc12851f18b12191c842c66d2109475e14187e69f6717547d94afd857e2bf2745c215043a086c745516b810201fc5115149a2921b2a891cd6f0aa635ea658c0bd0172020c03f91fb0c8e19b41284c6184e63f1413a4c598cbe30c62cb92a497f70f2428284c29783174c8f84459a25e11644ee472186421c845814b918642475c5814a9186ee42e24ecc39719a525b6891860b0ab124664ec81eb123123fe0f681e912d9206e30582d088e318c431785a488d30eb42d543fba4be018201fc469020a2a3c548803f08e6334c1d8873e807f2a44318862f007e31241d885aa807f00fc23888ff08d22a4428d83fb02a632ec65883b30e7d0fee47f851b08d204d454886150922206c87e873f17ae339460880cb01ca111c07683d707f5206e1d892908e7f18c431785aa88e311a409a8a91172211c46338c5902a62fec076805d0db21b8440d873f186243f48b58bc098630e441d984a70a363182238c469026a2a44618839108e232ec0a98c1100ba1b8439f84a70a364a461d78ce488e318c42384c318c6201240fd81d303f219bc87e86c504e12e463188c49186211c60fc804903f6074c33783b120c243f4138403f952219c433485130a6600fc2388c490d8630c2238c0e508d204d45c8867921fa01b462c8bc1005e054c065929f17f500fe33886690a66144c2348a910c6218bc01f8471172243f42d5813519762f5c0a980cb253e30425c8c469026a2a441c883b3094e32ec3c081530706017460844718c6218bc62483b30b5511a6238846891ff18c43198af903da26fa473c6310c5e0e242d24471828e05140828671031e08b45c8446988d218bc48544698c66238424c88c9092a23dc54884732592140c277847108d2239c08286710cd2421c299818f252223ac46a8425010a058c2e583ed17ce12e2473ca91020a19c4318863311b611cc23484710932125446388f111fe15043ec8789259213bc28188e70eca12e2964c6710cd24b2429452a98b9a4aa2969c50f25a304cc24852cf8d6e45ba964c3ad19a5433e06a918495f7171486748dd95f6128c46e48f3892a127447952bb892a127447b4a919522165c2cc92c125754b0e1c49286a57718bc5544a91a57618c43178a9109322d82548c6310c5e2a449608a9e95234aec08286710c62125424e8a91091e))) (q (ReplayFast.packedGroup 6 0x16041238d730506440a2c0c02104ee321c014801b004e2eec5dc934908c208242c08624990f09dc010812d1ae20a246c38cd9190e031266ccd710512323e2108d8696bb06941718d78954f1cf49a34a95834606946b493351af12a2e28a840701a910ce0298515080e08043ae876d0f7a24bc1eb8feb09560a820edcbbb17724c346c18d810a2a361c0ec8d7300560074219838f072235ec3508fe908ba076a350c409084a35f4974892f0b6a0d7494844339b0e35cc1428079040202dc20c83851afa16d4219806d19e910ce28a840900a60e8454a8ba7154e2a2c21984fb0d410ef60cc83bc906b10242068d7f106a35f201ac1a1027a00d4831820107a70f4c0304035834201541008001000600d48718d6f215e33bc2c28d8715c7102414590c094f7015c6b980790d561d74536cd79032e35b245fc503206903a63a083910a3608040748d83080e06643e6c42d07ae10d63e68fea81d335ec28d8435076203a467a8d87006e0524964443586c60e4428d8201084a0ed49a3843508120f5c6c390d31fd622fc6b7804917722fb2074c3910a36080421282a3076233d40748d7b0292461435886b30df61cf44978083266627fc99581c0925f08042128d7d25d2101421648bfa69a0ec410b8cf490771084096829326c6006444390611b0920de03d8407040210846b6812d027e24bc6bc829f0bce35d40719363266e221c6c245e7827e015c0cc827b0bcd1f3625584fc8f8f0a4c86d47a38416084c6b786c31b09132e068814900c108c61428230873f0e7c00f84cb1b0a22fc369c01f20c235d49338d6d01ae0d8c6be807b1af635fc1fc92e9080a360428d8393085a20ec3b6932f0eb9132e1cf83631af6132c1fc92e91afe0e5453944cb873e0394946439f883e35b4582848f1b0235a42658d710b0a15fc6c38d85110e17ac1cf86d31afd0e7e204839e8bd704b413b827f0bd51b4e6c28887025a039433c919726ad0e7e0ca80550402146c1cf8b5d0865132e2478d6909162c145dd8bb91d2e35fc2658201033a36142bb857b1b0e0a248448d6b16fa01fc57145eba6c635d2265ce971afe10246c391871b0a067610782131ade1b146ba412d825a06746bf8d81072635ea1e9c3a11b010c1e8c28d7a825b36040ce8d7f025a101c6c181b11af206bc6b48d6d0356323c100851b027e17ac41b412d833a35fc0c88d6d025a35e40d681a9036235a46478d8326be438c370873d0f7504b60ce8d7f040204b41838d6d07a635c402b8191050e1b4c37d84cb1ad206bc6c185190bd64d840e045eb816602fc1a08343057235d2265c3d31ae206746bf820106cb0a1c3e64307833a35fc10083d31ae201dc0528d6b034e06a46b487cd1af1080606c8d6c825b15b40ce8d7f07a635c41008cf51ada04b41d88d851af636042b7851b1b0e0c1c0ce8d7f07a635c402b819106ca132c369875d0e3e1db421683d71fd612ac28784fd1b05132e1b183d31ae20a1c6bc81a90362336a1b2c19d1afe0f4c6b88057032202fc6be92e906ba10b43b8876d0ea61d742f5828104f635bc6b98d7503a6096c120412d9ada06746bf83d31ae20304059838f187e007c1b28d7d07f201ac03d8cb9026a04b46b4892f1af206a40d88d6b0996360c2598a6c84031e8c1e982011ae11e8e6bd92e3033a35fc1e98d7100ae06448c286ab07061d7403b800d1ad6438c0d38d68860f01e403d8d73235235f20cec3d31ae202cc3d18cf5033a36141078d6f0cf21e8c1d78cf4833b1e8c67a8d6d07a635c45dd8bb905fa35d413d80d703390bf61d980c1016602fc15b8b81089a0c1c92a419d8f4633d41d980b3033a04d4038419d8f4633d41d9819d1b0646b453d8077001a35ac0d381a91ad20bf43e3419d833a06bc6b4419d835635ac0d88d7907a635c40ce82fda0ea0f4c6b887a319ea1b0c6b781c5076602cc05f8203041615b40388d7517020bf42d44a7b8f4633d41d983d31ae2015c0c886d31fce29ec66c8d6894f702cc53d517382a601c266ccd6d07a635c43e38c8f035224bc6bc47c78322438a3d1c7c71af206b40d48d6d1ad2323c66c8fe70f4533669ba8d850f8e35e40d88d83270206b46b481a9191e35b40688cd9235a35ac03b83d31ae2015c0c8820d1ade45cc36951ad881e102c6c3938d1af945ce1e98d71017e0a0413d938299b30e446bd8037235a45ca3e3d3751b0a0f4c6b88191017e0a1c3e38d69034e06bc6b58d831ada01dc06892e3271235d49c58cd90dea4e1266cc3d31ae2015c0c88cd90eba35f42078d87075a4e361b19186a7170d045c0538987a64e1e1088d70a70b070428b8d808f8f4b8c0c8812707a635c41438191018202fc36f8fe7046a1c1c10682111ade35d45d08b8104b60d046b68d73065a034403c81cb21be1f1c2b68fc31b0d4e0e6b98d7504b62e829c0c1ad196d4df66748246a6eb0f4c10a8d70a683035c6b64c7f8afe08223eacd8521d635ba1e9d34107a633d497187d487a731fc2bf83d2a6bf04fc6c043d3840e047c6c283d31aea08646b79163809207ec2a1923898ff02cc05f9041041235bc00e802b00d24d946c282191aee35d417b91628fab02fc67a87d5208235bc9af8d691aee0b8463f47d58faa15fc6c24c7f98fe35b29b9c28b22051f566bb82e51ad21f546b653619b0235b409f8d69034e061a971cd810292) (q (ReplayFast.packedGroup 6 0x73638190de806b00d46b6419d97762ee48aa8d76814315b40078d85033a028461f81cd1afe333420982b5020214c20e6c19d23d2003c6c2819d01e6361c2b680a1187e35f40028cf51ae635ec0d2c5b5084a103401b839725d243bc2a785a681430e440508d71001e36140ce80f31b0e0a2409683ad1afe35ec0d28fc5039a35cc6c18079070d07360968fc51ae6001467a80371afe08046c080a11ae210240e68083018a123c1488cb714f601820e6cd7f0d42146c6b641a5883e10646c18d7d00f60e1a0cec0a11ae215b40078d85000a33d40ce8a2d056e361c061827705220a346b98d7b006e06942d3838f187e0d6c6be81cd1afe333408085d107fd0736206800519ea08041cb92a4834b003c6c2800519ea0e441d68d7f1b0208042048a7b099635b20cec0a11ae2003c0028cf500a604b415781cd1afe08040ce8d7b006e06946b980790502072c1c38d83083e031403f80831ad635f4247840506ba45fc6b443879af636041c8800519ea2a5421941a5825a0e147e2419d855e003c2b680a11ae207346bf812d187e067420f8c8f1b0635f4202807b04020d040028cf500a60a249ae8d790cfa06948958235065906760ce80c4839b15b46c2812d08261a3c1d6819d804a0e3a050c56d025a0a3c866828f000a33d43e380a0801f221c0028cf5025a067410a800f1ae235dc8cb82e11af60e746bd8d791b0e107c20c8413070e360c1fc92e914ed0676443812d05260732007c00519ea085410d8d7119de35ba002c00f1b0a00146c3883b1aea24bc2f3800f1b0a00146c3883b1aea10d405a90410339179e0078d85000a361c41d8d750b0a06721cac395243916060248bfc886b00146c38421001e3614443812d018a00146c3883b1aea003c6c2829d033b084c6b84005801e36144438005033a15b42b78d7119e635cc21a8d7f040210242c08d6f00920744820802d016a0d6c1b1857b1af635f41c892a48b03003c6c2819d0ade35c42b68581016a4d441044581801e36140ce856d086a35fc2b78d7119e635cc4438d6d025a15ec1c88d7b1b02146c3508419232e4d522bdc06d19024b7a21ac0e51f710e7e6ba8d6f051a4dc2195c2b7049208c20cec00f1b0a067420984191afe35f41958d75073e0e1c3628d7b07f232e44849123072a29c21cfc19d082635fc6b6841f1b0614642958b468657067415180b70186003c6c28213043235c46b78b57070e19e20cec00f1b0a221c002819d1aea084c10c8d711ade01240e8802d06ce48e20cec00f1b0a221c2f58d6d025a038c7e29363232e35cc1488d7100f2072c6bc8057033a065c1d78d7f040608043818ae2801f16046bf8bad1ad2003c6c383b10af6461c61f802b0da635f48e98d831ae220dc6c0400f96fa35d49338d6d175a35a40ca83b11aee321c6b8832b00f635f461f856d001d0cae1d88bad1ad20cac6c1839f1b010cae2c08d7f040210245d68d6900aa2df46ba92671ada065419587411aee321c6b8851908620f5c2f384351af9179e5be8d750b0235fc5d68d691ada179c6c04c8797762ee49b282dd17312df607183b100da007c9b28b7c8b030ecc072806d003e4d942c04b7d96fa35c25d6cbbb177235dc1d8815322e601bc05b848d05be007c7f24b579aea08240e8892f843235ba3e3ccef1ade1f1c21081db043636120edc1db18fd1f1e3e3812d21991f2e096841f0f960a3c3e390cc8f972eec5dc8d75091e4c346b48cb719b21aac1c182090536049c0d08d788f8f35b407387a39afe00d66bb82e505c235a401a8d788e0f0b940b045819d2e35c22bec57d01ca33d42c08d751b0a105c9c380b516ad15f66c285811aea105c096857d1ae208443d18cf48afb0a742be90cc8b03361420b8bbb1772039c14983ad089204046bb80e7170245542ea82b682031124272844c81ff039c3e340e985ba35da050c4131afd00160988d690b0203ac0028403083e10642098d831afa35fc0d1807b04021a5a002c01b014200146bf80e9249233d2074c0e91aea00a4050838f042235c42bf821d1b0903a60028d7f005202841c78021025a0404073868f0f8e3f2a002c02901420e3c2b681311ad2160410080e91b0636041cf8cf501fe2eb465b83a11aea1b7c7f3892f0e0e1ac46b88061000a080a1cfc39f027e35b207fc131175a3f9c65b86b119b103a6100802901420e3c2b68461026235a42c080eb17762ee40d184070d2e01dc0078d6b1ae203fc8c740a182621f2c7f386b101d233d40508d71125e35d49a08c871afe32dc66cd341060d321e1d68cb71b0a44cc6bd492f804e04b4080828f190d02860748cf50f963f9c358821119b235d4050810081d31f2c370873d072200841d78d6d1afe35ec6c0851b125e03a46ba810110764d6a66cc131042a36141d68cb7060e35fa3e5c1311ad21f2c0ca8d6c975b04c46b480eb196e04923e5c1311ad203ac0944101826235a402a858101d600a40808293051e0a441468d871ae235e46b981a100f21f2c86082011afe33641d68d850ade437c38383af0dbe33d465b8bac99b30e3c2b690dd20ea437a080c1311ad216040758029004204b45dd8bb9018a1a3c9b180c71afe33d46b6813d032a438c3f38fe700ee00043588d6b00c203fc080839107463f946c24c87906a361c2c282088b03321c2c093731b0d16066438277004e) (ReplayFast.packedGroup 6 0x336e03a924299b3069c82f416fa06e03dc333807f00522cc40c7829102dd17de32a85f6999f171485843258b8a0c925f7c62d17dd2f4e2e58bd2949318ac93842cb83b20b2a4eac01b13a9095e2e68256827304ec09c41658cb6059200cc019149129e632c8a78998b13948434cb98b8a419a531c4d114c532de2688fba994f0b1c97d4c8f89c24a0a643c04f20311f9e10482770fcd32061748b9898bf055487d4c5d89ca14cc33583f6985f093493f4c15809e48146544c138352326a5fec4c11fb50a6614c8bde90eb04fc43a4beb89ca174421e83f697d30ecc897451d89ae0ddc24a8c2e896f147425b8425076e4bfa5ddc169177317549654bad841233bc2a385649727074c78f4b7f99e60c5a5bed1b1258e1ca25aec1b9092e446a5abc20703c50d6e34584e718ba0d6a3b2c1050ec92c067ca827495c7136495c4a958c4e47aa53dc5d5219529de318911694e3058c6d24a6d96d6176c5b84a55882e11322b9c53f0bb615ca525c1e903d6278a516c07917d10bbe17782f105364a12503ce6f1c5a04f469549cb9da20c1476e49c78a6e14024dac62b1829268e1628c20933b189c8a6492f825e4124201895d1bb523ce0f686da91bb00f41bd924101111b6e31686db0cc21d7c39788dc91e317340f787ad203e237640d8556907741cc609483789aa18b48cd483593962a0c1b98ab48fab135c97a47cb832a06f23e3c1450fe91e8e15f899c8f3b12440988cc4806b103401a47619aa60f7c6a847418d16432a2c0c25b0b0113f6205851709f91cee1cd91f321ca132a398c1451172414c3fa46cf81de1b3a393c18b0096062238fc6990c06155238cc0fb24751c1628484130a551c06279879c8973133c2798ce309711b4e9968ac0886707b421982d88d4312545f545eb809201ba2f3c7ad203e42f42ab457d83da0afc86845598c5a3e3a298c5311dfe3b3c1068d668a6334c4699821b1d3114061bb917c886b19b42004433a0f21562201c04f009205721f7c8f311b904060808da91b32092c6d343d38cd60d4a1e0c43d1fa10e7e0d59034870f0b14645435b8d160d52195cd611aca19f46a7432998be3872183c4b505a10a562e98568847f03c439342018baa05a20edc9c7247e2c020e6c65b173d069632a862b134506762ea8a4a825b1884176410182023c1c1278eaa8203094c1268e9e81d319b40c740a181b22dfa01ac35d194d003e1fc85d51fd2137c200400581be097466740038006001467a800f1ae209ec1438281041a35d46bc8d731ade35dc1a5819c801f35b4001800f0162001467a812d267635e413e88f10f4635d2001c003015a02846b4800f018e001467a80351ae203a46b6813d1af6418c8c240e9801e001467a8d7f01ce08446ba4035801e001467a80351ade03a46bf80e7042e35d2074c00519ea101c2048d831b0e16143e5403583a2003c05a800519ea082401a8d75043a43ac6c24035801e02d409688350b0a361a001c0031ae24cec01a4003814235a400780c7000a33d402982111aea039c6bf8d6d027a0654080875d0d5603a400187e6820302846b48d6d032a001467a813d020103a600780c7000a0f4c67a40359af203a46b88d7b006a003400080a11ad2068400780c7000a33d40d28d7501ce35fc6b68397027a29520d2c035001a02846b4800519ea35b41a19168806b02846b481a1001e031c05a800519ea014c3ae86f5034a00d46ba821d042e1f520d2c0a11ad20684007800519ea35fc0738d6d1aea0d0c8704035800a00d467a40e9814235a46bc81a1001e031c0028cf500a603a41088d7501ce35fc080875d0d560c1a080c00f01ce35fc0508d69018e001467a800d21c63f9c6bd86b1230903a600292e319e9028699e8d71039a03a400780a11ada031c0028cf500a608346b78d7705c635e40cb82870eba01e46b9823f034a0d0408041cd801e4c8c05041a5a67a35c40028cf5041a35bc050819d84b60ad2080d33d1ae203a439d8d6d06020cc46bc8197065103a6355800f014235b40738d7f018e001467a8d8102920c1a050c00519ea35d499e9386801f003c0508d71000a084467a40a1833a03a46bf80a1052a35cc14e8d87000a33d4080857f1af630fc0d28d7c833b001467a800f014209dc14a8d7301d235fc03c821d1b0a001467a857f070e1f2c6c140e9801e001467a80e9043a0eb46c240e9801e03a46c28005043a33d2074cbbb177215fc5c9836701d22e5a050c0a11afe04b420980c5004a221c6c2857f075a2e4a050c0a10203001467a8d85043a003a050c57f03b615fc09684212199003e0028cf51aea003c6c281011afe02846b8828f0afe1f1a050c1011afe35d4096832b014210242028d871afa0a4c4da40a186b606746b9828100f2001467a81011afe08046ba80a100a60734860435b9aee35d45038a6c865706746b981cb0502001467a8d77020235fc1008d7500a6030c201841f083210846c18d7d1b0e0cac5ae81a31ad10cae03c912b0e320caa0cec00519ea08341cf41019aea04b40078d85082606746b881011f8a35cc0e5857d1b0e028415c82b5052209246bc90df0e021c14864871f04621cc46be8d6b1b0e3fa499c84ab0a02360a0cec28f0afe4332080c00f1b0a104c1d6857d1b0e04b47e28d73020233341eb80a1033a0fbc6be8d7b081a16d41ae83c10ec2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ffc5974f8182f2418a7bfc63b0aea0e249444f7d89aa4aaa7bdc4d709aa2ac27bcc65120792d7e328865316bd3dc619c80c488bf117c2a44f6f92422a927a8c137253d2746268845313a244923e4ca890f913d1e04c84ed031538c624e8e309e6b1a2c1ab435b9f3a0d6c69944bd89da12f2674cce904893cb631490329e271eac3ab911c9b5b3c4c79683df07b236b2796cf4707ca36ba3b0c761228a0f641f28cf89e2736c47a883e31e9112be257826e9e2315d467548c186ee2302784ca7b011d3b6e92a852e9cef17145524e55868a089c15190a69c8b175462b4ae395c6479a25ec09913ba06341db84bc9c7f175404c82729c7b0ee43cd49ab8c6e26724a0c941263a26aa54fc65115552a162d4856485532a141548a9e9c77406c2914691806e03443484c19a38a306411d90d299ef081c2c347618ec233da71ac68b06b138c608490809c4f171c8354e1f8baa0f4270dc5d107ed374632a899c9b93168c8fd4db9863e47b26d4c5d3173d363e28190b29a5f19548894c4d8132175413a4c4b8ba627aa28ec5cb0a3930f62e585371fbd30de10b8d2e976b282c2138a14965b33cc8d94a4994920b4c303860d186d24662d186470cd619b462548ff8cbe47923f9c5a314fe31323f3c54703a215923cdd0b90e1330f42ca46fd808e01b2370c8ff12311a7e2ba8cba8b0705540c745758aea165c2cd8a9c8aeb391455444bf96a648a457f44b18812103c2068f7c81b701240e880db00da02d4820857b22c50e562e9827086ff01d403d8d8e865b12fc20d8b2c855b0e1c18b903481b715ec06d90cd02aa1fcc08f81d10b062c2c37e4235931a0a9c534412587ae0f4206dc3951ba207441968aa319e6012410480b500d207ec2a7813504ee02ec58591810fe6047c1c881e503fe01640fb82490ba6442c1d790bd1eaa48e46d485351b723f5407581632672049436c86df0dda1a7c2588235055a036c7968e771e123cd40d080d900f210143f342ad9ef2385c7bf804108e60d741bf40db81b60ab45da859113ea28ec3cd8b76846b3e247448f711e7e146c1a18234896329b43708221176a1c2431b87510ae90e561ca832d0092074410480b500d207ec0fb85d31ba233cc09a80bb161646043f981e522160ebc85e8f55247236a46dc80eb14da058c09290af0dc23e1420484b08dc316445da4395865a01240e88209016a01a40fd81f70ba62a8c679813501762c2c8c087f31e7a3dbc7bd8e1b22e21b8439e910b075e0e0491c8da91f1a3e1c6e48db9072a2ff47c04dd183a20cb40248209016a01a458587f3023e0bdc2bd86fc9b933e1c79e8f6f1c363c4c7c580db01da101c7884dc5854e262a045c40507be10b489c808a9aeb3e442434d19972e3b6a3f9c1d1219a15ec3f9916303a20124104812b03f602ec60292388fe715ec86681d1065a2c2c3f981550df91fce2bd90cd065a3d540e88b0b23021bf417b92390c3e12143f98d751a3237246e583431b8935d67138e4d068638f268cc0590af60cb40e89181219a3d5402481fb16161bf417b92390c3e121455187f305ba082405d81f70ba636a4081854519e637447188d1908e635d470f4d19a1623462718cb0f0b222c626e8ce3b1c6a11cc2488bfd1c622c4a3f9ce3f1ca21fcc6e84e3f94be164453347f394be299c2c887f31ca92ed652f8b6d14661e6c4f446fda00a48e2196c57b0b0504460888484846b035c0cb81c104421bf4385870f046a407c3f18bb5065a1b2c2a089f49c6f11cc020837e9c6338c471f85b51c6d435e32c862521a71194231802ca19b15ec0248069016a41042c1c1d10b0648e285ec1d1161633cc63550b18686392a844ca5b0b2e299a788c1a123ad12c602a8f3b1e223db406d84b0a10f01240fd5079809a07ea83ac67d113141ce2d1864ca0db25dc5a65067883a0f42831c465020515ee1d893650afe00ac2bd80b504110e5606d8394a0bf02048df5053816603042265045960a3f5249cc499092a24e21ddc1eb0775286620491fe830f061c0c784e114314066073844ca00719cc335853294db29b45bb4fdb8356106c81b8029233d3f4604c85d524b53f2e0f6911f0b1a4c0a7ddc1e50d9512b616484ac9f7318e4279900c95f718a457d4f1fa006305a783c627228134fe2cf8d3e9e0b2c4c2e38ab49dff3acc78d820b1dc93a7e2a182949d3314242964e978a164b4267fc13f19fd398614f833e9c930d1c8ad85409b5336a42b14e258b8e26da70ec9c50936269a6edca350b8e28526dcc621240536a660281f50ad5369e1d685628daf1b5c37c4d999cc20c147824d85817625746c24d8780ee12cc20582a09a3334640a98e249b0b41149804697881a1a5a6c1c0e5269536062818d7f88ba12426becf9319a935ee31082ee999f0afc0f68cce9af32c6c26a8b549aef19fc1774d75868639226b9cb730b8a2d8a6b8ca5b0b8a2982143c8fd0b8a2412141c28705063b426b7c1e50f3535b6281852c8223044408c802c95c7172c57145738c7215ca39dc0370e7535ae0ca906c9ad317246dc4d618b2e4ab26a8c19521c1275601389d4811f153c047444f8a9e113a6a7c3d926dd29560738a549a671a2c86b4525888614aa1f9c52507e528de0738a3697f7136c5fd4d3180fa468267ac0c924ad310e2088c42804b10741144019804a0062671c687239d) (ReplayFast.packedGroup 6 0x25663288958a05f29b481752038cda062a8f9d1f3114d47fe2e68b60a3e7173447e51eb9e723be41058ecaa3d31234178505b8cce196433291e9001518462d591ea8b6f064c0ca85b720b618428f5c5750b61476e0738e85882a1122728c20d1de9117e903845f0059382e97492f91c15120624086730ad1355e7428d57027a39420c3c0e9030e0d5a76cced911ed44468ed8aa49db3109c46a4cfd9aaa33f41f28d5a9d2b3b940a08e2c986f30dc8888d2304223aa261bced9186e3a528f4c4011889273e12d89cea033104c80c47098e1244fa8f3c0330062000a6accd5f1ab216d469b4ba381ce2e8a85fd0bf12fd476e90c8aaaa3af109c57351d396160bc2869d1470449360638582248dd31ba40a644bfa45212fa5a8c12f1b0112fe25f8a8294df19642708a76923729bc48d44e989d22d424bac17b09ce25d439390d2a39f18dc31a89bea38b313471f828d26f91c7e31f87d9225a1eb438f51bf810240a603e9028a35b182423e4bd989c205ec90b442b88562f6225ed057020a12f2847d0fd1a55417629c908f227d2c7e78286dc95f30194028459595f241742688b1e82af30cc2ca8bcd050a055a8d4c5c912390fae1dc83eaa27b174489e9296a3434504464519f91f22612862c5432189466e4ea817b1651465e139925104e946168788c3b031d45fe08d8113180945f61088e72a2e707b40f58910a2e31724498515b8b8e2352847c1e512713d4606c8f5096f303245bc50458a86411260cd08f18313c262768f08985f032461741bf81b206fa67bc54b19ed275601489d4a29b1514676437f80ee0dfa25bc4cf096d300626a8c009fb3194c7ec471f8c521c7a7eec4052549165e32d92088afb165c2be4701899e1c02350c4d50d41286613f8a1896f300f45bc4cb1833e482a5d6c28f175913f60cc84fc8d9f051c36740a18332028263bc65919612f4e1d189d8837f06640df401780f6005a49fc6571fb924d649a893e92c7173463b495389b22f4a49cce3f12c6277249ac9351272127c4a94097803e025c92d4abd957a4bca467c37506e6233a424c84923a14516243899c894b126425288e4897f18ec25f446b8c4e14e4663846b0c1d450624c84a511c144e651c91d095f3417457c51339f8a0c5a871d057186a0d7c65b50818cd609ba537c4d114dd41a64458c3310fd0aee13282ba9ef7476c5894b6f95822bbe2e38b3895632d342e38acc8ffb1ff44ed4a1ba5aa2ac42698aee941f286c26c8a0e96a3187c8718c049697114c8344ac79ef6420456349039622127448149598ca6256424a8b50937f2c4424a8b4a93632dbc4df84d9136144ae027802ca2471d5c9944a2b9456135c50744778c0a11da2c3c3dd0b0d447e1c382f4a23b04540ae50fb99e643ea88bc591161d444e71289eea21b00b46028b96a1bf2d9c2e38adaa0631184818504d83d2256a7afc63114f2151c7af4fb189ce430a7bfc2c526513df62e990c29c6349b45d34beb920a17244534a898ca2194c5b9459ba576413457f4487890e193c2cd4a6f89b22b022cdc4871efe189c2c8859b161e27a45b686510c6a29bc2e1866b0ce617442e98adb12fe13640f48bef1fba1274519890116fe0c7c3e44a6f8c6a16444f48f7f0b1229bc480849d021219047189261166628cc0f284db02f64a5c90f4a6f94de16447bf8627025e3604599845311d22b6c54484ef1f622d9a544c5891faa158a474cfe917d5166e2cd8f7f11d22a242e98f7d0b360e2454188c9155624f424e810925d92a262cd8a891efb0e244d34a899efe16242a188e90b360e2454188c91556127408486351ef923a62cd84871efe189c1c4812f15063604546845311d219ac33985d1154a29cc5448fb09efb48342b2483b9952159a3c5c48b0a59121e243878b263216445a38495161d1e2e98c84871efa1e2c0f284871efe221c2c4883b02d23f840fa90df209d439607a82f48f173dfc2c4848721ca15ac2e1878aa207188481350df8052007c82485d321bd43ee104828f04dd1e2e2c8878b16d943be31b8b6ca1cb164458784d5168d2e861478ba09efb164448089e9161e3df45a3483b8b2228cc4f4883b16d9418e5b385c912fd2a4e05a80c3089529be2cd85911541121e1c484871efe1624383c5432461121e7bf854321de2824824870708aa18c444385890ac6199433984868e0f1c1c877863b119607949a98f7f0a8616242b18ced0b862fbc2cd8a6e8e0f43943398b8b071a43bc8728f7f0a864d4c0f285d10b86189c2c487070b0e443454982bd058a28e41688ffb0b36418a383d0ef01b61c1a877c58912123dfa872cf7f11d3150c2c48562897f127c25f470791d21c1c0ac50e382261212870c1b10a21437e4438589180a158a86ec13105e92b0e0878ac2a1b74b6c24a858e9cc306a47304e019a8e38040a18e7aa19b17ac2b550458a8a41127fccff90fd542f62e383b925152dfe1628b7ea163136c33a4b7f96fe2a4a832d0652509420626c8af8a0d71174969506394de1a6280dc0b3016e144222bc6330cb2115c31249df9376135c4ef500586760cf40624b7b85da0bc419d8b7a9fbf09bc83c8270890f321c2434f8d871215d27c5c31f22862a320a5cf990a65047e08f814a98e71b2c63984f09f0f04148938c6923392fee17b835a879b14142618bfb23720f3493a4bff89e6)) (q (ReplayFast.packedGroup 6 0x14aa0a5c4e70ad219ac17f8a59067a0cec0a542b7a626006427386271c6204bc59e870516fe0c7c8028525268a13bc08287f70b1611da045c16509ce0144318863b01160e1c2e982950a8e40e42bc810f02e30bfc1a6410f852a151c31085d30c7a3014087812b02e20ada31ec093022a2be22bccf5f21f50e1e045848710d1078e27381e3052a301408a863c83c70b140bb810f02563e6c081408b80a200640b283910a26121c318863b1c6215e412485d316ea078c14a861f0a8e151423682ff1d2e43ec0988eb31ea63d2c096802d00860cec0498f991b663d64067808a83c7139c3828b7f200a02347d4827282cb18ec2438165122e078c1c38dc283c738c40f18a392626370c3828a2109de1e3c2c590ef1339245e0b284870c761214434ca3926264744424ce31123505960b285d30c76494a31ec189031e05dc0498c0482cb24ec243863b0af205946e14579967a4c4c48d91d0890328542698a2688ef3c1c36e87d9122d044622a811088db0bfc22d44578c4e115c3ec863d0bf629aa22bc77708ed0fbe32b865314390ade15b82f4870f174c9448a84869b43ec22d812d035a0ade59d81e704dd09161908a32830f473c86d818683c7485c24c9110830f25644ce4165a51249c208cc0c32059014608c890926320adc028816506960d6c2cd81e300a205941a5835b069a29bc15b8331090e0b6a0b2c1e300a20cc40b2405183c6174c12282b70b360e1c0f185d3090e0adc0288245030e0d3c53782db8c861f643bb88df14724744782911321be115c5b78ddb25560afc2368abb120909163188fb124ce3cea028c1e3070e174c08c86310cb645ac636928105b6091400291550ad606041d88050870f078c2e9826f20fe09d40498cf3048a0a5431090dd212d091611d8f310a8a0a520f1c1e306720cc419b82b70232121c9898a3907de3e747cc877483c7120415b8119090e078c46f859b070d078e88c8e310eea110c5d0824503c6129666c911e89033cd40b48a39056e121c98983ef91be0fba1c3d31306a305a489c42b7856e174c17b8631025e116c2b442b782320d4419b82f70c6204bc5de845b00ce15a415b8b4e86a30e1c1a841658ba60594137445b8c3e18646bd438785ee290c815918085b72cb46364245a2d631b4146868b2232139c0a54165852a151c59d4119823205941229319097d09163ba91db1a65059698c816483fb150c24041658232121c31d81fd0ba609d40b2908b012601b48bf41fd8232121c31d81651502232c49a8169140a45fc17b83510456408c0fe8cc082cb3cd46999283063e13bc3fb84a4823318ec242811905b6059426e824501be026c08d8c28848b44648c48169178618c41228b8d19b2116c1c3816f1aed0916275834b0316063c08982ac8233059416d868b09d618c408c82450ba6430c5378b7500160d2c16b42db8c760b6c242c5d324a5115e78290b722250b6e9898487048a05a446f9138848b05945d1877483c7139c85541df91be47420c3c5690ad615e409641659df6150c14a8efb030e05940b4863b0a86121c31881e324a619940ef86c908aa2664242811b0489078e989884882cb13ac2a186311c6a3e7479a82db06620ce417081fd08ae435481181650cca078c33f845b0e4d061e31d92530cd60d6431d8efb24a621a40b486730cd6199417b835705b60b8433f8f9b186e408c61d818690d319cc33285430c6238d479a928305b60cc419c867f1f362ca453c90349093412c434884882cb1a2c318867524ce2dd40b246c9858e2d5a122c38b0059077e0fe86c9048a33a40ef936a9e772dd40054efb8c763bec2d484871ec13bee243863b0b523cec7669271208a0b941058efaa5170cc459d5289825e41126c7c4db1b1d4a0e17b8e34a4ff04bc0ad517f91962ef617b8bbca2f3135c54a4a5194a2274c69789b6a2c313ac14a917f22c12dbe782917916dd425e2e98547180a024c84b51d98b8e2dca85bd0b723b218f2484c59f1211138e07182748233138c071807100da046424452759d66351c10b8f1aa343174c13a51418ca62b9223bc4770db93d7e6798205095d370e8d09141093a2a0a543c63114f215147af48cd99e6370a252c4a5150e127446652718b52159a933c68b21611b7e24c91788bcb179436f51f5893a2b8a86bc97109aa256a1f7c3ef23a126ae60290d687df26ac1f741e383c6189281cc08100fa02c405d903883c7078c7c8425f84be3cd26e2cdc514cd095612a91f511f13c4e789913ea4c70ee494742bb809a0aea92bc2af029549562e58ab4987b0ddc61e5251914e173c46a4fd189da3f42914d22916893f5e0f08fd6a4932dc42e28b60a48743a41ff4ad78b12481a154cad705511fbe31487eea4830ee42fb523f8b9e2b9a38cc02d0e3203d42484ed9968a172c5664ad99db223224a7c94f15b1240e4d58a9512053eae50a84d9143d307651784d5143d2a6660e8b2509a22bfa498c9310b9a296a27acfab09ea2a6291dc5cb0cc138ee0dc8e3a95b32b642e7897ca3ff47fc4c548c19186230446352298b9a25c2742ce850a59487e58c84d1167d487690b84d520d9485e58d9215a42a2c4a880c659220148365848b60a07b17f481e4b098b962b9a56bd20d16120dc41ba8ad6a41b0dcc1ba8ab6a417173498a520991aa172c47e50b18cb242c2903c62924c5) (q (ReplayFast.packedGroup 6 0x8de1638fe103e6174c2ce857926860bc4176823b046e04cc19f4a058ba6465a4f0ccf316160c5a30cc6310c3e18642a2814a86a345341a88fe1005a07d494b414b92ba052c01649b38262213c6c282089363174c2a381f30ad1254630f8bc11f21253e279901320ad252632c84df1c89250661a901120ad24d6626805092432dac5bb8b3f15ce0adc5b84917a2e2298248acb35165113fe27684fe922718ac31689c4920717a45368f3e91a34a1c2d28eaa919f0ad42ba85ab1d55231e5a984d5163112e622984b8918307b462348b39292276a44dca5709aa291a43ec2a7123921a60f590a085e718bc83282f286730ce409982f290a307ac0f6889a909f0b2483b4849a1d23f023eac27104ea074c945435586720d523e1c6570ca622ca3d0c62909b230f23c7c5cd03de481a3c5c4ef23451d965a991d715511c7e03e807f09da0632382c2c50a911b7e90889ee8d9343f433c80e508011a8e03f808100fa4a8c139469d9676477c1764695988e27ba348c3811b0918f63118d188bff407c193851c8bcf13b49bb45bb819627ea2a5c177063910fe21f90248a7b491c92d453b97c603fc34e819c822b04544f04525a562271228fc02b23f914768928765061513d64578f9489bb06ac76d44858b9a247223ec3750dbd11de62d8d7d0f55055e1db815688db0ddc23e44578582055a22ac5cb06ee189c38f85fd0bf640ca0c3c18713c510ae46888db06e2231a1dec8cf11810e1e3178b9686a300a481842ef8a961b2216dc4d112a10ade32990bc8467067c6c341fd81b20ef20efc35d1fb9061e2e589b6825b1efc2dd4107890e04b40838187186205c62e58ae8825b041c0288b62820f061c02885410fb21eb40968107233a077c0b89179056d077e8ce8b4522f22b520b8cd61145d041e98c8051025a061c0b8919d060215043f087850fb21e243bb87ad0c6a077c0f68233227e15742f3853b0a7a2b2c5598851109e0de40828473020e441434a82db0dde438a0efd19d0c6a24842a087d90ca2097c589417180a205c456a8b0716b62d149168b2f09c2466a0b8c05115aa04d40288ac706822c1c2a087e10f0a18d45a2887f10fa05c424a87f70f1e147c3d084f50516065c215417189de2ffc5a2412d8a821f64193901f030e05c4028812d233a07f417781df14610bbe273868b224a04145d8818902c60c2c18f8f3504d22e7c30d9198825b15043ec87ad0ca2061c09682ef06a2097c15b43519ac207b489f8a1c85df01448ce8ad5152a1364583412d825a01448ce8c31030d04b6028919d09ce18d4328812d23360bba096c05102e2467431a8651025a0bbe50d899c825b3e74273868b025a44140bd92a3022a25bc1348c191e6a1414351425f89b2097a16dd2c5157d0ade6b081ed227e284a12fc5cb25b907f634581cd03c70cc412f8c6c830f27dc028863b18ca01440c391cb263226c454a4187830e26dc327863517f627148fa88b0830f01444f1417180a2078c0b88187129e30c20c3c9f702e3078c0b8818700a22b4c24385410fb207b42f381051851077e0f691750bcd061e0b884870a8244b431384dd14a105c60f18051030e121c4c78ad302e1061e0ef84870a821f643d6818683bf121c2a087d90f5a18d448989150b962b8c0ef849d17f6226a0f1c05116c6121c02886510c6a15043ec901f12f22b4c4f1899d03c62ae415b41e380a2078c24385410fb2407c0fe41e3890e15043ec901f03c50ade51588ed157907f60f4917505b1078e5698a95143623b45078ab9136613644e041df8a3a0ddc370855c830f42644e28377136d05c66188a95122a13644894165893e1f52096c17b191e44042778617183e1fda08bc1ed13dd022e98f920b262101460288543052a0144045845503f9043e26c849906e2115a045c0510712022c0289313090e043c51c8117109212fa08bc627152a1a644ce8ffb0c022c6c24c8940821f150c32d82c502d219fc27385690cd61e2a045c4870116212446f408ba6260d449898e31167a4742028c165022e05942e9812d00a218c431d808b052a40e42bc86210a8e043c17f846d05da04c459d8c050257024c139410fa07204ac087408b830e0594096808b02e2166a0c3c18702ca174c096808b00a2121c31d868d14de0a5481c85790c3229dc16d812b852a151c310861f0ba618f4602812b1c420bd40c18b3b04e5061e0b2916b0c76014404585d3025a0e442f4868d14de2dd42bc817105fe46cc14a865b14ee174c7a58eb31ea63b947b1835d038a01ec20680570512061c0498185045a301473d8e011a8e03ac34841879d66010c1398db306260f8c73187c31cf505c614a861f22d60b1431e8e5f1809059698c808b02d2121c0b288df030d059651c931303bd045e08b9160829704c4177412da63218ec0458487090a4c4c0b48a39097e077a045c64f00a218ec045814b025a174c31882950a8e05c2096c08b0296014431d85d30c62139c84182950af20bfc236812d02623014049827306262ca20a5c05102ca022c7ce81e30ba6139c2bc810e8117022c2439313029628e415b884912050ade0a58a392626059424384e71c6204bc15b84ef0a5614b47ea866b1b4d0ade313891b152a26742ff863715be2c9c4b4414b82ca0144243863b00320adc318814b0c3e0bfc2368a590676123c74b834d9f32) (ReplayFast.packedGroup 6 0xc2415688c903ba2a743178a9f0d12269c7848e7702123f1c5054309a03a29cc1358a97055a232451f81b909ae077454e85cb046e18a454f87e4855b269c0ee8a9d05f609ac54b8a9f09061934541858909aa39dc479426b8c5e1a1c15681dd153a3c2413542ad855a09ae1358a0a855b077454e8a730b96139c343823715562a7c5c591fb127620d42c4891b0c521f242fe8f2c846f0c7c0ee8a9d046e282c16283091192269c0f685331506042416c872b0ee60ab418b8aa5044e254c5e68a73076e2772156d01d03ba2a744d381ed061223242998a8302120b6439583c3147e43cc49e8963044e450c0b98177055914ce0ee8a9d134e07b4975853503ba2a7454f8e77171619b42668ad70c8d0c2616282fb184108de5558321203a28fa0eec237063e077446485331556308462082c5147e0c8450542379556077446485330ae643dc6209321147e2a841848639201a1fec400901f0e9a23e449e8237134e2c2c93f8ec3020a4494505457383ba232429985731346282a2b9c1dd119214cc2b98725134e0afc169810524fd15ce0ee88c90a662aac3a88a430c9a4c840ff8589154215cc552430989de2aac3368687152e13cc8598a8c83bb269c55581dd14160c2454b901d147e06e4466831f202a1d0c7c98be30a862a848888cd4919b0c2454b81dd1416407451f81b9058a2aac98c8a830212125c4a091ed15190c2629991c883bb14cc8e482bf0a6618bc54f8a97061228fc34481dd1506042426a8945200e2a342e1910083bb0c240ee8a3e86132aac15f832103723ff40848a8309d60c22299caab134e0be417d8a3f119214cc505832126320afc1358a83152e04247fe4533919a150c17d88c905f228fc4d38533152e06e45f145338a66233252cc1e9252523364d382f9119a2afc54b8687147e2aac49e82a703d231cc505865b154218e43168a5914e62a9488882b71f16443a55fc2f9147e24f40f482fb119206e455f8745203e0b64082810918522a0a466c5d31542269c3168aab0c5e233454b868704d642c45058a8d0cb6296453982b7154923362e98aab154218e417c8a3f05f623244d3862d0c5e06e44668645154a444429f872114160b1486584cd17c641141718317044e3f642e38bb914e52f8e1628aab0c5e4bac53c8a83151a042424b8940919b174c17d90cd15562a8431c82f9147e211c2f491110e42282c16288cd0ac614c42a2827b02620bd418f8347220e33525d0d01f0eee2e8255ec109150514ce2ce91fa86134c1c57e426ba39209ac17c8a3e84d7193c55589a7226a23245418109224a407c3a2872521b20afc8fd86870c5e31f418484f11986058c11382a3127a139c8538b2903162a14299852d026230341358abc97872aac31a8a9d134e39dc7b74bc18bb6171423b4ba383ca041a5d0c2d30c1a4b3225ac2a70969263e243898e973731e47d244b583d235a425a8ab8971b28ac52d4b7f854e259a13dc1f503e600b20fec1fd17c609ec5c68b7f17460b941058c1e971b04d45c683b10bd52e365f181fd17422e345e18bfe971b2e840fe8b8d14a602c46658cc91eda04fc72680f5173612348ae4b8d971a2e865f181fd0432084c13d8ba101b6307a5d0ce8f05ca2e8213dc1fd04f6306c5f18135054608b45e083569787082c5e14be383fa04d45f18a6501c6048c03881fd16fe0b9460f8ba3041e0ec45c64be383fa04d464a8c9717c63c9c17281451daa37dc61d8a5301ea02c41d8848d17363cac643820f1d4510d6335843497c73c9c09f8e329787084c75f41fd826a08b47a18145027e37f47208c3b024202d407180e51e820e446558cad0712123c246928503f909ee09a827b1e8605146fe8c3b076219322c3c5890c9907f678a8dab1dba3d1403a81fc84f72f0c2c38135071217aa0fec05704f607f25b7c58923f5161e5b788870b122f0c09a822d0c8e19b407480470b0e081c90289868b0f2dbc2c48bc30c8e04d411680e914a602dc05a866d031603dc02388870bde161a5b7cbc3026a2f8c2d08c3b00e22dfc07182e5183e30d40a28b6f04163af261acdf70416378a60fceed028a37aa5f1cebf17c63cac1058bff9dde3db409f82e51c992f8e5328b8c978704d41168bc300e2294c07483b10c8d2f0e09a80b71785265e98c8987930e063a496d173132e07a44964bc39786191c1d892df00dd2f0e1168bc18cda03a40c580f7177b4c649114ba39d7a05146f1428d84e609d414691929743378c09b8e28971b3db40a28e0896ff2dfc09b813f1c0d2dfe6e581451c952dd633582b520423f141394b6f9e4e051473a49c18b3a41c24aac95503d22702382c65b22d61c12121c16904852d962458fe496af121c31a899c856f134c15b4a598c6229625a7c62d22a12cb624581d684d730e413585268f7b10141ec87bc964f0c446454af9806e018486780d11ce12b1e5638af9113904e65b2930b164e04e40a28d0e964f4c2c67f8d0095f30a9c4534ae392b60a9c5234ac7854e22f2133c267056909561538254957f1ca449e4abd89ce09b40468e849577030c8b64a859b06489a271c22d09c601c2540c07101ca14ca535c66b0c8a15aa52cc5d11f41261e4c3922294a3121c3d74a0f80ae283a516c887010602048d2888e94570a9c4bc4951936225446274a2184760bba50dc5e90d81283e0e582811459)))) (q (q (ReplayFast.packedGroup 6 0x74c89540ab81423b8405580af1dc6101c18380c705421aac35987930e7a1f32150ce6f00620c1c17c40a1815e3b8c203830701421dc43b786af0ea61c5c35b82a11da6037c0718d9b1cde34ac01882f989963b92150c0af1dc609f413f82791dba0a846cd89231dbd0a8676880dd1a560a84774821b1d1a09847f742a1860e02bc77185891dbe00dc1ec835d1a9e0df410b8f1281430c1c0578ee3018e10b41ef8d9b01be4d1c7694063815e3b8c773840700c6366c06e80df1da6068c6958e6f015e3b8c18380c701ca014c3b8876d0d5e0284000806083470c1c05793471dc5018e0578ee31dce101c18380c700ea018c716805503460a82031ce6f1dce066403a80af1dc6101c18380c700c60a863ae82a10eda12ac21683d707be0be2031c307015e02c46378c7100a634ac07183530762018c75b8389070212340eb814a86a714ac4204307815e3b8c77283931dbd0be67f58ee085630e6c76f40e582923b92057cee5018e039c07280e11b3639bc76f8d2b00620e6c26580af0d5a1adc76980b5185e021c768824917bd0abe1898ed0815f1ab435b8ed3015e3a320edcbf317e219d20bcd2c7236104b64598179049205a409681791136307425a81da84ab0a9c0f4865f0fb21f8c38e901f09860962117c2c502f6450c18e831f044e0952096c8df045e04b42a184cd153218c4128817904920abc824870d17d90abe096854312650a4e31884fe845f08bc29d8c59116504b60bc824902d230746bc822f02f204b45a385910a821f6480f8ab9116504b66bc921d02f208bc32f84d5222e2c3c2a081db0fb208ac29f812c845f22cc11788c715321964318868909fe237a117c53b1532133432c822f18ae231a117c8c702f207bc1248169183a0afc0ed822b045e0c7c493422f845e0a8c17c83d2845f0afc0bc81ef060e35a20edcb1309aa2d320bcc94902f2076c46f90d7022a14942ca4179928a23b446f90d70baa04544a484cd04a205e430a866905260bdc11790a7189a24f48ef81d303f6179c1578469243a4a1c67842af8c264ada117c0990baa0ac41578f471f2a05d411783c918c10a4e04c85d506aa0a4c5d7914e85271f541a94179899a09444a288ed0cb2237c86b80990baa045488089a30526187c31091c503ae1a7485382af240608bc0bc870d0a9249e2149c8df175e13344a290d711be175404c8659134609444768293022a25244bd83cb20d62fb48a785e7214e477c95b8469243a23fa4d1c2f722aa2c024bdc8df13ba435a4a4d0d711be25144a48a98831b06341138be08a4b197c61885248fef121c3fb4945a1ae2a6446f894512c705ec7a34945928a237a4a9c1f303ea26aa4a2c4cd113630744a284d516aa0c2c4ed4945938a0c2c58d453b960e13545a24293927a0a4c29d493d989a2e4c8534095812a0ffa2b9c1f9056a3aaa261d31d05b20b04153874d0e1e23e439482250286065c8b284d522ed0bb64ae82ec852b301414a422f89da067411784c2822b045449e8c691e8e03dc13d836313b914f632d922f206d045649e85d322c231a47a380f70a7a04542b9453d98d23d1c04c84ed0ba614f44d8817b140924f604189dc925708ec047472598d204148928725203e43643a28e5512550c2e1908099127a1d1480f8327224a48dc185493d89e20a8c7a38c4d02c635ba49dc62b149124d681e8f2c886f10dc897491f886e067216ac2d524f61cb42ad89158efa46b247fd2871ed12236316888c919b034441648c98c6215a4332862489eb46bc38684f5122a07ea23dc10911fe11ea27ac4f503f1211e2f98070908b3bd479b82111ab5210e02287f10a4d20d626092128207187c3108102900301e451447c9980a33b23a8c4b3196114ce38681f688b311644f281ed123d11664f2897a855b06c464d41dd83ba2aa424382ad15550f0e318910c855b07745548bc3055a28fc4d381dd155215043ec901f225a189c31883c303ca1b2c505865b08b229cc2998fb10b8634bc4768a8c8a672a5c22c8a73055a28fc4d381dd155215043ec901f078607943658a0b154a1d442998a8c8ea3171c2a087d90f7e1e2427983b90fee42a460b831f0c12058c4d4831a8a67269c0f286cb11da282a22cc2ad147e269c0ee8aa90a821f6480f83c303ca1b2c50586310c6a13b42e88741152e05a422c8099150612fc600926108a604146158a8c8787077455485410fbe1da431a83c30a6a150c55091110ae10f0e0ee8aa9061324cc02842ad83ba2aa44238309055a0f0c18f832114160b148a1831902ee14cc02893690ba215ce60285688a67139c18f832114160b1418b81d3063205dc32d8631108e1c3488643c3855a0c24273851303ba2aa42a087e30e9a1f64193901f108a210c3d787f71c920d1413f840f0332035c4168aa503ba2aa41a282a3108e486447c893d134e1474505865b058a19fc49a81e503e607d416c8f9115790c260ee8aa90a821f8c3a68a970fb20ab44d3863103ba0d0434687d71f26407c5548309127a174c5378a8d09e644a450582c5039a0b6c541430983ba0d043468aa90c4e07a415388f919864c7418f8a0b057a2eec8a1831714e62a341138fa6855b07745e18aa884d7198495a899c846f402489241dda6322a0c1358a97055a23241848a3f0372135411b81dd153a18a454f8e770fc90c261358a9709aa) (q (ReplayFast.packedGroup 6 0x226029839b01a2416404440359dca3b9c00a8ee1004a37a401d81b10142105464d8ed11dbe0104239835d006a34ac029839b01a2022435586ad0d5e1d3c376837b07c6366c03e89ff1dd620041e28193032a12ac72c8e2d200a336201ac0251bd23b9476f84731dce00547708091007600d477580cd13fe366c03f83e322ca03bc72c4035804a3b9c0d8803b0142105464d8035213e19ea01ac0151dc23b442da8edf00763b4c06783b30d863a34641871b02fa0f6c01a40cf9dca3b7c7748399075e0772050cee5004a37a40488ee30a360284695803301a902860098d9b1dc6036477380a1007601f44ff8eeb03620054770841f19363b440ef8ede814300941c8835321e100e625583d4802b3b7c1b18419019e39640508ee7033e00946f480ef0072366c77280910fea1b3400a816b09560f3c1f88ee30e6239ba050cedf1cde00946f48ee5019e396407780910fea1b440c987311dc602840d7816c819f033c7718ee51dbe00946f48473008208fc7168e6f0a363d4211fc23f1dce130420d8083007633641628b7a847f033c7718ee51cde3b7c06c8515012206640de86ff0e7a0e4c3dd40cf8072243c6cd4039804a00ec0428e6f0072004c77380cf1cb206ac846917b17622a4a067ce6f00723b9c0098ee502da06bc05086d10531028637c823e80730edc05080251bd200e477280910076032c0cc851713f6004c1eb83af019d028669580c90141033e20c844881433b9477080251bd234ac019809101422a2c77140a19dca34ac01d84110142112c0128de9006602441eb83f11b363b7c1cd8354814334ac2898ee5004a37a401980911dbe0e6c23983fa80273b8c76f801307263b92009cee31dbe02440128de91dca248c35c86d1019e11cc3fa801301410d4e247815a860f38b4182c0251bd2017436c86b722de0f8c76f42e780ba38b214cc0251bd203bc0488ee50fea3b7a11fc03b211a10440128de90dde0d7c11f8ed31f8a0a444e5423f8326024406b81bd1dca05b428b8306839f1b3c76f416d804a38b46f480ef01223b7c3fa87ed0d99053e06b8be48243433c0e787bc81bb104c1d68fe4811300dc26540259dca03740448d9b004a024476f814f1dc639bc0bf8e590326144c06c81bd0dfe1cf41c9812102da3fac21683d91dc104860488edf029e3b8c0448d9b1cde05fc72c819301ba144c06c81bd0df21abc8678d2b0dee425401d84ab24de04820b6c40524da3b82012c0911dbe053c77180891b3639bc0bf8e590326037428980d9037a1be435790cf1a561bfc39e86f7212a0f5c772852b18ba0e4c21684091dd603340128edd1da20c140b684ab1fd1053e76f80891b3639bc0bf8e59032603742898091029e34ac01b80d1037a1be4357806107363b920a7c0891b3605fc72c804b01ba00ec20983af00d6053c716844901e2144c6378c7107e20fd477085271dce12cc2058cb08113022476f4121824238b2044c089019639ba044c0891dc902b62099130811300ec11f8e2d011202b401e80dd01220e6c1aa8b7907ae3b846d28fea815b048469540899cde08fc716803d01ba144c04880ad07ae022435d86fb037a066418340ad9cde01fc01e80dd0a26024401d829901121ad435d874f0df606f40568199032e3b9c76e841f21ce304c4ff8ee121464d9a14cc3e507c63b8c1738ee0847f00f404882990d76248c0448ee307ae0f8c7708feb09560b9c72c819b047d0b9e209803b21ce3b9c737873b0542112214cc0dd0a26024437d87cb1cdd037604882e70722037476f835305320f5c1f88d9b007a0a841aaccf501921f6a14cc0dd05320d4e772803b06a604846958edf1cde1cec18343539dca037417383af1c5a3b846958edf006e0b9c1c8809116f2366c0bf8e6f1cb21f7426540dd81ba3b7a183c48f1dcd03767728ee305ce0e4401d83071dce39bc06e8e2d02421cec69540dd81b2101c28a80dd1cb203c443a40dd82fe03746cd43079cde018c0ca8ee31dca024445c86f70d6e248c6cd817f0dae3962173c2e71dbe3b9469582f987360772173c03b0df90a861d78d2a853300ec208844a8123024473741bf80be0772072c3a303b902be067842f011102ae371814c812304d401d80e51a5602447168137214a37a2050c3e511b902460728d2b00763b940a281211bd100ee0488d9b01be3b4c0508ee71cde02bc7718519080e0c1c01d8aa70dfd00ee0488d9b0156037c76980a11dce39bc0578ee3007606fc1a182e71db903761f29159124502ae0578ee301423b9c737851901ba34ac18380c71c5a281c3e586f90d5e2be476f40a1815e3b8c76f80a1015634ac86786ab0706123c14c8e2c8157028476f80af1dc6031c06e8d9b1cde123c7728e2d0a3602ac35d86fb0f950a666b58e6e8347132c35886fb117500ee8c8803a81430284695848f1d2902ae05789231dc5028606e8d9b012302bc7718edf07ca3b94737851b00760c1c06389230d761afc37d873d085a02b445c813f00c7123c716403b815e3b8c773803b0a2a3b9201dcee700c6028477083630076366c06e80df1da609fc13c8eeb1da2419c048829913e500ee77380af1dc6101c01d86b90d7e1abc39e81a31da6038c1508d2a80773b9c03180a11dc20d8c05880ab1a56038c7698e6f04fe09e47758ed120ce0f5c7f4803b22de137c7468de9252a) (ReplayFast.packedGroup 6 0x86c7564017802a005c94b8051006a020403e803b0ba609ca01dc88700fa02047cb8101104100d601d8015006a0bfc00b929721f215ac33990230b0600ea01ac03b05ee00d201dc017006a01942b389090a8e186201ac22d002e15ac3398996802f00d400b804901b6008c040903b0ba640a491c82f72205005e1d78631002a01241c480170f92301491885630ce62e2c1c0866b0ce61994024802d165a14a40968b2303ca075c22e8b3d007624849898637228900ee0968b2326262dac24386dd0fb2150409689ed137e2fba01ac017009201a40588c050ac619cc5c58025845a261a00bc0db109e118407580290042009c06d8389009200541c283af026225743ce82f5063e06c401281350222019c0aa84ad018a401464d8bfd141209dc14885d304e2005c01a8c5d0606137c870403589de1fdc2438a3902c62a1c0c1858b006a2b7c31b896923b2069458840358c7e26743ec8ddb0bfe444a012c22d02460bfc013928b072a282200bc5e914da00d401280171dfa084c79e40259bf6374c70b8ddd004a384201aca6d0bd2240c7c18e571d123e24012c0d700f6065464f4017963211cc77982131e65005600b86470cda005422e8d7f17f203f463b83810cc6193431882df14f230145358c870049005600a8647002e0e0432691fb22d600d40988a6b04f605a201ad1fb1faa48c40b44015802a005c323866d0cd642142b1861f1faa151c3ce8cd9221100ce59c8b4d09e62dca00bc64d05f600543238017009e009602680e8802f193400a8385123247ec0128017195204544ea901b14a6213200bc647002a009433586630702122c2b186210c622cb424791fb0cda005c59b907b1f02254a012c6470cc600543188b2d03ed005e05c81ab020600b200aca7f0c8d00260048e6e80270c4c59d40099dbe009400b80131b3600247718519002a3b840488121211d009600480171dc6146406c80151dc2102c0128de907223b7c020835d07b210b43b8875323de3b9200bc017002a3b8476f80090816066403d8ee5011234ac3638ee51dbe005477080251bd211cc00480331cb2011403d840b0332005c0448d2b006a00ec2558cd9185201541cc8ee920862ec202ac0911d86230a022c0151dc201ec76f80090816066400b8089054100ee76f80091dca00946f484730a2e0244022878100760e44253403b9dca005477080091dbe102c1ae803b09fa1e5438b83bf08260f6a022c0151dc200243c984fc806703bc25987c722ce47da00bc09f002e34ac0198d2b1dbe00240128de901223b940b0851708e60e6c4628c23118500ce0128de91dbe010400480910722018435887131dca145c6484017875e00cc716800909de00540128de9002e03bc72c81a7008a297466c4017806638b402a8ed30d8a3a34054809f1dbe00240cc80151dc2024402d8ed1050a071c775801714aa1bec28981bc80b700cc71680551da609dc040805b1dd60a2c76e81ad0d1d016e00a8ee10012102c07f8a55034e144c3a88e5880ab00ec13e827904fe3b747688eeb01021d8a019c0151dc200946f4805d006634ac18290ff1b3500ce7f386b1215e1be404f8277004a37a476f804100120664048803b00c20e44209844d0a2600cc0e0404580fe00ec13b80c5082e3bac1458285055e3b72019c341054a2e0476940118066068a004c0151dc200946f48ee71dca00242068eeb00220114695803309961aac1c1848f05cd011677380151dc200242028ee3075e3b7c2478035804a37a47728473002a3b840488e2d02b603b487880cf1b350046772802500760e441588d2b1dbe0e647749187091e007c0ad806a80133b9400482b11a563b9c00a8ee1019a366c24783068013002477580351dba065c7728ee7002a3b8403d80251bd200ec0228d2b00660344008828320be06ac0e78e58808b002477580351dba3b9477380151dc200946f4803b18de31c4022805500b609f41418ed320be16040d58e8d1cb203bc03182fd1dd23b7c2a9835d0f8e38dc39986d480c700946f48ee700123bac01d80351dba011402a805b0506417c0d58e5901de065c7728ee30e623b7a02acee700aa018a022cee708463b940128de9012231bc63880d90196035c7718d9b1da601f402280ff20861fc40d581af1dd22e240ad88431d1a15ac76f8ce10aa6457c23988da80b7002477580351dba3b940cb80151dc201ec5fb86b70eba1bd402d8d9b21821d4c048814f11723b4c77190431dd2028476f405b832e00946f48091002646340a781bb04923b4c1a08a368013002476f401180a641642654009806a3b7414581971dca0054770807b004a37a40488473011234ac0088009019e366c066805b07b23b8c61483af1079016e00a8ee106ba00946f4804101220dec3aa805b0219033e1f1916480230054770807b1dca00d476e81970516022469580251bd200440668d9b01960f8c9678bf6819b0e4487e4011802a3b8403d8ee5006a3b740cb828b011234ac0128de908e63b9c00880d90196035c7718d9b1da6011482187f11dd20ebc36283f31d1a15ac2448a7c81430054770835d004a37a423980411c6e0dec2a983d705763a32008c0151dc201ec0cb828b011234ac1ae80251bd211cc020809121822fdc5e286d10ea6432437a837b07ae0f8c6cd8045204609240a787f51da6004466b82311da1))) (q (ReplayFast.packedGroup 6 0x135c11e888b1062171c5018826847b05ec7f5419b89ae01dc03d807500f220e444c888b1062171c61683e90ed61cda000c00103361a1c98c83f0834748bc9279034833701ec03a80790cb6196485a819b178e08f45e8419ba16a2cd432c865b01321bc400982470016030c62240018d0e01ec03a8079000242d488a8bc7190a41bc7ed852e8003139c91389eb04ae066c22184e70d0e144c29690ad07e605fc00083b30c8d00061c88001098220d41b5832d01ee4b841cf40018002028c03d80751b7a36540d18cf887e72ec461c87f30bad095e21c819b904e1a1c4f58bdd04ae0a4c0cd931910aa1364269885a84af47ec2c489eb17ba01d403c83f309b24c6442e8819107e0dcc12b43f390aa1a1c317887f1e12207c418807700f22b7211ed24f04790fc631789eb1f662f7443184d910a90f9e39a91c287c7407444a43df8c76121c95481c0866f0cdc7b843db8d1a36a21eccc5104e90f560169349254d0f4e2d3864c879b16ac68d414f90d225e2098c1310592009c0a78a4c879346a44f743c5841a3b0214cc29913b50efe9bd88e317d50eee16881c0875f4924863811526490d6647a83588747074483c43a19202163447e4395841e34121c1cca9141204548d7437d83da07a44a3437b80ae49921afc1ed11f90d766ea8de7027e371a1aac3a103b90d4e038806f016e4b7a16ac4d903da172c1bb82d4866b461433980628667199c8c28692861f46bc654430783da4a72182c2d313dd0c0e7538ed7041e47aa17ec79f18110b9e1ba847a856319843f782af8e5e206a152c10912750a8630387a085331b2c517428b8b8e194c26983b90b7a337c5fa42858a6e1e3a141c11500a105e60bc88f8850307b416c8433122a1cb213ec1ed116109be3168559127e198415181e50e72367c13742798b3a1c1a13bc5c516ad09ce3d681ed12d909ae250849b15fd09362738a76847f134c5a5409589da025211ec6590a7908ce17d927e845f1364236421f89b60f320d6c4d30359077e2688b84839f150c4e041c789a23fd20e0c07d13e906a60d48b26837b0d3c92b41bb8ca611aa0d7c61308b506b62e383e6834f00540ee419f86e207720cdc68709b635b20c9c62704d506362e2905c8307121c2a0417d8a7e389a035c7770f1201aa0b6c5c720a905ae802913282c32aec81080e717023f145a4415b83da0a9c4788d8082a32ddc1908a66829f0bfc8e94121974644fa00ac5a30029044627987d0821b139453d41038b4e3b12080c639221d03fe69a8f01042e3a6a07ecf211d72085c6a540f18b9e1a62077c23d169103561dd897d03d2279a022c8510089034611c84368143121c31f407d93de028403e8e24814302844e99319138a13444fb84870c6a3742054c6311ef902860509113090e4c644e289b709b22a544fb40a1a632271405087fd093a2d4445840a18142033405440cf84720ccc18d40cd822a2682054c4870c861f643df8327132627bc32980a12632271408a807d123a08ac05483b70b7e17f430586a1061e29c44ed40a993de194c98c8ba713ee04b45ab40a193c6318c05081dd071227a493989e318c602840ee838913d214dc31b87df0ed227dc36f857081434c644e284990c861f643d690bb13dd027e1908992812342e44f7408993de121c663407d93de472c08a91a880d7114c25e406989da02640c68e3e80cf139491e40659a96084479040638bd6138a02ec1f50785016e1908a5080ab316c3da872f05a2181c36d4045914607a4456401183f20ad40088b8d12f2278c0f4805a80230114008886900aa2474893871480ab21a40fc82b500aa266c43e805b91a20e24467405580224aa4022c4870023262c15a8dc503f2116475082ff0022319462a91ff231642240228b7718e628ec241822f243d01167d292e7127e089c18f8c6b147500460fc8dc508b2233c0228b611316371415a8ea105fe3aa4289839113ea299c4788b770e161d146398225043e1ca447c8a3b03fe0c7c0cb82c505ea05440088de0808b0ad40fc8dc508b23a8417f8055008a2d8202ac4830259011615a81f91b8a116462a91ff0db627d2020c6db0d2900ee98d8b4c806b00d401d8009002a0e242438b6b0ade005c22382151a960e147e14035808a005c16b80350c62010424681d6808301041c4803500aa07d430c923080ab00ec1c48f4d002e111c01a81f72312013c7e18c291c063da490b84731ec1011601d803523aa0bc491882c7177e19cc29940418076002400b807f010201cc03e8083110e36d46a48f0d1eae39940648281008a01047238f69033603c434b4045825e005c01d80090102221c78682811a9201f46da80c900fe39940418f5700ae00540208a2d234a123c4068f611eca128c1194041817a02ec1c485ec80770e2401a90410176074401d85630ce6174c5c581f7009a24bc7ca403b806a005c82080bb03a2411c6798cef002a0e4431086191842013402781f5185200ec2438b1913ea242c4c58109000637c41268df4807736d46a48e03213a1edc0a38f60806b0e2494b8051002e005401a803b099a2e2c19a40358c62196422e8a6d0bd214c48c1803480774a5c028801514da005c01d8d1b17b600d201dd29700a2005487c801723123f0c2988bad0ce62e2c4898920806b00d401d8d67042e3b3a01dc21d0432349a01acf3f1a82) (q (ReplayFast.packedGroup 6 0x2c541458af486f73c149bc838686cf0dfc8b5837b180a14d416293790f7e196c0bb831d044e0d9c625812d073e18b458f439f935a27bc0b689bc870f04b448986dc86ff45ac1bd8c050a8a151c1b5863b209e04c21bdc2c522d6196c31889b11a310dae1b581f51d3d0dae32d82c5061a150c8b5863108bd0d9e55b8b1502da2bd214ac30d0a860b148b5865b0c620a5468c432da00e18344da430d83e6288216ac5c914690b3e05087d9090e189c36e8a950caa2d02050d31901410a5e4608b4c8143028431b84870a822db424386430a820e2458d849903b90a560fa91ab00a10a0e4b9905a84d7197c1a4834504b2065c2dd42618d960b6408284d904c231a47d54261890e0b4430080a10d96280436582551251095e7d88189166a14ca0c9c1930bf6181c868423d893e2bfa000c00106f508ce00088cc845f0004416422980022862100c0010d35073e00084308367000439141a9976a28ba0d1c59f0069066e8058208831f0ddc0f685cb05aa182c306855b238e08ba0c1cfed0d4506062e981151e7505d65bf8a4e825309544ce411b93a6259c9548b2e81ef01449b484e90611029e0848ba080f70f6484340798936077203bc4e70d16062c26e90d480eb163493b4069820a01a2039c62b13050036035912f0f3e300a000c88b001a000498c8072800300040068c330f8244b40c187c50f0601e403b807b0c9e38c403a4079801a0004243807700f6222c61987c10f8a44b43c181830142190c4fe807310ca2f2c24e896916a22042039c07b00f204b48f1400d9116000400687c1225a029a006c00100e60d0407b888500ee01ec43f889903061f641938789001a196c162867f08ba21bc5e590c510c503de03d80790b822262039c0730002029e0c1889880eb21cc5e5886480e720e43ec87bf20d2029c3ec871d0cb618c403982c518da0cc4413888b00ea207c11d80f703ea3a7479840f78506000203ac07500f217248de40a790621f6419391c300fa0002052c6292475004e26d923c801b01dc03c8831185a20e2000c89507c6000400681690025028e13581dc813b042457f40138026003403b80a5013a20544098b9107ce041405140a5801a205c415807700f2029204ec013013a20c2052cadd10490276190809c8147207440b81b90466200a04ec07700f20c3419387451985004e0068823106601dc03c8add105100360c0819b01ee0dfc03a807b00f2368c009800d1b6e25cc609400d80f603dc03a819b013a37040c7817500260dfc66c8d89023636fc5e7800d014e028c05280770cfa4c64439885910ca114c09488970bc902760c081750026066c07b837f00f601d47308db700f601d41bf8cd91b1201e46d191a7013a029c03d80750ada16141b28d9c831f066c03d807501ee004c03c8da309da2e3c1308db6830305d4009819b01ee0dfc03d807500f2368c06180c1036503de009817501ee030c060841d067e063c0d140f7802605d40cd818119b63fac8539021206a00a407b8c69079d068e0cd8cdb00ea01e45e3801302ea18bc0d182cf0352429c42441a380ea066c03c801304c236820c0c01302ea17e40c08c0f031f068c08d801302ea066c03b807b00ea36446c98d8d0cfa4c640e74181802605d4917411b82ea066c08d81ab06fe3d1c7f5411b82ea454a009c19b02ea046c00983631fa1004e100807300f601d403c83fd1b460dfc11d823902e6004c65e891f1b6e37047de81808237066c03d807502360a5417d8dae823705d47f5819b00ea046c001817500ee01ec03c8da306fe0c4c6db8229031e365426684eb047a095c14b8809100a201c40585c70349095e03b807b00ea01e433e8dc1082e36ec28c884b10ce095c43b4229833601d403d837f00f2368c1898db702e605d4114429780f601d4477411b82ea066c03d807500f20a546d1837f062605cc6db811b045301d403d80791b4608a42888dc1030341d46df411b8cb6066c1bf818100f601d403c8da3062608ec18a8073052e3cc408d812d17ba2aec580429786ce0e1a14acfeb02eb066c270817502f6062a0bad319025a05d4445811500f601e48f0426184c220e20bac4e1033601dc03a8079107205d46c58b8f04c236320bac839033601ec03a807902ea49b46d18c0f1b6e098644c8321106108f68dd812d00ee01ec439885910ca18ac5e587870fd2171c44841cf906621cc4328bcb0f221ce48e18828833708f40cd807700f621e444c886f065a305c3c687830ee61ffc16290f3063a0c7c13090691f72073c442419b847a026443c883910aa226414a81dd084e066c18f832121e620c214ac23d10f2138444c8839011a024c039807700f20a544188c2d0e6e1e1498c8bf90a1a41ac43184ef018a2d7440782fb025e1a4214ac23d01321384049807313aa0f54231926d0991066e2708295011a024c03b807b00f239a472d8e67052e066c60c841b036234a214acc431f4508f611e829510f205ec41c8831113205fc03b8079185a1cdc3c2931914ba218c2778b5d0466203a14ac29510f20cb603b807b00f220e444c883110de3c7c6164295813201ec14a84ef263221e442a8899111621bc43185c714c64b640ee838911090a5611e8879113221bc0bb809300e601dc03d8079182e13cc3c68f0f0ee6098414a906884af171c2fb423d813201dc03c887910aa) (ReplayFast.packedGroup 6 0x42e40f88277031a1334560891b24360fc41b683e108ae183a07bc9d3167a2cfc313932701421f6436e901f090e046c0858169025a289c7dd80f68217259c0f48b3f02ca02843ec901f149e259c16c8513167a189c99386dd0fc61d3438e864f15e6042408584d902ea09aa0b2cb3f02ca02843ec87ad090e06cc08381e5227e2ce20d9c1b3167e059405087d90f7e1eb4243818d167106ce59f81650a9e2d0417389d282cb2cbc0b28b3f1682189c24385410fb2407c0d9830113a6267c0f2810701ee097409683e283672cbc0b284bb144d05960028b3f13a60454560805103ca174c1248b410c6a0d042438b390a82267c2e387d90fae1f8451387670f7e3e4c3c2865b1f622c9426b8f7f166606cc6d48af3092a49840858109213607743698165134a0dc427b899107d906ce59f8b41090e2ce408a8ac10b8e01440f289d3133e289c2a087d90f7e1f5c7c98f7f16662cfc08a805103ca274c5a08487133e289c43881f503e606cc3d7831f07163cc20d9c0050ba62cfc08a805103ca274c5a08487133e289c32d8fb1164a15043f0878516722b044368249068217642ee85df0662426c0ee86d3088a127c0b289a514ea19f427b834f1e4a035c0d940a58b9619443f782af01490d2e1ba81dc85cf259c4c78b2e84bb001427285d112ce1d0455c8a26821b00140864229814e1e7a0edc1ed05cd02be3288ac116661e84579403f8b8a3dfa002c0050ce218cc01280af000a0ec400281db02aa02bc318862f258600fa0edc229015f18c4317873f0aea076c002825d18be00fe05786710cd219bc01f425d83ba02bc318862f0e7e15d4669839319c902be318862f015e3c4439f80af800a0ec43178ceb0c6202bc943422991ce4b0465d41db8c6218bc2d5862f0c621a7a093c39303b9039e486803182122c6a002c0e700620014318862f0b4a4a1c5d9839b194900c600286310c5e00c42d2928719e62ecc652839d000a18c433781d1069500c60ed8031024e18c42bf8585176633946788053042e32ec6338bd307460b841728cd317ae332460883e5034208a20edc031000a15fc6524031824e001433886310cde076c64e825d0746326420080311791097600281db173a086c62941db843a049c5d486710c6219bc10c8b95074610045c38ba500630f942438030824f049c1c481da824f097409341dba57e049e1c281270c6218bc2344127976633ac1c4812703b900fe01f81da870b00142388ca517660e141cec21718cd0e161c286310c5e4a1c073c38901cd0e1607380050ce218c4334866f075a2ecc652838503b64a841cdc21118f50e1607383ad24bd0d2e7ef81f881cf1cfc0ee825d1766049c073425d8c6218bc2ba4127874a0e6c66940e799a20e7467540318c5e2b9a002c031000a18c431792ae806300c409780050ce219a431786330712123c29688cb015f02bc675403181ce00c430b890705e1039e002857f03fe00c41a082a30c5e039c1a582f705ca09746648c491822065c1c2890b024e028485787df0df2451c6a88222870b19c4334866f027a04dc5d98a6503b5097631780050c623e32073c0050c6218bc7c68cba815f18c43178f8c8063185c317803105220a3c6034031800a2e048c983890c5e18c40ee85ab0aea33944ec8bb2800b18c431785a50c5e18c494380050c5e17a45368cf0800b18cc31884870bd233c490b8031139e319c002808101421f643d687bf138e045c29b82270ce219bc2ed85c50b7e27dc57483b703de0ffc12e898c81032d6c2ed8b62800b18c45ac8487139e319c11386330bd233c490b86710cde02843ec87ad0f7e045c5488bcd15b60edc00283fe806318cc24385e919e2485c0408c8d00622d9c3188b590c66485c24380a10fb21eb45488adb0b5e121c2d980a10fb21eb42ab81e50f7e24e404790be8063121c64686310062176c2d78b6313ee02843ec87ad00e900c631b8487170618c44f78b5b01421f643bb825f015e039c0188ae1175e2ce423e838503b9039e4f78b490afa28d2018c0c50062037c5eb40af8c2e49a483583ba806303149b180e7176633940188bd3081202ba1ddc63116b62ce426889ef0c620b3c6b98d611469020633886310c2e18bc3198081010602ec05e88871f6e365c5c18c8d19ba17b44408cf10b6a220c447885f13de20bc435887b0c6e0afc1dd4411892e0032202c4e708090036279800c88170b1489143fb8cce32fc1fd86c0880f196c4f58168880b196c91e43fd8cbe01d40f68d1087f70bec8c243f590c2276a1f9c45309e612da1f8c3210a390fbe08a868b14de093479a82bb03010eee22983ba87d30ad475041938dba1974329819313dd08f624c823c87cf02843ec812d26b10b5616a8928877f02843ec8777090e0efc8e8860507de4b343e143e391b24dfa1e7d1130d96376a1ddc4d121210ece32a87f8873f00ec24a937a870f189c8a580a08307060c8a7437f857a0eea1bdc12d169d0dae8be8d14844345241104193890e064a1b3c65514810a2e095828b0cb60b1433f87d90142174c612859d16310a2e162831d044e43cc18f812b0fb202843fd865b051604b4782921716361a0466a85f50bfa3f64586428b9896485c5b58cd5163904ae162863102562f6453c412b8ba60d9c0fa812b044e0d9c0fa8051003e3f041b5865b0bd2485c1bd8c4b156e))))) (q (q (q (ReplayFast.packedGroup 6 0x18ec4f18b6300d2041c12e82c502561a3426882db00d613bc24c8f470a5607740b080d082af02843ec8327203e02244f1806912c6041a090c08916c64674050912d0242055c02f80890c4e34bc56a4157a33a02843ec8327203e121c04484e113c62b541f88a95020e136409541218112296a083c0891461035e270817b22120752044d3190306060404480d70ca2450206bc1830332134402f80a10fb21eb40c0854f233a121c06b81210aaa11d409684cd020e155c1b7837901121efc80f8f9d02ae2854083817b22860c7c3fb84ef0e4e30620abc249142e2b9442b89bb058a05ec169831d058208ec0ab8974833306042a7919d070d048604481810a9e467405087d9203e180c305853914262b945ab8479220a0414182408981421f643d684870a0217f4301808881af195c0c180a1225a06042a78627233a04840de863501122b8434c848701421f643d690b906de0de489f86350fae06040dd81c90586291405087e30e9a1f5c7c99129160613c402d840f01ae066413f88530401022605087d906ee097c04441bd8302121c0c181bd15ca136422a41bd8302121c05087d90f5a060c2a7919d0cae407c31390b915221b7423a9125137504860c0854f233a041c09080a10fb201dc4f7812d1119048605087d90f5a121c0c081208307060492a8c31138906060838c6900fa02843ec810503da44ea068c17301a2429a083c3df01421f643d6848710d244fc4c240a98c4e1b7454a8994812f12ac26882ce80ef139c3458bfb012e174c054811514de0e6c083807707de43c432485b7030209940c18e348303407427380970152174c08a8051020e2fec1cd868b14de01dc87883ef12160b5c1718c0c820f1a2c04b8a6f022a139c05485d3203a041c69f8051205e0602083c0971f3a254427380a917f63e5411682650379025e0838f3503c6025c7ce8775082a110c19b41e3812e041c79a8f9d2372110c21d8336837b38d479a8bfb0c9216dc0c1c6770f624a646994107812e3e74273835b1a66142c0de4097a03a139c5fd9185012e1a2c08383590c22075c1e64107812e139c5fd918504d218441f04097a632407404b8bfb09ce1a2c1ff8107031613748c2890b0aea16ac1548d571e9a0b8c17281e3094a3cd422e821f03050d460138d7483c71a2c27381e303e10ade882805e85171d143a187891f2649643cc42798c5a1fa2095c01300cf4c64583401388664c640098067161e14fc0958b19090e028431b87df242e1da42b8412ba632019c58785a312262c6c08a8423056d019e2e9909a802710cc98c85d30cb6244c1a8828b04f22c3c0098b1901421f6408a812a8027019c0098b1b056f2ad415b805e84f30a5413c8b18851710cc98c83510ca6112413c8aff148e077458783a71636485c31c844b11c212840dc870100be04540bd828a88970b1417d8b1688932bfc096865b1632121c0508295097e47443eb8b1b242e1a347828f93226e302c02f4351a63245ac162901d1632028414a87d90fae2c3c2d48b1b0f7e3e4c99483511e0910de5a484ae874f174c16283a688674c6458943a783e608ec9a18c6d0af10dce2768099246a034418b410383da172c0ee859906e615743d9875b0a9e0f5c21281dd02060e9c7628ccd0afe3a941088e908863055461d415982b204e4563442fa27e316c5b3442d8ce609d2211cbd92461107602f865906d901a6365912503ca01a220bd14300bd0016002924284af001412b4401800a3fe206ec00501b90ffe00284f487f7001438243ed800a2d921f2c0051659052e002814a87c7001487443e1800a3ec21e3c0051e110eee0028d18874b001464043a3800a2eea1cec00517710e6e002874087270014986438b800a463a1c2c0050b2d0dee002927c86eb0014942436d800a3eca1b0c00513310d3e0028b9685cf001453c42af800a2fb213bc0050fd509be0028ce684d70014653425d800a4b2a0f8c0052195076e0028b9883af001445741b3800a075a0d3c0051f9105d60028624821b001430f863c81ef007400f854c815f4dec36e4097800a139c34585d5021a3ecc04c8f4724ce025c59a81fb232d017e02f901d01ed017e52789d3015e03dc89a805f1eaa1624241812d11822ce2057c05f11d605d40dc80af168218b42e681a709d607bc394896b0e8d069e2898651025a26ba0bac05f164a03dc27380af03de153c12488eb068247ec2c481f902ea0ad44788ea90e8a0d240a492271b0634720c6c46702120dea057c0af00be2c9447593191682194457988370b8a2ce20b2c4a103b902be4b388eb00be02bc0ee931915e6126c0ed40af80be03dc5a0845102ca47ec2c49319015d059604c85d519c610f41e3411b864209ba02fc05f12ce046c59780f71896372434391b70bd20d841fd411b965e03dc0d3805f12ce04545608aef00be03dc4b38115072211145928ac1084e2d04328862d128623ac17d931915e6124c7ac405f80be2d04124834102ea07a46398169144d017e5a0824901ee0d042739135165e23ac6e48175056a07740f4805f18e6289c20291851a3a15848fd410b83d20a9c3168b9b1f1d03de59c810b167e03dc08a80a10fb2189c3298ac10b8e1b7498c891a8217070407b8249167e059405087d90f7e0c9c80f87ad0fae121c3138b41167a18d4527886d16722cbc2e287150a72) (ReplayFast.packedGroup 6 0x5c49b41d5802e48fa0e4c0170ec906f600b82a88377005c58441a9802e48320d1c0171b89066600b8a6c8327005c9244183802e224a0c0c0170951058600b8a6682af005c55b414b802e26e2098c01715cd04a600b8ace821f005c5a94107802e2dda078c01715d5035e00b8a3a819b005c58c40af821248ca054c2f724fd023e00b808f25de2d82050cff10189025e00b83ae8113005c5b8407d802e262a03dc313249901ae4b2805e80bb02045ac405189e62bfa01ad0fd0d8a01ea019c97f054e297a010c4e50735005e98c807d00d6005c096803300420bdc01a8051077e014451c80a880b722d436588b080a3196c0b482c518da4a046cb8115047605dc02e8050806b00cc01082f7002e166a010c01701421f640358021047a25640ee81a3005200d4270825100b60454078805080b704b4313839f0db900d60358017004208f40ee81a3020e256405087d9203e04b4313803526d201440f281f500b500d603580170042256411e81dd0346041c04483810069022605087d9203e04b43138547061207940f9805b853212540574035804201ac00b823d03ba068c014803303363f8c19c8511006a04bc2cd4035a41e0bc2014c027003600a44d9402180d600d401080cd020e016a010c2c90052006c01080270cb2119433f814a80b728e401a801701421f6480f812d00d6189c04b805f1472005c05087e10f0a1f643c4812d00d6189c05780d71412114c31a80510612174429a83f30f9e276c15f8a2e806b005c05087d900660d040358487006a017c0668107021e0224082805b03ca014418493690e3e3012087cb3d015302843ec901f025a02a2083c033002e01ac0b482c5074e278455740cd802e01ac0d180cd052a05a2066c05f00660d0400b806b090e016c0f2815700a1016e03e80a10fb2407c14c86cb147a016c50f40358066005c05087d9203e04b403588ed006a150c0d182e703ba0334028844503ca01f41e7888d142a287c0d483711e91033616384e100d618ec2e881150a66494a01ac8ed025a033401a40d7a6621b7201aca3901421f5c7c987d9203e04b4313807d006a1b741df933120c61e2c95e40cd91da28e405087d9203e02a63138097822a01440f283cf0db9022651c812d090e189c0579225079202a202dc49501421f5c7c987d90f121ddc82b9201226e1bcc65b4033802e01ac02d80330ba618ec34680a10fb2407c896862714de045402f805103ca02240e683670531022631d868d14de2cf41f3403380b602843ec901f002e01ac019811500a207941e740338c761a3405087d71f26022414a812b058a00cc2e383a314de437c5748acd25fa017a019cb7314de017c01982da80b718ec00b8097019a070448b805b02d20b5202dc0a10fc61d342438cc300b63ffc2d78984819b121c04b8017152a02b698c812c812f005c05087d9203e01ac3139331012e041c36e89fd0259025e99880a10fb2189c02881e5032601440f289df015a2b12029c0b70cb60a0a00bc06b00a6174404b83c1010a139483e843f087a386c06b80170c7602843ec871d0382033415182351e6a46e420d8336819b4cc44c681e904b1025e029806b13fa005c06b93310ba218ec313809726d21964066913d07c228e40f280a10fb2407c36e89c904c227da04bc05300d618ec89e80a10fc61d34029806b13fa005c06b93310ba218ec81f9049141207dc602895d03a20abc02f810f180e025c18f895f11f2291a087c4e504ae2fec1c141078c0e194c4c4931d2399035e029811500d5014e00b805300d601440f2863b038202b605087d9203e1b2c16c8105220a28f2029c0172632162c574801723b20b3a01ac985157228d200bc06b0c76014c02880d70ba601dc0f981f5237e005c0ee80350cb60b1414a83bb07864a24098403580d601440f2848700fa267c2a087d9203e0f3c50a810f2632287a00bc0d700d6014c02884870c7600d422185d300ee46fc0fa81f3015a005a01ac0d700d6014c02884870c76174c03b91bf03ea07cc00b855f006a03c61c0827a806b3efc1b04017806a2efc00b82ff0b622b0c1e140d781ae014e035810711d201ac08a807d020e017c4fe85d107ae139c24385410fb2407c31a86510a260584078839b02ae0b64082818100a64dec0948a4680a70b1424385410fc61d343ef91470c6a190404b82db122e172427d84f9233e0a9c394832300a608920c0c05f022a27f42e884e70c6a18ec4ad8641114e44f43648a8e82af18ec0ab4161890e01ac31d899f02af079489e40f185aa025c50f40d780d601f42438541225a189c028931303ca267c06b805f01e234bc4a540f180be4c4c2438541225a18d43288627133a34bc12a84810976291206bc07d090e01ac02881e5133e150489686510c4e4c6406b8a151f5603c44944107820e10f4281852a820f01ac31d81072279014e0298232820f117431d806b03ca196424385410fb2407c6c7837f0cfd01ae243808900d6055c2a087d90f1205840838181250223b40b1805f168a32dc0954181820e01ac0ab8487011201f451885410fb20c9c80f899f00d22e8a083c06b02ae058424385410fb2407c0448169020d058624385410fb2407c04480770976041e08389e3157225e20abc08916c504866dc805e80d718ec008812102ae017c2ea91bf01421f64193901f0112)) (q (ReplayFast.packedGroup 6 0x5ec02f4093833e24ea046ceb306aa347a045c5c714c101de458885101161b6a035c06b00ee171c044406b852a195426684eb16461fa43c3806b00ee033411f808880ef13b4098406b89ce0a540be8106801b067c006405189a218ac32a82d50221006604b8051019a18ac03584d10caa0b1400c8319063e0014940816103463e3a00cc019058a196c1a7808c803305dc0b18051019a001400c806b002214d42a18c050112025c0cc807719420edc04a408d82ee05cc0b18051019a18ac0358655000a0064008865b01260a4c25d868d012e069404684ef076e025401680ef03c214aa049c16300ef02240358051019a114c3158897026101460e0805103d201fa028c07f00a227f40ea4051800a196c03b8050810b19543168661129a0eca028c06b13fa0144269813080a30734346806b0caa308c0828b4f0381004602880110106021408340118cb60f84008408d89a23eba042c005010a175c0354085810a052c03f8005002e113c042865109ce17340f7808c811f2d3c23982b0811b0234268864f02ad02365a782b1020a11cc2448156810b0224269801700fe02340f58084811b0ddc32780cc810b14e432885cd0fdd020e3358005011d01fe002807c80d705ec03540198cb6006403bc3e102d101ae32d829500d6020c05880b9017602f400c825907c234a2035c00500d6187c310826e80d70a540358283059901ae028806b0cb60f8414a800500ee017c47d818b0e4e01fc18e81b1269202d4164809a80ff47047fb82c919364d3a03bc05100d600143118299063a1ea497b83d1125615a400b406b852a0b1c03f4051800a05a2008c0050021003616a900e800b0224028801700d60214188800d00ee01ec0bd817302c6196c00c862906764c640028131114a0332002c4e700ee175404c90a7000a3f5c55d8038810b4c641628317044e08e40288017001a01dc035817b03260214044817302c600643148897011a1344066408d8a7218a461383b7026207840ce408588a60332035d0f31e8e00340508077003201ac311831d04760432035c00d0142014400b8077011214e40c9806b00320214100808d0382089c04987570caa033426882788143139c393408580a20214277831f002e022416283fb063a06641138325020d021698c8084811b139c0898350810b3d1c00684e703160624082808d010a01440d4806b002e0b1418e8089044e14e404987c10f8a1de43b581c702ae134c1f5409382da04c2046c00d067a01dc00c8051037a0cec1a6407f8506017a035c00d09ce062c00680770032139c049808d00d60b1c03f82c3014101fe00684e700ee0064049806b011a01fa035c06b00be0a641ea407f801a0b1c156807e801b003414a817b019e003414a868d03e2003414a817b00fe098c0c5407f82f6288a006c051002e022429c807f037604a4006862902620ee416292f1063901fe7a3800d821e014400b800d00fe041c32884cf0c524c2203fc00d02c6041c0788088801b4c64162807f020e04c41d1868d06620dcc06684cf05aa0032078c3b9182e2a6c55640cf819e25bc141825700bd03160bd8f4680a3196c04b811504aa031407883db020e07043168089030607cc0cc80510261060e0988089019a0ee41c481c903be05f6279810e81e3031412a81c10c5a02243298115012e144c078817d0262134c33086eb0e9a1dac08385df0bba060c0b0931907120334142819f0cfa13ec15281ad068e0bdc117417d8382174c09884d3077218b43298d2f0dd61fa47fd87830eae16e42de86090c16089c7cf82d102c6079418d87d3095d03c606281c10112045404b81f3033203c4329817d09a646d2078c53f0c5a194c0788639055e089c98c815704f6114c268831f25663eb2157cfd909a24c640ab427b8c5a03c40ab863909a23de20d8c31d063606c463a40c584aa006432d817b052a09ec53b868d05860b1c393818b011a031411c8201063a0f5431183630599095603b825502f60a5413d80cf12de095e15782c11a51077e0cf81df17ce06b212acc6d25020454044809704aa04c2028c3b904ae014496c4255844e058c12a42859946033213dc29502f60964035805f0106187c1b485d304f615a212cc17b052a0b3a128c4d900f2067c23f41ab8a6e0944142416f84b210aa00dcd33020a1a2c182835717621dd4273818903561a2c74c816f07c21fc400d80e1248a22fa182cbb10eea038434584e71d323e7419b42539b623c641298eb0856318a41584129899e134c0944061872201820c0c391030107761d481dc85ff0eac0ee42f788520772178c39703b90b9e2c981dc85b716640ee42d78732077216ac49303b90b4e255903480bf131402f42cf898e017a166c4c900bd0b261e5805e858f141402f42c38a0e017a160c50d00bd0abe287805e8553140c02f417b82f6017a14cc46300bd0a56270805e8507117402f427f8cb2017a134c4ed0615076e0ed83ec81a301fc068416b858a05aa130c30d074d043630d810c812b174404a416b9b2e05aa12fc4d1129d09662a783bc84af14fc31c865102fa0ee422987c119421e5c972425589a64902128c65f13ad08f67918e5d09663ca207bc0f702e908ce4ed8a2f0dc224fa10acd03042a377a10fc42703b90806166854a802f005c5b041f5802e242a0a8c01702a107ce00b8b6a83c7) (q (ReplayFast.packedGroup 6 0x326074809504ca000c0078e1323ce0324077811300c103be0418005001e00f42d180e90a3e16849108e1719de37b404a825b1be6072c13280031576092435586ad0e221adc118832f024a383a074cde501d237e407880ef01060014007803d0b42488470b85a300b903c60028083001e00f42d085a32632043491081ed00ba385a074c0050546379404a800f007a16840238217041634246f68cf304da0bec116409581060014007803d0b460ad46fc8b8d03f221a46f2408981062e340f6887d125900f609e80050106385401e8df90c8e408455d82b501d231a43d28d310576022201ec213043a08646f68d0901b63792007c005008e384c70682f91a12003c17d806e801f003c6fc80951c2a384c70682f91a1215ec6f6804904163792007c0831c1a011c04a8e151c260be468490fd000600f42bd8ded00ae47c4071906102a603cc6ec801f1b9a385c0ca80cb051203c415a82b9052238142b6838d001e0f441b2840d1c1d03c60418003187e0e3c5828e0b09620acc1248166812b383416b8e12802b0054002405f80be2bfc086809501e204462e28b1281e303c402f8aff021a02560028083008e0bec58388e11b9206fc04a8ae3056a256c69d81e90bd63a9a04ac0050d0e025412640f18106001402f8aff008e043406881ed05f623842a78687148e139c08881bf01e2056c3418d2112b60db428f81d70a522ad44e187608223001432880d111e611445878fcb00ea0ff450f87ab057a3e4c3ab9329162503465b78004812b0cd4341405f81060014523810d008e0bec04a831f11c206e402f9014812b001402382fb11c2020c04a8513025a0434523862d037238ec604925d06421e9c3a68aed01062b8c50f8b130b8a04aa04ac047021a001417d88e10106291c0dc816500be2c0c576808305462b8c50f90f301a20b1418b8b1302c605ec7828ab5044e498a02fc0830a2604b4523874b0f0a3f4c2908283052a13bc04a805f02c62e4450f410d938a001402382fb1162044408684971ed6020c08681110a2604b44cd8005008e0bec4588497064230243cf8789132604a6162831902c632dc0bd4111808e0b8c002808301d604340238111148e0bec45881b902510446002804705f622c424b81290222394a09ec00505f6011a075c10d027e03ac24b89c481d7020c09f8105021a03ac12f8a4703723a1a075c13f027a0a5408681351d0e06e47438b29004a03ac07a8d5b22d2394a09ec135052a011c0bf80251f2a356c7638e87027a394c1728e50827f001402382fb116104ee37485228253388c0948e86826f011c0988ef9043608646968a65060504c6023820f041a082c6ae8a651e7104a609d813f1bb1044e0a481471bb1044609b8e12821b04344ed410f80f20d2c17f410d8ef60012083d1fb000903c600284e70d0e2a02072c34b15f502e6041899a808f001402380d70b4602e475880e501e207b45b140f181ca27da077c1ed13ed0396002804701ae168407285e91eb90396002804701ae168405c8eb101ca07b436f40e5800a011c06b85a30b42039402e8f5c81cb001402380d70b4217a206bc64d000902e60029319008e035c7ad85a3235e32cc1d88f491a8a03940fd81b3091a02e40af811c81733d6405c8dff02ba11cc47040e5806e011c7ac80b9009a013c6d88dff019211cc0308caf0301035e2c38004819b020c2bc4047800a020c02393211f9a19ac06690fd006a0a340028083008e4c840668fcd0cd600d475890fd23923d6415a86e104a60b54067d31912b500d601a81f8819b03347ac40479eb203340678047000a3f3433580b7071e2da41e940cf800a30fc98c8f5923923f34326866b0cda442c1fb90fd0be636b47ae921705aa25dc5654047a6323d640368f49003e011c8768dff1eba11cc90b40cd9a8a0be47a440bb871e4c6492340b98176351405c8e78817739e409a8f59027e05147218dff01ea2ef205cc1491eb102c61738b6c815f020c11a83e881570d2c14040a9a392001204ac4ef09e60a5404a409da6323f3a04bc09d13b502261ca821481074074002407f843e25c203ec3f919f61d8469b8d21049e227a035d33f088901a60bd8318804305945878a5f0372006c05380e505f9006e08480a701550066002840504ba111200bcd3905f23c5a002d31900fe006406b8657000a04b403f80cd0c56025c330872f0e72005c03481c0802f001400d801701ae04b404b81c103c624fa00dc097019a18ac03f80d7000a04b408a865701620702002c07f00d6006c34581c1000a04542e8807d0042035c1498d331fe63ed4044861d04fe08ac11b831f0a12232400590490071001603f8017038201ac345801b019a001406b8d3305522744662834a80ff020c12480cd0262136404b81c100fe035c057923303ea0414054806a81070704066813109b218ac04b81070ca21984397806b00fa07a455c82d901ae006c0b4407386421944330872f0e721472035c06b020d0066041801880d707040b080cd00d6025c05c80d702a201cc098872515ee01f2039c65100e61cbc39c83f08173194403f8019058a020c09884d9021502c634c8ffb157201f2050cfdf03a24202008c2cd1386017a002c00503824c640668011003218b40b486730136022432985d10cd6025c26886eb0f0614b4277823f0261026e14182a9012b) (ReplayFast.packedGroup 6 0x84000866504d615fc9b6402182ca0004335809d00860b8c0a38207004a03bc015801d0ce619940118027016e4d240ed93190a5a047422281390041010e0138001004a03bc2ea81f90cd60274339814705de01ec98c8b28800300940008043009605942208207003a00ac011895d004e0f7402281450745012e222814100320592021c207003a00ac011895d016e0bb402182f48003081c00e802b0046257401280ef004e0f7406380b7263201140a3811d204a010c17a813902ca05bc32d81db0a562b640008f751d063dcc72780ed10e9010e0158042808b03bc8f481a6808712341718b3104d500f69148232805f07e44f94025816e02d42f78cf6804305bc56c8044800727c45aa4001a632000c023800108621a0c09e804b0106008401b81d50aee09dc2bf830f004a00bc0b7803d1a4234b41058d3b02ce010a025c0830042000409e8003006e011c2189319187e169c05d92471f9e02f4061841f037a31fc38c804f009646841218025108a00bc17c807c810700040019003008e10c4341815c808b354c778802f042207047974043808e10c41878ac9005e4c140b7403d85f23944763402f9aa60f1477840218002000c02381472632011c0a2866b086200940108d5d1f0a0be47bb402185ce0b6c010815711f900960df80a31ab5008609680b112022d1c01080ea801f19b40124001a632000c023800102aa08b44c3866d0105000600080450006003c0178d2d0602005469d820b1a42013c5db851f235e3fb40fc83d50386074c6a9817f1a6e1af467d402f8002196c0228003001e0054023802f028a03a40d681bd01a63f0c6af813d061e491c690816b06da037c1e8805d0ec207b408689ba805f34b400a81311a420c3c09a803c80030114001800f008e03d40a38015061e348409b80e9008e0c3c69092470d0604dc0a28d2d041634ec069836d1aa6010c12481bd035a075c0e28bab1f86064c6af8d4d005e0a2467d80f91a2e032c0cb80870d721ad43818001040617844868b1b16c627dc0b8883716a903e60de8fc31abe1a0c0ae83d100ba05cc6ac811681eb0114001804702aa294c91180f501f2059417a4083876200da022c003008e01140aa8a53045a02d4029931924463f3c07d80f907160822022c003001e4c640228047010603a41da4083851e08240a38fce8043020c01041b1810606c2045c0830115014e041805283c7020c21b415981060562019c08300650016202800483c3101c00241df9eaa001208cc083023101ee041807a83af020c80b41d5a36e00120e8c6a70009073604182348397020c5ba41c981062e320e3c0830ae507060418266837b020c55d41bb81062b8a0d9c083158d06b6041902083534c8400241a5950a00120d1c2f3000906860418916833b020c8df419b989600120ccd0730009064e04181e68307020c6b84181a1ee00120bec083125905de041922082e7020c94d416da44e00120b3c08323f10596041897282c3020c925415f887200120aec9eb0009055e8ab800482a3338c002414b8efe00120a3c2fb00090516322800482831a1c002413f8106291a095c08314890496041833e8247020c52d4113810622da07bc083117903ce0418a6081e3020c52f40ef8b3a0012074c5a10009034e04182b48193168c002409d9f9a001204ac08312210226041889c80c3020c52b4059810629a2026c083140101160028015254234843418d3b043235742d080890802001402385a119e609b4025804505f63f3a022c00503360bec923403d800a011c98c838905f60c3c1d081371d9500be025924715922574872400f801e01641da400f800a003c00180470b46168401782fb007a4a8467982dd05ca0b840308ea71e063c940268045062e09b445a817f13010186147809d0411013679b81411c7100f60028083008e0bec2d085a3000e3b5c77a9017009a00f40a093191c5e491c7e780f505be03dc016404d9dea3bc42458ef70e7639c201ec005008e0bec45885a3000e0dec1af8e92805f000c01e820d000a168c02382fb11624c64187802e807b0834007800322761d14026803d253a001404185a114be168c2c48c5b0b9624c48978a44807b0014001800f008e083489d87450b420b64395875f00c20bec4808aed007a2d1a030c04d041a07fc2c48c5b068a0c7c00285a3008e0bec04a82f501f24c640304095800a011c2e185a30c8a001c07a8b9f00c3170c1878ac9005e4c14904404d8106001410685a3008e296c17d88fd15da2d1401ed319000a011c17d86871b92139c18785291d8e05042478e2a806f191c002400f8422003a017cec7029239aa007c00f005e00140698047043a085c7658e931d82168458580371d8e3aec1728e2b0282068487a8060805f003c00382171d8e3a4c7608e6b0e760e4c764400f800e000c00a8bb725423bc47388ef50e760f9477b4003800a003c01e85a30b42025407480c91bf2000c707802f01e2342428f8419042237b46798e1f1fbd00be007803d005e0ec4684402f81d207440778dec800703246fc80e901e2342400181d1042237b2001c005001e00f42d180e901e234240648df901a60edc04a8249008e384c0fd802f009a383400192e9065e1ae43578061042205046f682e51b9903c600783b1007903be06482111bf1032600280e9008e032468482fb0245)))) (q (q (ReplayFast.packedGroup 6 0xb60df8d0b1a0e01e40dd402b837202e2014c001028e08b43398986804f22c40dc89da804b051c0004023828e06ca00bc1410b86139c0f840099496053a001c679207e41245048049004a00b2000c001013a198c33580a9263204b406b80030afe15ec67985e900120bac24782e9091a0e94578831701ba0dd4023828f00860664050803d015e012a004c0d7000215fc679857b00120274331866b002e068c14780230142032402240238002027433180d70afe19ac00480170346081433685330002035c2bd857f013a19ac3318009035e005c0d1828f0ad2169c1d686910bce4474054800101ae15fc2f4857b0b124c6409680030ca20ca407e807700b9005e14d9047024a03340f0400980020274331866b01524c6409680d7017e03040d681330afe43ac63f857b072617c46798375011a06bc2b4802b24d60a0c2d38039007a49d405780b0800300040d68191018202fc06b858901524c6400186510012015c00b8087033217c40118b2b06d60194144804f01b2146c2048aff168e2d143d081ce8047005c1d880d6802f00040d680b3013a19ac054905300fa011c01390fd004619e413a400181ae00041d880010332005c04e866b005206744f9851f006a005c4f993190002066401781e51656021c06b85890152000c328806b168a2c1c24b88fc80d704b4028d20711e614dc4f4402f8002066400b89f30a3e2cac04e866b0052067433680a9263200d40178ed92412125c92a8b06806b409c097840312b900be04c8f94805300040cc8017005d000600b809d0cda19ac05480290086011c0008035005d00060218047013a19b433580a9008a104c22680e1000209d438681fa808b02a40218047013a19b43358035835201aa014c017013a19b4331866b01ae43f4011819d04ea0f6413880350cf201242af80b5048e0e141a783150315008e04e866b01ae19b4054922b263200a40fc8049004607da014d3190152027433580d70cda48ac0238029043e01fc0228061054e3c5a014c0a9013a19ac06b866d2456011c87e843507ea00a40d48eff06fa049c75740298152027433580d70cda48ac02390fd086a17a405b8050802f027405480172032011c02181bd0105005e06b858901524c6409680030ca2066400b8639017602f406180c70052264c4798a308053021c06981bd013a19b43359319005201b48d9816b165201ec06f8f9503c5030e05e819901ae16240549319025a000c328812311e602e205ec199030602ec00b80030c72066404382a3013a19b498c80c7018628c4014806d017a2ca2063c2a301ae000c180832109e2064c7a18743015e1aa2061c5c50176021c151809d0cda4c64001802900da2ca451a80bd82c646cc0bd831f09e60a2c1a240bb8332035c2c480a9263204b44ed8297168902be28a804f875a011a00bc199010e2d6404380d70b1202a498c812d13d223045b340038006005c04381ad037a034c027809d0cd602bc054931916aa01b44868497163502be6988e8a80db290c7618192809f005c0278047075a035a027c425002e27dc0438b6d196a000c0699319013a035c0cc8b1b0b122d8c3d081ed15d23acc1328434802f02ec98c8b1b009e06a400b8b62809f02a45aa80032032011c4f8809d0cda19ac02740038006035c074809d02824c640d48b6300da2c6c00bc34b1e95000e5b680d7000602bc00483b1075a2cac02380a916aa146c1b54003815e005c06180b5000601f4013804701521132057c017053a33cc06180b50152081404e866b015e113405e8047039a010c06d90fa815f19ac06480a1015d02f679080bd1e35005e00b808d208202a406b85e9039a3c8478d8ea101aa032405ecb5526320b5490b401781ae005c00180a9263204b406480af0b1227dc5b181ed00aa2fa40b8400380063bfc05dd319015201b2001d0fd0d86011c054809d086a000a00bcb2b088e02ec00b83ad008e02a45aa851b1ce502ee004821101520274335866d0176011c1d6806a81772d5428d8d14815f07e406a80ae816f2b8457485db15b502c67b38f1d19e602348208f0b039a3ad436f81e913090236679904121020272043c0e901ad020e07186c521fa072a03ecb2b0cf23bfa035c413187e01aa037c1410a5901b65aa82d5163501467b181271e9d013e61f83f68097146c73e4045833e087c57f4043804e351c1788f4a804f049c1aa8d42803f009c0ea80210302007c03880b7071d009e011866b028a009c33c80b722c6158c2a2838e804f19ac0a290cd02a641142b24023804a00742a3802b004e008c4ae8043006e077c41d866b0cc619b43f38175008a33dc246842105ea0a7c80281610311011602180370cd61f9c00e802b004625742a38c3f0096013a021c01d0056008c4ae802500da151c013858901de0e3c5828c3f018603040de852b0096002c027817503fe43ac0ec82cb091a0a0c02182d3028e047409c88ab116226c409c88b5147204b40ac8beb047a198449f80450e1e07a4111895b114222a41aa8050809700ac1c78b050a56012c08c404f85ea002c2468174809709840b440458366366445a40438bd202a4023809d011a420407e927501fe485c021824b05aa25c2021c04706aa34e2012c001003a0094010802b00462574037857b204d009606b8001003a00860a3806e800302dc015838f004a) (q (ReplayFast.packedGroup 6 0x8400389e9004e008c268841c80474c644e2800d009607441a58589004500a6006804b0739009e98c89c5001a012c00389e903a20d2c2c489b709b2008e57d89ee80434c644e289f70ca2003402585890c52153c010803b004607441a58027030e26dc26c8934804f4c644e2834b001a16242a7802713b6139403784ef0d0a1fec3d68090804f4c644e2800d0b1213540234023a63227dc0108993138a02e4328800d0b12153c2d389e90c721e8439089b702be0094013402193de4c644e2800d00960f1c4db83770b121e6c65c8e3d076e089c12c817b169206c200ec0e90019004e2798b208023003406485d3037e01e403180038bd23592000c0012632003402b80e90066032402781050b1200a421f8ad300c100060018025263200640dd800d0366360c0848049000207e4004835c80034c6400680c90001000e006801107624c640dd800d21fa000c0128021036601c400e8079016a008c0098de7021202e2009c20b00260904644402390fa0d0c4fc4013808605f46f780ef0411004601181fd1d02375c03d8e7e801f1344154806e801b00940838013001e22c4486800d114e06cc0f48c7302d222d2006d3190022174c007890d0ca223dc470812d1162004c482811511aa456c08d88b500be00540064013801e03da008d319001e22c448688e111fa09f400888d5232a13640524011a632003c47e88b1121a09f432880f711c222ac00881b301a647cc0fc81c701a204b47c7808f1cd9004698c800f11fa22c4486827d0ca203dc2ea8269116a00140968c69020a0a1c5a7400f820e4c640158651001e0044084813f0c5a04b404b81b900264dec0224013a63200440078109027e025c0dc812d005619440188b070ba604540098a1f1e0a046a018d319025a194409f862d03da1a9450f82c500621f9418f831900d2058c279808480634c64088402ba632003c0188010801f041c4ed802b263227140078037007727dc04f80b8806f041c4ed8497001e0c7c1628319007a27da007d3190022041c4ed89c5092e02e40dc8135006e003c74080491685004698c803b13ee271405c8011132601640df807900fe1b945814059a63227dc05c83210ca2244c083812d13b606e43f280152395004698c803b017227144fb8059058a041c4ed81b9092e2504008407f8372041c4ed4059a632041c096803b13b64c644fb86510172244c48e83c9135d00ee083803a80230a5402c801080cb0b1403490010251017e14a82c50023196c141817b059a0f8c0084059a63204b420880c480774c6402c813f0076125c096807d026a017c09181ed23ca1544032405fa632016409f803b092e04b403e805f01160454095405fa632016409f803b092e04b40d0807c80b34c6402c8651020e04b402f807f002a01b458381ed1ef62d3a036c1b9092e01b44a080a709de0a0c371811f092101fe02f81b9020e00be98c80a3025a06fc00d814d02761b9c21289570e9600bc8978ab480bf041c01dc0590ca201fc02f803a80ff4c6457f812d00fa063405181ed002a2d1202fd319020e2bfc096805f00fe2d14040c2db015501fe08381151561017e083801523ba2d3202cd31900b2041c096813516362d5424b81b9014e006c3a281bf15da0054987821d00bd01f619686050c0e414203dc473263206ea03bc3b11a39018600481c918b61ed439782d9003321f405c4007804a018402585890bb617842b6865113de006406480f3120a01740f68053130a001c03b912100f9001e03080190bb619442c489ef01e60094482856d01920174029898503da012c003807b05b21cac3af842f06da467203dc5db13de0094482856d02124c6490b405382b62df40a181aa8033014c2ed89ef003201842c4856d01e626140df82a703d208943859147203e1d2416c8aed020a04248368c23242d014e0128c92803300942b690930ada018402981bf0031014e012804b00e208b46c185eb23e2014c2168a770295006600c80250ada176403d832b091e2c1498c9247027101ee98c80790ada485200cc07b0bb6018418f804b0b1217842f1856d0ca203cc51a91210032032402e8179130a01f698c8b130f420db405b4019a632009448281bf13de03cc444831f1626042400c898514b2467a00cc10900f2012c2b6814b009200942c485d314ee018c2668d131a16029c00d8195030a1d640db81b9003233f40e781dc80f7176c030831f13de009415f80f3120a28944c2872515c201ec04080c926322c4c26c819f00f2258203dc5cb1f9501de63989cd0d4a088415581b5141d0186030807705ce4c642ed856d004a2c4c36f8905021206fc03d81e50bd60b64686872d07061df41288ae080f724140df82e70ada0d4c69281e921f2261203bc01500c101b60dc84970452446a030d31900c2176c2b6805d1626009436f8107120a07b4084906d227606e424b87450f3e446c33e901480c301ac030856d026a0d4c98c813f00c201e40df82e71ac501ae01280f680c302e498c810700c2009407b813f092e042400a81230b1a07b4032cecd00bf0c3c70c401f802a01e2000c01f00010086010800080af10c4000404f94a60002025c145000101261718000808f27bc07289e28047008c0004045827e06ec98b4043812a0424044403d82c612e40bd4039854e256a01ac05f11c900be09f872912b5) (ReplayFast.packedGroup 5 0x9c00c812d002a238447b8115066629dc46a8ad9052a067c00940198ba60054005c0630d26066a000c001131a00440028001004a07340f49319001a16240738b6300420b6400a872b037e434a000c0270016001c328856d002200640118015004a0004080831f0642007c45a92ef058a105c92884d10216229a00fc079006d000600a856d0366000400f81bf0005008e00c800b000a15b40088025005607240168109004500b600288fc8047003406981f90022002416c8ea9203e01dc3a281490691006600c800b000e00440128023021203da011d31901a600542b68011004607940f4808900f206fc0188001005a359461b8fcf1545008e07b931901a600542b68079037e00c4000802d1a463f3c504903f18290066002812280174c6400c800b143e009c98c813f000e00142b692ef03f22554069803915a1006698c813f00220c8457b895a801700445ea801900164c642c74019a6324134008400ba63204fc00386391b9e194401c8101063e287c4ad82c50216134c0344005a632001400592552632001409f8019000e004431c81ed1b9e1634005865100ea23cc3d583fd1f261d5c15e8023156600fc5064023a6323eac2e5800700aa11dc26981208017009c98c8005027e00640038639002216340f68dcf00460f1c1b68a1d17821c2418f83b70015008e0139319000a04fc00c8007002218e40f68dcf0ca20f1c98c858d027e24940128053116900660029319163500160088019020a04240128005007622a40118c6911ad008e00881ed0b1a1364011403b804e00940f6858d0b9a46c47e587b5116a1cbc1e382d10542235a002c027004a004400c81090b1a194400283c70f422352002c005000e18e40128011003204240f688b500b6373c39592d70111001600c810518d2001c31c80250022006408481ed0b1a001445a805b1b9e1cac089875f138d001600386510022006408481ed0b1a0b1401d80050b8611dc020831f09a201a201dd319025a194401287a1188e234a013c04b0019008e2e58054804300944864019802216340f6913b0a6e008489f8b730c720062010c307002100663dc80070ae10046008800d004603bc4f440118042004400a89e28023004400389f680234c64013856d0042278c4e28019004a004445840278ada009c4fb8007004a22c401bc1bf006300c40bb91f11ac900c679e88471a7900ae2d3800c804f003401193190192009470e88b08047278c010c9f70b5a0084069854f03f202e443e800d0096002401181d106963a92011c00d0172008443e80d30a9e07e40048ea90ca216b4242858900a211bc7524021a63227dc006804b138a))) (q (ReplayFast.packedGroup 4 0x24a004c013001207e40698ea900f2001a007c013099a003c0564005802600440068589069609cc3ac81ed0032197c26680ad09a215743d1816d0f6a1094397800505b2041415b802511690066006858901023e1c479401380ce004400f800d09ce05b400881ed0b12000c0128013034a06fc0ad80cf0036040c325801917a9007e0068589015a2304219401b804e4c641ff4019804e0db2009d31911c1002e98c8b0e800f009447e4005837e043a001c0110246000c00680270b120f1c0268ccf01e5000e98c8123027e0044095818f021201aa000c0050006048c98c8003027e005400081150256067c012806b066a06fc03c8d548007009400880050006002c0098b6300ce001c24b8b44800f4c640848007025a029c3fd8cd5063e0c845a280651461004e0018011000200142b6800d005617a402e801900262d8a00cc02706da2fa43604013a33a004c03384d915a9004e5af84e70c5a01cc36e827916b628c43fd840a801700b4001d31900020054001800b0026045456c8445006a0b5447b40138ba60054031856d033617a484986c080174c6400180010ba600542b680790146018c0cd92171435000e00085d3002a002c00a80110002004c0df856d0032001c00a83350005006698c812d002a06fc5aa81b900362c6a009c90d2632) (q (ReplayFast.packedGroup 3 0x6e000800b00022d1c0038003003602b400c8011021201b200dc001001d00660008b6c8027001400e800116da001400380030022000400e8013001d00560af80048027001c002800d0b1200740058b590212056c0c7897f15b609a40148a32801f00944804009848a2db2003c015000b0094002800d01de00044808007000a00340778001037e002c03c84e7066606940cd803301a634f2003c005001a03bc0008b47000a009400680ef00220004078800b120204240dc802e800b2a240098011000a00240848006801300140078013000600445b180191456002200cc01b00322b5200dc02904d228c200cc3d7233a) (ReplayFast.packedGroup 2 0xa0074000800b001e001c000862b003600342c480190ca2004c00880030212007c0a48afd004200543a2834700122d6400b88f2802b001c36e80152339007e00d80110212007a010c00509ce134426c82a901360544508401f800a001c273815f00de467415484d100f9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36760 : (runProg 6 (evenMask 217) (s36760,get4 s36760 0) p36760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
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
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h56 h64 h78 h80 h84 h90 h91 h94 h98 h99 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s36760 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z924 20),(R (R Z5518 u56 56) u120 120),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1976 u98 98),Z6188,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u57 Z2941 57),(R (R Z7133 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4684 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5668 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z6456 u28 28),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R Z3233 u64 64),(R (R Z7457 u80 80) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4895 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z5772,Z1447,Z1447⟩,⟨(R Z2427 u43 43),(R Z6733 u80 80),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3500,(R Z7633 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z685 78),Z5305,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u107 (R u99 Z1793 99) 107),Z5918,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2652,(R Z6897 u108 108),Z2652,Z2652⟩,⟨Z3725,(R Z7839 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4248,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5550 u127 127),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6260,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2962 121),(R Z7196 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4777,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1177,(R (R Z5699 u56 56) u120 120),Z1177,Z1177⟩,⟨Z2260,(R Z6520 u108 108),Z2260,Z2260⟩,⟨Z3328,(R Z7512 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z5207 u90 90) u127 127),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1557,Z5818,Z1557,Z1557⟩,⟨(R Z2478 u64 64),Z6801,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3534,(R Z7696 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z722 7),(R Z5355 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1836,(R Z5992 u28 28),Z1836,Z1836⟩,⟨Z2700,Z6973,Z2700,Z2700⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4485,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u117 117),Z5601,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2071,(R Z6328 u80 80),Z2071,Z2071⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7248 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4838,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1245 57),(R (R Z5729 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2336,Z6580,Z2336,Z2336⟩,⟨Z3382,(R Z7541 u98 98),Z3382,Z3382⟩⟩,⟨⟨Z555,(R Z5257 u127 127),Z555,Z555⟩,⟨Z1606,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1606,Z1606⟩,⟨Z2530,Z6838,Z2530,Z2530⟩,⟨Z3613,(R Z7736 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z783,(R Z5376 u90 90),Z783,Z783⟩,⟨Z1894,Z6046,Z1894,Z1894⟩,⟨Z2745,Z7026,Z2745,Z2745⟩,Z3805⟩⟩,⟨⟨⟨Z163,(R (R Z4577 u56 56) u120 120),Z163,Z163⟩,⟨Z1108,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6382,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7349 u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4865 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1372 91),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6672,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3430,(R Z7591 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z5285,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u1 Z1678 1),(R (R Z5860 u56 56) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2599,(R Z6878 u108 108),Z2599,Z2599⟩,⟨Z3665,(R (R Z7764 u28 28) u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5404 u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1929,Z6116,Z1929,Z1929⟩,⟨Z2842,Z7084,Z2842,Z2842⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4019,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5525,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1987 7),Z6212,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z7143,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R Z4709 u56 56) u117 117) u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1148 7),Z5680,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6480 u108 108),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u126 Z3303 126),(R Z7488 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z456,(R (R Z4900 u117 117) u127 127),Z456,Z456⟩,⟨(R Z1469 u30 30),Z5777,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2432 107),Z6743,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3508,Z7642,Z3508,Z3508⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R Z5309 u117 117) u127 127),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z5956,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2666,Z6911,Z2666,Z2666⟩,⟨Z3735,Z7848,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4311 u90 90) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1027,(R Z5565 u127 127),Z1027,Z1027⟩,⟨Z2043,(R Z6280 u108 108),Z2043,Z2043⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7206,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4783 u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1196,(R (R Z5705 u56 56) u120 120),Z1196,Z1196⟩,⟨(R Z2266 u43 43),Z6532,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3341,(R Z7518 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z5232 u56 56) u120 120),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R Z1574 u27 27),(R Z5822 u127 127),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2501 u108 108),Z6807,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3566,Z7702,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z745 71),(R Z5361 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1843 u35 35),Z6010,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6990,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4524,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,Z5625,Z1076,Z1076⟩,⟨(R Z2079 u120 120),(R Z6342 u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3119 u123 123),(R Z7257 u98 98),(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4846 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5733,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2346,Z6594,Z2346,Z2346⟩,⟨Z3388,Z7558,Z3388,Z3388⟩⟩,⟨⟨Z564,(R Z5264 u117 117),Z564,Z564⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5845,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6846 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3617,(R (R Z7743 u28 28) u98 98),Z3617,Z3617⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5381 u90 90) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1899,Z6058,Z1899,Z1899⟩,⟨(R u62 Z2781 62),Z7042,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4624,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1118,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1118,Z1118⟩,⟨Z2140,Z6400,Z2140,Z2140⟩,⟨(R u126 Z3200 126),Z7383,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4879 u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u91 Z1381 91),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u126 Z2391 126),(R Z6692 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3439,(R Z7595 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z620 u14 14),Z5290,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1703 65),(R (R Z5865 u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2611 u98 98),Z6884,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3675,(R Z7768 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1948,(R Z6132 u28 28),Z1948,Z1948⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7097 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4047 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z976 20),Z5537,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2007 71),Z6226,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2950 121),Z7162,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z289,(R (R Z4719 u117 117) u127 127),Z289,Z289⟩,⟨(R u71 Z1163 71),Z5687,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6492,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3319,(R Z7493 u98 98),Z3319,Z3319⟩⟩,⟨⟨Z470,(R Z5195 u90 90),Z470,Z470⟩,⟨Z1485,(R Z5782 u127 127),Z1485,Z1485⟩,⟨(R Z2451 u127 127),(R Z6754 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3517,(R Z7683 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z705,(R (R Z5336 u90 90) u117 117),Z705,Z705⟩,⟨Z1818,(R Z5970 u80 80),Z1818,Z1818⟩,⟨(R u20 Z2675 20),Z6929,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4411 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R (R Z5574 u56 56) u120 120),Z1046,Z1046⟩,⟨(R Z2054 u56 56),(R Z6294 u80 80),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7227,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,Z5711,Z1222,Z1222⟩,⟨Z2306,(R Z6550 u28 28),Z2306,Z2306⟩,⟨Z3355,(R Z7526 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R (R Z5244 u56 56) u120 120),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u91 Z1580 91),(R Z5827 u127 127),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6816,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3589,(R (R Z7708 u98 98) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z751 71),(R Z5366 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1854 99),Z6020,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2729,(R Z6996 u28 28),Z2729,Z2729⟩,Z3780⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4539 u117 117),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1083,Z5630,Z1083,Z1083⟩,⟨Z2083,Z6356,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7270 u98 98),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4853,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5737 u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2354 62),(R (R Z6614 u98 98) u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3415,(R Z7568 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z575,Z5269,Z575,Z575⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5849 u117 117) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2572,(R Z6857 u98 98),Z2572,Z2572⟩,⟨Z3633,(R Z7754 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5393 u90 90) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u117 117),Z6080,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2815 126),Z7051,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z4640 u56 56) u120 120),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R Z1126 u94 94),Z5657,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2149,(R Z6412 u28 28),Z2149,Z2149⟩,⟨(R u126 Z3205 126),(R Z7418 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4883,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5764 u117 117),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2403,Z6710,Z2403,Z2403⟩,⟨Z3446,(R Z7607 u98 98),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z5295 u56 56) u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1723,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1723,Z1723⟩,⟨(R Z2634 u35 35),Z6888,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3691,Z7796,Z3691,Z3691⟩⟩,⟨⟨Z884,(R (R Z5413 u90 90) u117 117),Z884,Z884⟩,⟨Z1954,Z6162,Z1954,Z1954⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7108 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4215,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z983 20),Z5544,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6244,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2958 121),(R Z7168 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1171 71),Z5691,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2256,(R Z6502 u98 98),Z2256,Z2256⟩,⟨Z3323,Z7500,Z3323,Z3323⟩⟩,⟨⟨Z481,(R Z5201 u90 90),Z481,Z481⟩,⟨(R Z1496 u94 94),(R (R Z5786 u56 56) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2463,(R (R Z6789 u80 80) u108 108),Z2463,Z2463⟩,⟨Z3524,(R Z7692 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5348 u90 90) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1832,Z5980,Z1832,Z1832⟩,⟨(R u20 Z2682 20),Z6957,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4459 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,(R (R Z5583 u117 117) u127 127),Z1051,Z1051⟩,⟨Z2058,(R Z6308 u80 80),Z2058,Z2058⟩,⟨(R u57 Z3029 57),Z7243,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4830,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5716 u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2318,(R Z6560 u28 28),Z2318,Z2318⟩,⟨Z3375,(R Z7530 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z548,Z5251,Z548,Z548⟩,⟨(R u91 Z1585 91),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2512 57),(R Z6829 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,Z7725,Z3596,Z3596⟩⟩,⟨⟨Z777,(R Z5371 u90 90),Z777,Z777⟩,⟨Z1879,Z6030,Z1879,Z1879⟩,⟨Z2740,(R (R Z7012 u98 98) u108 108),Z2740,Z2740⟩,Z3786⟩⟩,⟨⟨⟨Z141,(R Z4551 u127 127),Z141,Z141⟩,⟨(R Z1102 u30 30),(R Z5639 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2117 121),(R Z6362 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4861,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5742 u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2365 62),(R Z6660 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3424,(R Z7584 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5273 u117 117),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5854 u56 56) u120 120),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2584,Z6869,Z2584,Z2584⟩,⟨Z3653,(R (R Z7759 u28 28) u108 108),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z849 65),(R Z5397 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,Z6100,Z1925,Z1925⟩,⟨Z2825,(R Z7077 u80 80),Z2825,Z2825⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4663 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5664,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2159,Z6440,Z2159,Z2159⟩,⟨Z3229,(R (R Z7448 u28 28) u80 80),Z3229,Z3229⟩⟩,⟨⟨(R u65 Z421 65),Z4887,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1427 91),Z5768,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2415,Z6725,Z2415,Z2415⟩,⟨Z3471,Z7625,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5300 u56 56) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1732,Z5874,Z1732,Z1732⟩,⟨Z2643,Z6892,Z2643,Z2643⟩,⟨Z3710,(R Z7811 u98 98),Z3710,Z3710⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5417 u90 90) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1972 u98 98),(R Z6176 u80 80),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u57 Z2936 57),Z7123,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3983,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z943 u27 27),(R Z5520 u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1977,Z6192,Z1977,Z1977⟩,⟨(R u57 Z2942 57),(R Z7135 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4696 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5669 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2185 u108 108),Z6460,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3234 u64 64),(R (R Z7463 u80 80) u98 98),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z436,(R Z4897 u127 127),Z436,Z436⟩,⟨Z1458,(R Z5773 u127 127),Z1458,Z1458⟩,⟨(R u107 Z2428 107),Z6734,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3501,Z7638,Z3501,Z3501⟩⟩,⟨⟨(R u78 Z687 78),(R Z5306 u127 127),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u99 Z1794 99),Z5947,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u99 Z2655 99),Z6898,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3729,Z7842,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4251 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u20 Z995 20) u28 28),Z5559,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u71 Z2023 71),(R Z6264 u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),(R Z7197 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4778,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,(R Z5701 u127 127),Z1182,Z1182⟩,⟨Z2261,Z6524,Z2261,Z2261⟩,⟨Z3331,Z7513,Z3331,Z3331⟩⟩,⟨⟨(R Z515 u43 43),Z5222,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1562,(R Z5819 u117 117),Z1562,Z1562⟩,⟨(R Z2480 u64 64),(R Z6802 u108 108),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3550,Z7699,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z723 7),(R Z5356 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1837,Z5996,Z1837,Z1837⟩,⟨Z2706,Z6976,Z2706,Z2706⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4501 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1073 u117 117),Z5602,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2074,(R Z6332 u80 80),Z2074,Z2074⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7252 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4839,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1254 57),Z5730,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2342,Z6584,Z2342,Z2342⟩,⟨Z3384,(R (R Z7542 u98 98) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z557,Z5258,Z557,Z557⟩,⟨Z1614,(R Z5837 u127 127),Z1614,Z1614⟩,⟨(R u121 Z2535 121),(R (R Z6840 u28 28) u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3614,(R (R Z7737 u28 28) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z811,(R (R Z5378 u90 90) u117 117),Z811,Z811⟩,⟨Z1895,Z6048,Z1895,Z1895⟩,⟨Z2772,(R Z7027 u108 108),Z2772,Z2772⟩,Z3806⟩⟩,⟨⟨⟨Z180,(R (R Z4579 u56 56) u120 120),Z180,Z180⟩,⟨Z1112,(R Z5648 u117 117),Z1112,Z1112⟩,⟨(R u121 Z2126 121),Z6384,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3195 126),(R (R Z7358 u28 28) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4866,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1373 91),(R Z5748 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u126 Z2386 126),Z6680,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3433,(R Z7592 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z599,Z5286,Z599,Z599⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2607 u98 98),(R Z6879 u108 108),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3666,(R (R Z7765 u28 28) u108 108),Z3666,Z3666⟩⟩,⟨⟨Z859,(R (R (R Z5405 u56 56) u90 90) u120 120),Z859,Z859⟩,⟨Z1931,Z6120,Z1931,Z1931⟩,⟨Z2843,Z7086,Z2843,Z2843⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4035 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z971 20),(R (R Z5529 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1992 7),Z6216,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z7146 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z270,(R (R (R Z4711 u56 56) u117 117) u120 120),Z270,Z270⟩,⟨(R u7 Z1149 7),(R Z5683 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6484,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R u126 Z3306 126),Z7490,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z460,(R (R Z4901 u56 56) u120 120),Z460,Z460⟩,⟨(R Z1470 u30 30),(R Z5778 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2434 107),(R Z6744 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3509,(R Z7649 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R (R Z5310 u56 56) u120 120),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z5960,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2668,Z6920,Z2668,Z2668⟩,⟨Z3737,(R Z7850 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4371,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z5566,Z1032,Z1032⟩,⟨Z2045,Z6284,Z2045,Z2045⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7210,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4789 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u20 Z1199 20),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2295,(R Z6534 u28 28),Z2295,Z2295⟩,⟨Z3351,Z7520,Z3351,Z3351⟩⟩,⟨⟨(R u91 Z522 91),Z5239,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1577,Z5823,Z1577,Z1577⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6808 u28 28),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3568,Z7703,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5362 u90 90) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1844,Z6011,Z1844,Z1844⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6992 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4527,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z5626,Z1077,Z1077⟩,⟨(R Z2080 u120 120),(R Z6344 u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7261 u108 108),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z336 7),Z4847,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),(R Z5734 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2347,Z6596,Z2347,Z2347⟩,⟨Z3390,Z7559,Z3390,Z3390⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z5265 u56 56) u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1637,(R Z5846 u127 127),Z1637,Z1637⟩,⟨(R u121 Z2548 121),(R Z6847 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,(R (R (R Z7744 u28 28) u98 98) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z823 1),(R Z5390 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,Z6060,Z1902,Z1902⟩,⟨(R u62 Z2789 62),Z7044,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3830⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4636 u117 117),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1121,Z5653,Z1121,Z1121⟩,⟨Z2141,Z6404,Z2141,Z2141⟩,⟨(R u126 Z3201 126),(R Z7406 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z387,(R (R Z4880 u56 56) u120 120),Z387,Z387⟩,⟨(R u91 Z1384 91),(R Z5752 u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6694 u108 108),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3441,(R Z7596 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z621 u14 14),(R Z5291 u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1704 65),(R (R Z5866 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u98 98),Z6885,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3677,(R Z7787 u108 108),Z3677,Z3677⟩⟩,⟨⟨(R u20 Z877 20),(R Z5410 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1949,Z6136,Z1949,Z1949⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7098,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4191 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z977 20),(R Z5538 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6232,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2951 121),(R Z7163 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4721 u56 56) u120 120),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1165 71),Z5688,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2253,(R Z6496 u28 28),Z2253,Z2253⟩,⟨Z3320,Z7496,Z3320,Z3320⟩⟩,⟨⟨(R u78 Z473 78),(R Z5197 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1487,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1487,Z1487⟩,⟨Z2454,(R Z6760 u108 108),Z2454,Z2454⟩,⟨Z3519,(R Z7684 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1829,(R Z5972 u80 80),Z1829,Z1829⟩,⟨(R u20 Z2676 20),Z6931,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4419 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1047,(R (R Z5578 u56 56) u120 120),Z1047,Z1047⟩,⟨(R Z2055 u56 56),(R Z6296 u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7239,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4822 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R Z5713 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2310,(R Z6552 u28 28),Z2310,Z2310⟩,⟨Z3359,(R (R Z7527 u28 28) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z5246 u127 127),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1581,(R (R Z5829 u56 56) u120 120),Z1581,Z1581⟩,⟨(R (R Z2506 u80 80) u108 108),Z6817,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3591,(R Z7711 u98 98),Z3591,Z3591⟩⟩,⟨⟨(R Z754 u80 80),(R Z5367 u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1863,Z6022,Z1863,Z1863⟩,⟨Z2732,(R (R Z6997 u28 28) u108 108),Z2732,Z2732⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4541 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5631 u127 127),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6358,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7283 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4855 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5739 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2356 62),(R Z6622 u98 98),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3417,(R Z7578 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z580,Z5270,Z580,Z580⟩,⟨(R Z1654 u94 94),(R (R Z5850 u56 56) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2576,(R Z6858 u98 98),Z2576,Z2576⟩,⟨Z3635,(R (R Z7755 u28 28) u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1921 u117 117),Z6084,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2816 126),Z7052,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3841⟩⟩,⟨⟨⟨Z194,(R Z4647 u127 127),Z194,Z194⟩,⟨(R Z1127 u94 94),(R (R Z5660 u56 56) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,Z6416,Z2151,Z2151⟩,⟨(R u126 Z3207 126),(R (R Z7434 u28 28) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4884,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5765 u56 56) u120 120),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2404,Z6712,Z2404,Z2404⟩,⟨Z3447,(R Z7611 u98 98),Z3447,Z3447⟩⟩,⟨⟨(R u78 Z628 78),Z5296,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1724,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1724,Z1724⟩,⟨Z2635,Z6889,Z2635,Z2635⟩,⟨Z3696,(R (R Z7808 u98 98) u108 108),Z3696,Z3696⟩⟩,⟨⟨Z897,(R (R (R Z5414 u90 90) u117 117) u127 127),Z897,Z897⟩,⟨Z1965,Z6164,Z1965,Z1965⟩,⟨(R (R Z2877 u117 117) u127 127),Z7113,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4224,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z986 20),Z5545,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2018 71),Z6248,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),(R Z7169 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z296,(R Z4768 u90 90),Z296,Z296⟩,⟨(R u71 Z1172 71),(R Z5692 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2257,Z6512,Z2257,Z2257⟩,⟨Z3324,(R Z7502 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z5204 u90 90) u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1497 u94 94),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2472,Z6793,Z2472,Z2472⟩,⟨Z3525,(R (R Z7693 u28 28) u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1833,Z5984,Z1833,Z1833⟩,⟨(R u20 Z2686 20),(R Z6961 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4469,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,(R (R Z5584 u56 56) u120 120),Z1054,Z1054⟩,⟨Z2061,(R (R Z6312 u28 28) u80 80),Z2061,Z2061⟩,⟨Z3071,(R Z7244 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),(R Z4834 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5725,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2319,(R Z6562 u28 28),Z2319,Z2319⟩,⟨Z3376,Z7534,Z3376,Z3376⟩⟩,⟨⟨Z550,(R Z5254 u117 117),Z550,Z550⟩,⟨(R u91 Z1590 91),(R Z5833 u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2515 57),Z6834,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3606,(R Z7728 u108 108),Z3606,Z3606⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z5372 u90 90) u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1885,Z6032,Z1885,Z1885⟩,⟨Z2741,Z7022,Z2741,Z2741⟩,Z3789⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4559,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1103,(R (R Z5640 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u121 Z2119 121),(R Z6364 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7338,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4862,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1368 91),(R (R Z5744 u56 56) u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u126 Z2377 126),Z6664,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,Z7586,Z3425,Z3425⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z5274 u56 56) u120 120),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1659,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1659,Z1659⟩,⟨Z2585,(R Z6874 u108 108),Z2585,Z2585⟩,⟨Z3658,(R Z7761 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1926,Z6104,Z1926,Z1926⟩,⟨Z2836,(R (R Z7078 u80 80) u108 108),Z2836,Z2836⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4680 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5665,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2160,Z6442,Z2160,Z2160⟩,⟨Z3230,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3230,Z3230⟩⟩,⟨⟨(R u65 Z422 65),(R Z4890 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1430 91),Z5769,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2417,Z6726,Z2417,Z2417⟩,⟨Z3472,(R Z7628 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z635 78),Z5301,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1734,Z5890,Z1734,Z1734⟩,⟨(R u99 Z2645 99),(R Z6893 u98 98),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3712,(R (R Z7814 u98 98) u108 108),Z3712,Z3712⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5513,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1973 u98 98),Z6178,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u57 Z2938 57),Z7127,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4007,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z954 91),Z5522,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u7 Z1981 7),(R Z6196 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2943 57),Z7140,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z247,(R (R Z4699 u56 56) u120 120),Z247,Z247⟩,⟨(R u7 Z1145 7),Z5670,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6472,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R Z3235 u64 64),(R (R Z7466 u80 80) u98 98),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z440,(R (R (R Z4898 u56 56) u117 117) u120 120),Z440,Z440⟩,⟨Z1461,(R Z5775 u117 117),Z1461,Z1461⟩,⟨Z2429,Z6735,Z2429,Z2429⟩,⟨Z3503,(R Z7639 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5950,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u99 Z2658 99),Z6899,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3732,(R Z7844 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4263 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5562 u117 117),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2030,Z6272,Z2030,Z2030⟩,⟨(R (R u121 Z2964 121) u123 123),(R (R Z7198 u80 80) u108 108),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4780 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u20 Z1187 20),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2262,Z6526,Z2262,Z2262⟩,⟨Z3333,(R Z7514 u98 98),Z3333,Z3333⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z5225,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1563,(R (R Z5820 u56 56) u120 120),Z1563,Z1563⟩,⟨Z2482,Z6804,Z2482,Z2482⟩,⟨Z3563,Z7700,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5359 u90 90) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1838,(R Z5998 u98 98),Z1838,Z1838⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6978 u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4503 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1074 u117 117),(R (R Z5605 u56 56) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2077 u120 120),(R (R Z6336 u80 80) u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3115,(R (R Z7253 u28 28) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4842,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5731 u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2344,(R Z6588 u108 108),Z2344,Z2344⟩,⟨Z3385,(R Z7544 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z559,Z5261,Z559,Z559⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5840 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z6843 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,(R Z7738 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,Z6052,Z1897,Z1897⟩,⟨(R u62 Z2777 62),(R Z7038 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3808⟩⟩,⟨⟨⟨Z182,(R Z4587 u127 127),Z182,Z182⟩,⟨Z1114,(R (R Z5649 u117 117) u127 127),Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z6392,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3197 126),(R Z7360 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4867 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1375 91),(R (R Z5749 u117 117) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2388 126),Z6682,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3434,(R (R Z7593 u28 28) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z615,(R Z5288 u117 117),Z615,Z615⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5862 u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2608,(R Z6880 u108 108),Z2608,Z2608⟩,⟨Z3670,(R Z7766 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z864,(R Z5406 u90 90),Z864,Z864⟩,⟨Z1937,Z6124,Z1937,Z1937⟩,⟨(R Z2849 u56 56),Z7090,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4036 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z973 20),Z5532,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1993 7),(R Z6220 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R Z7147 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1158 71),(R (R Z5684 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6486,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7491 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4902 u56 56) u120 120) u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1471 u30 30),(R Z5779 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2438 107),Z6746,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3512,(R Z7650 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5964,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u20 Z2670 20),Z6923,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3738,(R Z7851 u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4392,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1038,(R Z5568 u117 117),Z1038,Z1038⟩,⟨Z2052,Z6288,Z2052,Z2052⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4793 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1206 u56 56),Z5709,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2297,(R Z6536 u28 28),Z2297,Z2297⟩,⟨Z3352,Z7521,Z3352,Z3352⟩⟩,⟨⟨(R u107 Z526 107),Z5241,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1578 u27 27),(R Z5824 u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6813,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3569,Z7704,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z748 71),(R Z5363 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1850 99),Z6012,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2722,(R (R Z6993 u28 28) u98 98),Z2722,Z2722⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4528,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R Z5628 u117 117),Z1079,Z1079⟩,⟨(R Z2081 u120 120),(R Z6348 u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3121 u108 108) u123 123),Z7263,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4848 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R (R Z5735 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2348,Z6600,Z2348,Z2348⟩,⟨Z3412,(R Z7562 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R Z572 u28 28),Z5266,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1641,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1641,Z1641⟩,⟨(R Z2556 u117 117),Z6851,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3619,(R (R Z7746 u28 28) u98 98),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z828 1),(R Z5391 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1908,Z6068,Z1908,Z1908⟩,⟨(R u62 Z2790 62),Z7048,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4637 u56 56) u120 120),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1123 u94 94),Z5655,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2145,Z6408,Z2145,Z2145⟩,⟨(R u126 Z3202 126),(R (R Z7407 u80 80) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4881,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5761,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6700 u108 108),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3443,(R Z7601 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R Z623 u14 14),Z5292,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1718,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1718,Z1718⟩,⟨Z2613,(R Z6886 u80 80),Z2613,Z2613⟩,⟨Z3689,(R Z7792 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z5411 u90 90) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1950,Z6148,Z1950,Z1950⟩,⟨(R (R Z2874 u117 117) u120 120),Z7102,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4199,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z980 20),(R (R Z5539 u56 56) u120 120),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2012 71),(R Z6236 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),Z7165,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4723 u56 56) u120 120),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1167 71),(R Z5689 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,Z6498,Z2254,Z2254⟩,⟨Z3321,(R Z7497 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z477 78),(R Z5198 u90 90),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1490,(R Z5784 u117 117),Z1490,Z1490⟩,⟨Z2459,(R (R Z6783 u28 28) u80 80),Z2459,Z2459⟩,⟨Z3521,(R Z7688 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5339 u90 90) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1830,Z5974,Z1830,Z1830⟩,⟨Z2680,(R Z6940 u80 80),Z2680,Z2680⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4420 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1049,Z1049⟩,⟨(R Z2056 u56 56),(R Z6300 u80 80),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3019 57),(R Z7240 u98 98),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4823 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5714 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2313,(R (R Z6555 u28 28) u108 108),Z2313,Z2313⟩,⟨Z3372,(R Z7528 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z546,Z5248,Z546,Z546⟩,⟨Z1582,Z5830,Z1582,Z1582⟩,⟨Z2507,(R Z6819 u28 28),Z2507,Z2507⟩,⟨Z3593,Z7722,Z3593,Z3593⟩⟩,⟨⟨Z764,(R (R Z5369 u90 90) u117 117),Z764,Z764⟩,⟨(R (R Z1870 u98 98) u108 108),Z6024,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2735,(R Z6999 u28 28),Z2735,Z2735⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4543 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5634 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6359,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7288 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4856 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1312 u28 28),(R (R Z5740 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2360 62),(R Z6628 u98 98),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3420,Z7579,Z3420,Z3420⟩⟩,⟨⟨Z586,Z5271,Z586,Z586⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R (R Z5851 u56 56) u120 120) u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2581,(R (R Z6859 u98 98) u108 108),Z2581,Z2581⟩,⟨Z3637,(R Z7756 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u65 Z845 65),(R Z5395 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1923 u117 117),Z6092,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2818 126),(R Z7068 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4648 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),Z5661,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2154,Z6428,Z2154,Z2154⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7435 u80 80),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4885 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5766,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2409,Z6713,Z2409,Z2409⟩,⟨Z3469,(R Z7623 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z629 78),(R Z5297 u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1726,(R (R Z5871 u117 117) u127 127),Z1726,Z1726⟩,⟨(R Z2637 u35 35),Z6890,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3707,(R Z7809 u98 98),Z3707,Z3707⟩⟩,⟨⟨Z909,(R (R (R Z5415 u56 56) u90 90) u120 120),Z909,Z909⟩,⟨Z1966,Z6168,Z1966,Z1966⟩,⟨(R u57 Z2933 57),(R Z7118 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4227,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z989 20),(R Z5547 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2019 71),Z6252,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),(R (R Z7192 u28 28) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4771,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),(R (R Z5695 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2258,Z6514,Z2258,Z2258⟩,⟨Z3325,(R Z7508 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1498 u94 94),(R Z5788 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2475 u64 64),Z6795,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3528,(R Z7694 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z719 7),(R Z5352 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1834,Z5986,Z1834,Z1834⟩,⟨Z2694,Z6965,Z2694,Z2694⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4473,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1060,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1060,Z1060⟩,⟨Z2067,(R Z6316 u80 80),Z2067,Z2067⟩,⟨(R Z3092 u64 64),Z7246,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4835 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,Z5726,Z1235,Z1235⟩,⟨Z2320,(R Z6564 u28 28),Z2320,Z2320⟩,⟨Z3378,(R Z7535 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z551,(R (R Z5255 u56 56) u120 120),Z551,Z551⟩,⟨(R u91 Z1591 91),(R (R Z5834 u117 117) u127 127),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2516 57),(R Z6835 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3610,(R Z7729 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R Z780 u14 14),(R Z5374 u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1888,Z6040,Z1888,Z1888⟩,⟨Z2743,(R Z7023 u108 108),Z2743,Z2743⟩,Z3801⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4567,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1105,(R Z5642 u127 127),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6368,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 Z3181 62),Z7344,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4863,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1369 91),Z5745,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u126 Z2380 126),Z6666,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,(R Z7588 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z596 u108 108),Z5275,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u1 Z1666 1),(R Z5858 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2586,Z6876,Z2586,Z2586⟩,⟨Z3661,(R Z7762 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z853 65),(R Z5401 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1927,Z6108,Z1927,Z1927⟩,⟨Z2839,(R Z7081 u80 80),Z2839,Z2839⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4681 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),Z5666,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2161,Z6448,Z2161,Z2161⟩,⟨Z3231,(R (R Z7450 u28 28) u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4891 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1439,(R Z5770 u117 117),Z1439,Z1439⟩,⟨(R Z2423 u43 43),(R Z6727 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3473,(R Z7629 u108 108),Z3473,Z3473⟩⟩,⟨⟨Z651,(R Z5302 u127 127),Z651,Z651⟩,⟨Z1735,Z5898,Z1735,Z1735⟩,⟨Z2646,Z6895,Z2646,Z2646⟩,⟨Z3713,Z7834,Z3713,Z3713⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5514,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1974,Z6180,Z1974,Z1974⟩,⟨(R u57 Z2939 57),(R Z7128 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4011,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z958 91),Z5524,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1986 7),Z6200,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2944 57),(R Z7141 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4700 u56 56) u120 120),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1146 7),(R Z5671 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2187 u98 98),Z6476,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u126 Z3302 126),(R (R Z7479 u80 80) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z450,(R Z4899 u117 117),Z450,Z450⟩,⟨Z1464,(R (R Z5776 u56 56) u120 120),Z1464,Z1464⟩,⟨Z2431,Z6737,Z2431,Z2431⟩,⟨Z3505,Z7641,Z3505,Z3505⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R Z5308 u117 117),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u99 Z1797 99),Z5954,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2661 u123 123),Z6900,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3733,(R Z7845 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5563 u56 56) u120 120),Z1023,Z1023⟩,⟨Z2041,Z6276,Z2041,Z2041⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7200 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4781 u56 56) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u20 Z1193 20),(R (R Z5704 u117 117) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2264 u43 43),Z6528,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3337,Z7517,Z3337,Z3337⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z5231 u117 117),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1568,Z5821,Z1568,Z1568⟩,⟨Z2488,Z6805,Z2488,Z2488⟩,⟨Z3564,(R Z7701 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1841 u35 35),Z6008,(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6980,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4504 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1075 u117 117),(R (R Z5614 u56 56) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2078,(R Z6340 u80 80),Z2078,Z2078⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z7255 u28 28),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨Z334,Z4843,Z334,Z334⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5732,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2345,Z6592,Z2345,Z2345⟩,⟨Z3386,(R Z7557 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z561,Z5262,Z561,Z561⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5844 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,(R (R Z7742 u28 28) u98 98),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z817 1),(R Z5380 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1898,Z6056,Z1898,Z1898⟩,⟨(R u62 Z2780 62),Z7039,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3823⟩⟩,⟨⟨⟨Z185,Z4623,Z185,Z185⟩,⟨Z1115,(R (R Z5650 u56 56) u120 120),Z1115,Z1115⟩,⟨Z2136,Z6394,Z2136,Z2136⟩,⟨(R u126 Z3198 126),Z7365,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4877,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1379 91),(R (R Z5750 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6688,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3437,(R Z7594 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z618,(R (R Z5289 u56 56) u120 120),Z618,Z618⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2610 u98 98),Z6883,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3672,(R Z7767 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u20 Z866 20),(R (R Z5407 u90 90) u127 127),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1945,Z6128,Z1945,Z1945⟩,⟨(R Z2850 u56 56),(R Z7091 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4039 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z974 20),Z5536,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1997 7),Z6224,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2948 57),Z7158,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4716 u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1161 71),Z5685,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6488,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3318,Z7492,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z467 78),(R Z4903 u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1472 u30 30),(R (R Z5780 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2440 107),(R Z6749 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3515,Z7675,Z3515,Z3515⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R Z5312 u127 127),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5968,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2674,Z6926,Z2674,Z2674⟩,Z3739⟩⟩,⟨⟨⟨Z35,(R Z4408 u117 117),Z35,Z35⟩,⟨Z1044,(R (R Z5569 u56 56) u120 120),Z1044,Z1044⟩,⟨(R Z2053 u56 56),Z6292,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7222,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4795 u90 90) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,Z5710,Z1210,Z1210⟩,⟨Z2304,(R Z6548 u28 28),Z2304,Z2304⟩,⟨Z3353,(R (R Z7523 u28 28) u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z5243 u117 117),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R Z1579 u27 27),(R (R Z5825 u56 56) u120 120),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2504 u80 80),(R Z6814 u108 108),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3570,(R Z7707 u98 98),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z749 71),(R Z5365 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1851 99),(R Z6016 u108 108),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2723,(R Z6995 u28 28),Z2723,Z2723⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4537 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R (R Z5629 u56 56) u120 120),Z1082,Z1082⟩,⟨(R Z2082 u120 120),Z6352,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3124,(R Z7267 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z338 7),Z4849,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1296,Z5736,Z1296,Z1296⟩,⟨(R u62 Z2351 62),(R Z6608 u98 98),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3413,Z7566,Z3413,Z3413⟩⟩,⟨⟨Z574,(R Z5267 u127 127),Z574,Z574⟩,⟨Z1650,(R Z5848 u117 117),Z1650,Z1650⟩,⟨Z2560,(R Z6852 u108 108),Z2560,Z2560⟩,⟨Z3620,(R (R Z7747 u28 28) u98 98),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z830 1),(R Z5392 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1919,Z6077,Z1919,Z1919⟩,⟨(R u62 Z2792 62),(R Z7049 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3835⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z4639 u56 56) u120 120),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R Z1124 u94 94),Z5656,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2147,(R Z6410 u28 28),Z2147,Z2147⟩,⟨(R u126 Z3204 126),(R (R Z7413 u28 28) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4882 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5762,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2401,Z6708,Z2401,Z2401⟩,⟨Z3445,Z7603,Z3445,Z3445⟩⟩,⟨⟨Z625,(R Z5294 u117 117),Z625,Z625⟩,⟨Z1720,(R Z5868 u127 127),Z1720,Z1720⟩,⟨Z2620,Z6887,Z2620,Z2620⟩,⟨Z3690,(R Z7793 u108 108),Z3690,Z3690⟩⟩,⟨⟨Z882,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z882,Z882⟩,⟨Z1953,Z6160,Z1953,Z1953⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7103 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4203,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z982 20),(R Z5541 u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2013 71),Z6240,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),Z7166,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z292,(R (R Z4724 u56 56) u120 120),Z292,Z292⟩,⟨(R u71 Z1169 71),(R (R Z5690 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2255,Z6500,Z2255,Z2255⟩,⟨Z3322,Z7499,Z3322,Z3322⟩⟩,⟨⟨(R u78 Z479 78),(R Z5200 u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1495 u94 94),(R (R Z5785 u117 117) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2461,(R Z6788 u80 80),Z2461,Z2461⟩,⟨Z3522,(R (R Z7689 u28 28) u98 98),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z713 7),(R Z5346 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1831,Z5976,Z1831,Z1831⟩,⟨(R u20 Z2681 20),(R Z6955 u108 108),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4453 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1050,(R Z5582 u117 117),Z1050,Z1050⟩,⟨Z2057,(R Z6304 u80 80),Z2057,Z2057⟩,⟨(R u57 Z3020 57),Z7242,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4827,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5715,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2316,(R (R Z6556 u28 28) u108 108),Z2316,Z2316⟩,⟨Z3373,(R Z7529 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z547,Z5250,Z547,Z547⟩,⟨(R u91 Z1584 91),(R Z5831 u127 127),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2509 57),Z6824,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,(R Z7723 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z775,(R (R (R Z5370 u56 56) u90 90) u120 120),Z775,Z775⟩,⟨Z1871,Z6028,Z1871,Z1871⟩,⟨Z2738,Z7003,Z2738,Z2738⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4549 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5635 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2115 121),Z6360,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7292,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4858 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1313 u30 30),Z5741,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u62 Z2362 62),Z6656,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3422,Z7583,Z3422,Z3422⟩⟩,⟨⟨(R Z593 u80 80),Z5272,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5852 u127 127),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2582,(R Z6861 u98 98),Z2582,Z2582⟩,⟨Z3641,(R Z7757 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5396 u90 90) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z6094,Z1924,Z1924⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7073 u80 80),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4659 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5662 u127 127),Z1129,Z1129⟩,⟨Z2157,(R Z6436 u108 108),Z2157,Z2157⟩,⟨Z3228,(R Z7443 u80 80),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4886 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1426 91),(R Z5767 u127 127),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2411,(R Z6723 u98 98),Z2411,Z2411⟩,⟨Z3470,Z7624,Z3470,Z3470⟩⟩,⟨⟨(R u78 Z631 78),(R Z5299 u117 117),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1729,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1729,Z1729⟩,⟨(R u99 Z2642 99),(R Z6891 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3708,(R Z7810 u98 98),Z3708,Z3708⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1971 u98 98),Z6172,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u57 Z2935 57),Z7119,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4243 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5548 u56 56) u120 120),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6256 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2961 121),(R (R Z7194 u80 80) u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4773,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),Z5696,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2259,Z6516,Z2259,Z2259⟩,⟨Z3326,Z7510,Z3326,Z3326⟩⟩,⟨⟨Z493,(R Z5206 u90 90),Z493,Z493⟩,⟨Z1553,Z5817,Z1553,Z1553⟩,⟨(R Z2477 u64 64),(R Z6796 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3531,(R Z7695 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),(R Z5353 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1835,Z5988,Z1835,Z1835⟩,⟨Z2695,(R Z6972 u28 28),Z2695,Z2695⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4475,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1070,(R (R Z5595 u56 56) u120 120),Z1070,Z1070⟩,⟨Z2069,(R (R Z6320 u80 80) u98 98),Z2069,Z2069⟩,⟨(R (R Z3093 u28 28) u64 64),Z7247,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4837 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),(R Z5728 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2332,(R Z6568 u28 28),Z2332,Z2332⟩,⟨Z3380,Z7537,Z3380,Z3380⟩⟩,⟨⟨Z553,Z5256,Z553,Z553⟩,⟨(R Z1603 u127 127),(R (R Z5835 u56 56) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2518 57),Z6837,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,Z7732,Z3611,Z3611⟩⟩,⟨⟨(R Z782 u14 14),(R Z5375 u90 90),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1893,(R Z6044 u80 80),Z1893,Z1893⟩,⟨Z2744,Z7024,Z2744,Z2744⟩,Z3803⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4576 u117 117),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1106,(R (R Z5644 u56 56) u120 120),Z1106,Z1106⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6380,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3191 62),Z7348,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4864 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1370 91),(R Z5746 u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u126 Z2382 126),Z6669,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,(R (R Z7589 u28 28) u98 98),Z3428,Z3428⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z5276 u127 127),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u1 Z1677 1),(R (R Z5859 u117 117) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2590,Z6877,Z2590,Z2590⟩,⟨Z3663,(R (R Z7763 u28 28) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5402 u90 90) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,(R Z6112 u80 80),Z1928,Z1928⟩,⟨Z2840,Z7082,Z2840,Z2840⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4683 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z5667,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2162,Z6452,Z2162,Z2162⟩,⟨(R Z3232 u64 64),(R (R Z7453 u80 80) u98 98),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4893 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5771 u56 56) u120 120),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2425,Z6731,Z2425,Z2425⟩,⟨Z3475,Z7632,Z3475,Z3475⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5304 u56 56) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1736,Z5910,Z1736,Z1736⟩,⟨(R u99 Z2649 99),Z6896,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3715,Z7836,Z3715,Z3715⟩⟩,⟨⟨Z917,(R Z5517 u117 117),Z917,Z917⟩,⟨(R Z1975 u98 98),Z6184,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u57 Z2940 57),(R Z7132 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36760 ok36760)
