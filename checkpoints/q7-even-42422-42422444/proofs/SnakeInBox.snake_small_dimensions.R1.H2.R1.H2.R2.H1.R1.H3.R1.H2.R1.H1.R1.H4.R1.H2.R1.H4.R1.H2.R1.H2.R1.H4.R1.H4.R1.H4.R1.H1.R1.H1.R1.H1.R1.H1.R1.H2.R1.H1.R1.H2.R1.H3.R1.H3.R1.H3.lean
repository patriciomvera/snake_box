import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s37475 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 999900283486847014) (lf 90117)) (node (lf 12953329809) (lf 1008889885857841176) (lf 12953329809) (lf 12953329809)) (node (lf 13758931077) (lf 918839882871832640) (lf 13758931077) (lf 13758931077)) (node (lf 1657385143260479536) (lf 828747003226963980) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1155211) (lf 105557411659787) (lf 1071961177267748926) (lf 1155211)) (node (lf 12550791339) (lf 8486421102795223040044) (lf 12550791339) (lf 12550791339)) (node (lf 7449731143) (lf 9150566957436944203852) (lf 7449731143) (lf 7449731143)) (node (lf 2105565) (lf 828750302298767380) (lf 2105565) (lf 2105565))) (node (node (lf 10403111059) (lf 1008911876090232843) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 1117004865827602484) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990912328639266970) (lf 118758396878886) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277079) (lf 972868789043773462) (lf 3277079) (lf 3277079))) (node (node (lf 12550627475) (lf 1117019159478976523) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405487) (lf 123151745466422) (lf 106115691405487) (lf 106115691405487)) (node (lf 15570862244) (lf 7231844327605877866504) (lf 15570862244) (lf 15570862244)) (node (lf 3162443) (lf 8191102054232423186464) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335443) (lf 9060401163) (lf 999913477626380326) (lf 1335443)) (node (lf 11208532131) (lf 9372062965723380514840) (lf 11208532131) (lf 11208532131)) (node (lf 126457193447558) (lf 8265123235300205346880) (lf 126457193447558) (lf 126457193447558)) (node (lf 111830139851395718072385586) (lf 936839991353720844) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 385041) (lf 139646432870411) (lf 122059750834270) (lf 385041)) (node (lf 103915460059301) (lf 8486511174787770613804) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912791199888) (lf 1117015860944044116) (lf 114912791199888) (lf 114912791199888)) (node (lf 140204310388927) (lf 8191102047635353419796) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47832447000599) (lf 139646433034251) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 1144034160575987764) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909938767) (lf 14497022075) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424553) (lf 8191210135125922136086) (lf 3424553) (lf 3424553))) (node (node (lf 12684894349) (lf 837753097467363352) (lf 12684894349) (lf 12684894349)) (node (lf 175926223028256) (lf 864793388674187322) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805324288199) (lf 936839991085285384) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424599) (lf 936856485370560544) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221568645) (lf 83571944112152) (lf 972888581595545642) (lf 13221568645)) (node (lf 6912598055) (lf 94563771793452) (lf 6912598055) (lf 6912598055)) (node (lf 13758980291) (lf 119852807913544) (lf 13758980291) (lf 13758980291)) (node (lf 7986798679) (lf 909828289194442764) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695879) (lf 123154362794038) (lf 999917877283504190) (lf 1695879)) (node (lf 4228243499) (lf 139646432886836) (lf 4228243499) (lf 4228243499)) (node (lf 1531287650685190164) (lf 9371954915616207143002) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3195139) (lf 936857584076898324) (lf 3195139) (lf 3195139))) (node (node (lf 1261021641035644936) (lf 136347495596043) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11585104751532957909018) (lf 1144016568389681206) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1144037465621381278) (lf 936825697433911304) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3359031) (lf 8560289131788860375062) (lf 3359031) (lf 3359031))) (node (node (lf 4228112411) (lf 83568655515672) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695665) (lf 8043699252721969889338) (lf 141300197695665) (lf 141300197695665)) (node (lf 991337) (lf 114361558433800) (lf 991337) (lf 991337)) (node (lf 3473761) (lf 8560036937906308562980) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1122313) (lf 864785690750451723) (lf 936857585955946544) (lf 1122313)) (node (lf 7046832165) (lf 864785692092792876) (lf 7046832165) (lf 7046832165)) (node (lf 114912724082829) (lf 1144037459110920264) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905775456441) (lf 8560199054298754662412) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805715081) (lf 981886979388424203) (lf 8560289158177139441734) (lf 10805715081)) (node (lf 35737416622125) (lf 1008911876090232884) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232909840411) (lf 1071933685383413772) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 8191048005539336503318) (lf 3195149) (lf 3195149))) (node (node (lf 119307817394313) (lf 1008926169741606919) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953559227) (lf 136347495497782) (lf 12953559227) (lf 12953559227)) (node (lf 123709890896033) (lf 6051207670890045292552) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473729) (lf 972886381498515482) (lf 3473729) (lf 3473729))) (node (node (lf 53330676293663) (lf 864774696171208728) (lf 53330676293663) (lf 53330676293663)) (node (lf 13356277955) (lf 9371927876426256826426) (lf 13356277955) (lf 13356277955)) (node (lf 7449927727) (lf 1044949471886901256) (lf 7449927727) (lf 7449927727)) (node (lf 3539313) (lf 999913477492162596) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 972881984257245222) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 1008889885857857560) (lf 123708011454617) (lf 123708011454617)) (node (lf 47833655337027) (lf 9371864829330008408128) (lf 47833655337027) (lf 47833655337027)) (node (lf 958563) (lf 972862191302819852) (lf 958563) (lf 958563))) (node (node (lf 1155085) (lf 9060384820) (lf 999906881764573252) (lf 1155085)) (node (lf 26941055131685) (lf 981879282807242796) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 9371954907919625748556) (lf 14966989007) (lf 14966989007)) (node (lf 2089087) (lf 8191075026037589147668) (lf 2089087) (lf 2089087))) (node (node (lf 14161240211) (lf 1144019866924613639) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 123151745450036) (lf 3691421747) (lf 3691421747)) (node (lf 15101305037) (lf 891809491497566256) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 936845489583030294) (lf 3162395) (lf 3162395))) (node (node (lf 120409073901723) (lf 1144050653854679160) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200686117023) (lf 1008926169741606966) (lf 140200686117023) (lf 140200686117023)) (node (lf 61029942616135) (lf 8191075019440519381000) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391821) (lf 7305703374689027883040) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1089541) (lf 774702701744422923) (lf 1044953871946678310) (lf 1089541)) (node (lf 12013854883) (lf 918828887084269612) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 8486511185782886891584) (lf 40136939708425) (lf 40136939708425)) (node (lf 16510501042) (lf 7010528436916257636364) (lf 16510501042) (lf 16510501042))) (node (node (lf 647215) (lf 105562176487478) (lf 127557845844072) (lf 647215)) (node (lf 103915460010125) (lf 9371981911925203976236) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 1144050653250650196) (lf 1728595) (lf 1728595)) (node (lf 1153061708850118846) (lf 936845489448812564) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 84023517546404981246148614) (lf 981896874993221643) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512784544503578646) (lf 1117019159478976564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105784551419033653416149022) (lf 114362497851462) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 8560172038198548529174) (lf 3309867) (lf 3309867))) (node (node (lf 846764701211852940) (lf 83568521281560) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 106115691421873) (lf 8486367067296275890234) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108016365787996326) (lf 936842190108573704) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3391835) (lf 8560181050895361425440) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 1008889888475185176) (lf 882806693846089776) (lf 11074183301)) (node (lf 95668720124038) (lf 1116987273641377836) (lf 95668720124038) (lf 95668720124038)) (node (lf 14698504387) (lf 139646433132616) (lf 14698504387) (lf 14698504387)) (node (lf 16712130791) (lf 7305766414088694906892) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842271574581133446) (lf 136347495350283) (lf 972888583340376132) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 102260219002932) (lf 7449600047) (lf 7449600047)) (node (lf 12618104422856248672326) (lf 9150621011627589025888) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3318163) (lf 118761215655956) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349911) (lf 119855827861590) (lf 101715631349911) (lf 101715631349911)) (node (lf 105016045559979) (lf 105558888153142) (lf 105016045559979) (lf 105016045559979)) (node (lf 193520556818464) (lf 5534689829625983565832) (lf 193520556818464) (lf 193520556818464)) (node (lf 3359035) (lf 7453232287984164061210) (lf 3359035) (lf 3359035))) (node (node (lf 6375858207) (lf 1116976278525100056) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595545776) (lf 9371864826031473524794) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16644907238) (lf 1071957875511640072) (lf 16644907238) (lf 16644907238)) (node (lf 3195235) (lf 936845490522554404) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4899151881) (lf 94563771711499) (lf 118761215885360) (lf 4899151881)) (node (lf 1333122666856742920) (lf 8486367059599694495788) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 114912724033677) (lf 112155958083660) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303956054201) (lf 1044949472155336716) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14027071633) (lf 1116994970222805003) (lf 122060287901790) (lf 14027071633)) (node (lf 401453) (lf 5637734452) (lf 401453) (lf 401453)) (node (lf 12765696388194831515674) (lf 909809595953266710) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326221) (lf 7010483406417541988374) (lf 3326221) (lf 3326221))) (node (node (lf 7969714099905612644488) (lf 1117012562409111563) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581245) (lf 981896874993221686) (lf 1581245) (lf 1581245)) (node (lf 141302345375905) (lf 7305586267904576503816) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178821) (lf 1044949473094860826) (lf 3178821) (lf 3178821))) (node (node (lf 10625612834976808763408) (lf 9150449835259330035736) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14161600707) (lf 9150620990736868098106) (lf 14161600707) (lf 14161600707)) (node (lf 17114718439) (lf 1071975467697684488) (lf 17114718439) (lf 17114718439)) (node (lf 3252619) (lf 828755801064947750) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 936856485773213734) (lf 1335429)) (node (lf 2617548835) (lf 8486484142194890063896) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 1035933474257272896) (lf 56630687883331) (lf 56630687883331)) (node (lf 974931) (lf 7305631306099873546252) (lf 974931) (lf 974931))) (node (node (lf 11611021453) (lf 119855827861556) (lf 118760544862278) (lf 11611021453)) (node (lf 59926672416805) (lf 1144008871808499756) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714443) (lf 119852807929940) (lf 16040714443) (lf 16040714443)) (node (lf 14093884496544902398014) (lf 972867689397911572) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 46732801155093) (lf 9060401224) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824099) (lf 119852807929908) (lf 12550824099) (lf 12550824099)) (node (lf 53332690034775) (lf 1044931878425788464) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 882806692101259286) (lf 3293467) (lf 3293467))) (node (node (lf 10403094669) (lf 7084324427007554584600) (lf 10403094669) (lf 10403094669)) (node (lf 1144019871287689390) (lf 1035951066443415606) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 56631493189671) (lf 828752500516749320) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375445) (lf 882806692772347936) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 837753102634795032) (lf 8781695105466144456742) (lf 1409392645)) (node (lf 3557138469) (lf 1035922479140732972) (lf 3557138469) (lf 3557138469)) (node (lf 1477237857281687560) (lf 9371981922920320254016) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 2023543) (lf 8781415867995595816972) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 112155286749195) (lf 972885284402790462) (lf 1302673)) (node (lf 846771849111306380) (lf 4832280628) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107619411) (lf 1144034160575987798) (lf 6107619411) (lf 6107619411)) (node (lf 17249067257) (lf 891813891221798932) (lf 17249067257) (lf 17249067257))) (node (node (lf 83573018345606) (lf 1117004865827602443) (lf 83573018345606) (lf 83573018345606)) (node (lf 16644571321) (lf 102259413696566) (lf 16644571321) (lf 16644571321)) (node (lf 123710025195679) (lf 127557308473448) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506477) (lf 8560181045397803286550) (lf 3506477) (lf 3506477))) (node (node (lf 990895282450497676) (lf 1035911484024455192) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 141300197744825) (lf 102260219117626) (lf 141300197744825) (lf 141300197744825)) (node (lf 1108016365720617126) (lf 7305703361494888349704) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539291) (lf 999917875270238240) (lf 3539291) (lf 3539291)))) (node (node (node (lf 73735) (lf 1116976279532273688) (lf 999900284157935664) (lf 73735)) (node (lf 1035923583015338118) (lf 7527109346167288709164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 136347495612488) (lf 42336231399437) (lf 42336231399437)) (node (lf 1693419988264583272) (lf 936856484028383244) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288473613) (lf 102263641669690) (lf 999917877686157380) (lf 3288473613)) (node (lf 16040468655) (lf 1035930175722176564) (lf 16040468655) (lf 16040468655)) (node (lf 16644833497) (lf 675614719150833672) (lf 16644833497) (lf 16644833497)) (node (lf 3514795) (lf 999917874464931860) (lf 3514795) (lf 3514795))) (node (node (lf 119309428007063) (lf 126450683002887) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015911276699) (lf 1116998268757737526) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025212113) (lf 7231790284410349322248) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506491) (lf 936842191316533274) (lf 3506491) (lf 3506491))) (node (node (lf 14966595743) (lf 7527109335172172431384) (lf 14966595743) (lf 14966595743)) (node (lf 9445602263833815416992) (lf 1116994970223018042) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15973564586) (lf 936856483759947784) (lf 15973564586) (lf 15973564586)) (node (lf 3457383) (lf 891813892295540772) (lf 3457383) (lf 3457383)))) (node (node (node (lf 79174032212100) (lf 1116987274648551468) (lf 1044953872617766960) (lf 79174032212100)) (node (lf 25841543503907) (lf 94563771940908) (lf 25841543503907) (lf 25841543503907)) (node (lf 990906280989769868) (lf 1117004865827668044) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1153058410315055288) (lf 6124994653782087483412) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1543675923) (lf 105557948629003) (lf 1071984268622545000) (lf 1543675923)) (node (lf 532529) (lf 126450682888244) (lf 532529) (lf 532529)) (node (lf 121510733373595) (lf 909811794976522266) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260687) (lf 8191075027137100775446) (lf 3260687) (lf 3260687))) (node (node (lf 7969822190145161560200) (lf 1035951068658057312) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738356244527) (lf 1144026463994478646) (lf 35738356244527) (lf 35738356244527)) (node (lf 9445746397716005126304) (lf 8559964864919107715080) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211591) (lf 7305649331493499338784) (lf 3211591) (lf 3211591))) (node (node (lf 10805829785) (lf 1035911484024619032) (lf 10805829785) (lf 10805829785)) (node (lf 42336097181763) (lf 105558754000960) (lf 42336097181763) (lf 42336097181763)) (node (lf 17114718383) (lf 6493929530858903093260) (lf 17114718383) (lf 17114718383)) (node (lf 3449251) (lf 972874287675736102) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 83571943604235) (lf 972886382303821862) (lf 1335431)) (node (lf 2886000675) (lf 9150593950447406153752) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 1008911876090413120) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007667) (lf 936838891842076684) (lf 1007667) (lf 1007667))) (node (node (lf 13758472325) (lf 126450682724363) (lf 114362766786634) (lf 13758472325)) (node (lf 11068532857727317475340) (lf 8265123224305089069100) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085573325) (lf 1035947767908483156) (lf 123709085573325) (lf 123709085573325)) (node (lf 141304358887647) (lf 7231871355800711905300) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10268876947) (lf 126452897726536) (lf 10268876947) (lf 10268876947)) (node (lf 1387172460461703188) (lf 139646433148980) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 69825498701911) (lf 108864000139334) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244321) (lf 999900282413105174) (lf 3244321) (lf 3244321))) (node (node (lf 14832328845) (lf 8043555118842196099096) (lf 14832328845) (lf 14832328845)) (node (lf 1144019321196232862) (lf 1144040757645852726) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108203214782563847118569510) (lf 6494001586253917896712) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3490133) (lf 999900283084193824) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 83571943997464) (lf 118759605223466) (lf 4630683653)) (node (lf 3154436131) (lf 864785690750533676) (lf 3154436131) (lf 3154436131)) (node (lf 12175202411205714526218) (lf 1008918473160097864) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8121147447) (lf 936845488911941644) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433739) (lf 9060401206) (lf 8560181067388035842110) (lf 1433739)) (node (lf 3288719399) (lf 119852807667764) (lf 3288719399) (lf 3288719399)) (node (lf 119860928987282) (lf 1144040757645852758) (lf 119860928987282) (lf 119860928987282)) (node (lf 17249018049) (lf 972881983049285652) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143619768341) (lf 119852807913483) (lf 18143619768341) (lf 18143619768341)) (node (lf 136352328261784) (lf 981886979388424246) (lf 136352328261784) (lf 136352328261784)) (node (lf 1144037465621479630) (lf 6124949611188743929864) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3424565) (lf 1044949472826425366) (lf 3424565) (lf 3424565))) (node (node (lf 2214846487) (lf 864774695634255896) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171377) (lf 1035930175722291258) (lf 106115557171377) (lf 106115557171377)) (node (lf 860263) (lf 855785093397463048) (lf 860263) (lf 860263)) (node (lf 3342687) (lf 828753601907441700) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122439) (lf 94561490010123) (lf 8560145030894435418160) (lf 1122439)) (node (lf 3288653833) (lf 9150422824656682041388) (lf 3288653833) (lf 3288653833)) (node (lf 1495254455082893324) (lf 1117012562409111624) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 141303956300009) (lf 8191246158425383026700) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 9731940489) (lf 102260219002891) (lf 1071971073811923014) (lf 9731940489)) (node (lf 12819226791) (lf 918839882200645684) (lf 12819226791) (lf 12819226791)) (node (lf 136354476007576) (lf 118756383612936) (lf 136354476007576) (lf 136354476007576)) (node (lf 3211529) (lf 828747003898052630) (lf 3211529) (lf 3211529))) (node (node (lf 101715094446217) (lf 136348502523990) (lf 101715094446217) (lf 101715094446217)) (node (lf 855787295844221082) (lf 5771952182) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345490641) (lf 972858892499451912) (lf 141302345490641) (lf 141302345490641)) (node (lf 3350935) (lf 882806692369694746) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 8264979098121896673304) (lf 12819095703) (lf 12819095703)) (node (lf 6644342851) (lf 1116994970223034426) (lf 6644342851) (lf 6644342851)) (node (lf 892973) (lf 8560181037701221892104) (lf 892973) (lf 892973)) (node (lf 3441009) (lf 1044936279626416164) (lf 3441009) (lf 3441009)))) (node (node (node (lf 106507) (lf 3624304651) (lf 114361961480254) (lf 106507)) (node (lf 11745468587) (lf 1116987273641525292) (lf 11745468587) (lf 11745468587)) (node (lf 5302214727) (lf 1117004865827684428) (lf 5302214727) (lf 5302214727)) (node (lf 1007707) (lf 7305586274501646270484) (lf 1007707) (lf 1007707))) (node (node (lf 10134659219) (lf 105558888153095) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 112155958018100) (lf 106114751766673) (lf 106114751766673)) (node (lf 120410684874907) (lf 792724802137096230) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227925) (lf 828753600967917590) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897410068490) (lf 1144037459715145824) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956063) (lf 126450682986550) (lf 69823350956063) (lf 69823350956063)) (node (lf 1594330349826490402) (lf 936833394015420424) (lf 1594330349826490402) (lf 1594330349826490402)) (node (lf 3408201) (lf 7231871362397781671968) (lf 3408201) (lf 3408201))) (node (node (lf 123708011454623) (lf 8486421091800106762264) (lf 123708011454623) (lf 123708011454623)) (node (lf 46734412128261) (lf 1035933474257174592) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449976937) (lf 936831195260567564) (lf 7449976937) (lf 7449976937)) (node (lf 3187075) (lf 891813892429758502) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 1044936279760633894) (lf 548869)) (node (lf 15100813457) (lf 1035911484024717336) (lf 15100813457) (lf 15100813457)) (node (lf 112163408068740) (lf 8043699256020504772672) (lf 112163408068740) (lf 112163408068740)) (node (lf 202317522370608) (lf 7010456379322219577356) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1269899) (lf 9060286516) (lf 891820490707484740) (lf 1269899)) (node (lf 12550758563) (lf 9150503889449974857772) (lf 12550758563) (lf 12550758563)) (node (lf 7449862223) (lf 9371927886321861476428) (lf 7449862223) (lf 7449862223)) (node (lf 2105533) (lf 7305631310497920057364) (lf 2105533) (lf 2105533))) (node (node (lf 12013723795) (lf 1035933476472012864) (lf 12013723795) (lf 12013723795)) (node (lf 105564995960976) (lf 1144026463994478644) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101305051) (lf 1044926381270302758) (lf 15101305051) (lf 15101305051)) (node (lf 3326231) (lf 8191102048734865047574) (lf 3326231) (lf 3326231))) (node (node (lf 14698111123) (lf 1117019160754192486) (lf 14698111123) (lf 14698111123)) (node (lf 106115691405471) (lf 126450683002934) (lf 106115691405471) (lf 106115691405471)) (node (lf 1605796) (lf 7305631303900850290696) (lf 1605796) (lf 1605796)) (node (lf 3195211) (lf 8560036935707285307424) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 126452897726475) (lf 1044949473900167206) (lf 1597587)) (node (lf 11476967587) (lf 94561624293420) (lf 11476967587) (lf 11476967587)) (node (lf 126457663250566) (lf 8486484164185122619456) (lf 126457663250566) (lf 126457663250566)) (node (lf 2023635) (lf 8191102043237306908684) (lf 2023635) (lf 2023635))) (node (node (lf 90119) (lf 139647305891892) (lf 127557308973160) (lf 90119)) (node (lf 95119232770189) (lf 9150593961442522431532) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 1144037459110920276) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140204310257855) (lf 8560036929110215540756) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 47832447049751) (lf 112155823800331) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 1035951066443415604) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 122058139721822) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457321) (lf 7453367393773962166294) (lf 3457321) (lf 3457321))) (node (node (lf 14832377997) (lf 864774695634239512) (lf 14832377997) (lf 14832377997)) (node (lf 1441187619047604256) (lf 864793388808405050) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108608413863) (lf 972868788104249352) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473751) (lf 936857584882204704) (lf 3473751) (lf 3473751)))) (node (node (node (lf 10000375941) (lf 981868287690473479) (lf 118761215836202) (lf 10000375941)) (node (lf 6912663591) (lf 981879282806997036) (lf 6912663591) (lf 6912663591)) (node (lf 14698520779) (lf 123151745450056) (lf 14698520779) (lf 14698520779)) (node (lf 7986798647) (lf 114361558466572) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 123151745204235) (lf 8781695118660283990078) (lf 1433759)) (node (lf 7449468971) (lf 864793387331960884) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470535) (lf 9150621008329054142554) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227907) (lf 972886381095862292) (lf 3227907) (lf 3227907))) (node (node (lf 84122774184073) (lf 136348770959444) (lf 84122774184073) (lf 84122774184073)) (node (lf 11585104751532957843482) (lf 105557948629046) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1144036915530023070) (lf 972854494452875272) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3408183) (lf 6272613645666841002010) (lf 3408183) (lf 3408183))) (node (node (lf 6375596059) (lf 981868287690719256) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695649) (lf 8265060181606887161914) (lf 141300197695649) (lf 141300197695649)) (node (lf 860233) (lf 118759604944904) (lf 860233) (lf 860233)) (node (lf 3490145) (lf 828755800930730020) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1677795333) (lf 918828887084204043) (lf 972886382974910512) (lf 1677795333)) (node (lf 7046733833) (lf 864785692227010604) (lf 7046733833) (lf 7046733833)) (node (lf 121509793849541) (lf 1117019159478976584) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905775325369) (lf 8781559983183671934988) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879456905) (lf 1008908580172857402) (lf 8781650087062056714310) (lf 11879456905)) (node (lf 4362477615) (lf 1035933474257109044) (lf 4362477615) (lf 4362477615)) (node (lf 12765696389844703002698) (lf 675621316220600340) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244301) (lf 6125039690877872898070) (lf 3244301) (lf 3244301))) (node (node (lf 119309428072601) (lf 1008926169741606923) (lf 119309428072601) (lf 119309428072601)) (node (lf 12685107373) (lf 139646433034294) (lf 12685107373) (lf 12685107373)) (node (lf 141302345441489) (lf 6124994647185017716744) (lf 141302345441489) (lf 141302345441489)) (node (lf 3506497) (lf 936859783502839834) (lf 3506497) (lf 3506497))) (node (node (lf 35736342700049) (lf 7527136356769936703512) (lf 35736342700049) (lf 35736342700049)) (node (lf 13624713411) (lf 8486511182484352008250) (lf 13624713411) (lf 13624713411)) (node (lf 8523735119) (lf 1071971069651173384) (lf 8523735119) (lf 8523735119)) (node (lf 3359091) (lf 1044949473765949476) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 8191210143922015158310) (lf 1106053)) (node (lf 123708011454609) (lf 1035911484024733720) (lf 123708011454609) (lf 123708011454609)) (node (lf 47834058006599) (lf 105558888316992) (lf 47834058006599) (lf 47834058006599)) (node (lf 958547) (lf 8191048000041778364428) (lf 958547) (lf 958547))) (node (node (lf 9887652990688889487364) (lf 5637570571) (lf 1071964475802632260) (lf 9887652990688889487364)) (node (lf 26941055131661) (lf 1008900880974118956) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 9150621000632472748108) (lf 16040730831) (lf 16040730831)) (node (lf 69826438225983) (lf 6125057704176870785044) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7748434236364146507923) (lf 1144019867529101376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 126450682986548) (lf 3959857203) (lf 3959857203)) (node (lf 1843421) (lf 114361021456432) (lf 1843421) (lf 1843421)) (node (lf 3195163) (lf 972874286601994262) (lf 3195163) (lf 3195163))) (node (node (lf 120409073868947) (lf 774702702281457688) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866543) (lf 1035947767908483126) (lf 140200551866543) (lf 140200551866543)) (node (lf 61029942616103) (lf 8560009900915381501960) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440973) (lf 936845490254118944) (lf 3440973) (lf 3440973)))) (node (node (node (lf 872488965) (lf 83571943833624) (lf 1071975469710950438) (lf 872488965)) (node (lf 12013887651) (lf 94563637559340) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 9150593972437638709312) (lf 57729259986953) (lf 57729259986953)) (node (lf 991349) (lf 7305676342096147333132) (lf 991349) (lf 991349))) (node (node (lf 81605370723245044590002182) (lf 105557411676171) (lf 130856380727406) (lf 81605370723245044590002182)) (node (lf 846773498580123812) (lf 9372062976718496792620) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5839167571) (lf 1008926169741606998) (lf 5839167571) (lf 5839167571)) (node (lf 1153061708849987774) (lf 972874286467776532) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 84023517546408279781031942) (lf 981896878281670732) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512780695877238806) (lf 1144040757645852724) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 105785658228184424395685918) (lf 118760544362566) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391789) (lf 936857584211116054) (lf 3391789) (lf 3391789))) (node (node (lf 990879889287708812) (lf 83568655499288) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 106115691421857) (lf 9150449853951027707962) (lf 106115691421857) (lf 106115691421857)) (node (lf 1071984270166769830) (lf 972870987127537672) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3440987) (lf 118761215754272) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221666949) (lf 1008889885857349643) (lf 891813893100847152) (lf 13221666949)) (node (lf 1035923583015338118) (lf 1144008871808253996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 119852807929928) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114783975) (lf 7453340366678639755276) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187857) (lf 139647037456438) (lf 118761216049220) (lf 1187857)) (node (lf 11879702699) (lf 102260353220660) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672278) (lf 9371981940512506298464) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3350935) (lf 999913476418420756) (lf 3350935) (lf 3350935))) (node (node (lf 119307817394327) (lf 119852807929867) (lf 119307817394327) (lf 119307817394327)) (node (lf 105016045559963) (lf 981890277923356726) (lf 105016045559963) (lf 105016045559963)) (node (lf 193520556818464) (lf 5903624711100845686792) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391803) (lf 6494019610548032061466) (lf 3391803) (lf 3391803))) (node (node (lf 10805829787) (lf 1143997876691976216) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545760) (lf 102260353433658) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040681643) (lf 7305766411889671651336) (lf 16040681643) (lf 16040681643)) (node (lf 3309923) (lf 972874287541518372) (lf 3309923) (lf 3309923)))) (node (node (node (lf 79791760533807327459983364) (lf 981879282806915083) (lf 999913478297468976) (lf 79791760533807327459983364)) (node (lf 1333122667527847944) (lf 9150449846254446313516) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 121510062301325) (lf 981896874993287244) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835801273) (lf 999917873928060940) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14027202705) (lf 1144016568994218042) (lf 127557846040680) (lf 14027202705)) (node (lf 35737416605713) (lf 5771952180) (lf 35737416605713) (lf 35737416605713)) (node (lf 104576584825607806998102042) (lf 114359276576790) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162383) (lf 7305631311597431685142) (lf 3162383) (lf 3162383))) (node (node (lf 7969822190145161576596) (lf 1117012563684425818) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548461) (lf 1008918473160097846) (lf 1548461) (lf 1548461)) (node (lf 9445746397716005191888) (lf 936831194992132104) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195205) (lf 1071971070859132954) (lf 3195205) (lf 3195205))) (node (node (lf 10625756950164884619280) (lf 9371810764144247308312) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161633475) (lf 9371981919621785370682) (lf 14161633475) (lf 14161633475)) (node (lf 16040911055) (lf 7305577262904345001996) (lf 16040911055) (lf 16040911055)) (node (lf 3375481) (lf 828759099599880230) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 972885282792177702) (lf 1597573)) (node (lf 2885984291) (lf 9150566928849641881624) (lf 2885984291) (lf 2885984291)) (node (lf 56630687948871) (lf 1116998268757901376) (lf 56630687948871) (lf 56630687948871)) (node (lf 974899) (lf 6125057699778824273932) (lf 974899) (lf 974899))) (node (node (lf 13758505101) (lf 119852807651339) (lf 999907981276201030) (lf 13758505101)) (node (lf 11068262641749675245580) (lf 981879282807259180) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972615) (lf 126450683002964) (lf 14966972615) (lf 14966972615)) (node (lf 14093884496544365527102) (lf 8191093040436098662420) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 46732801122309) (lf 119852807815179) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824083) (lf 123151745466420) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034767) (lf 1044931878828441648) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326235) (lf 891813891356016662) (lf 3326235) (lf 3326235))) (node (node (lf 12684845205) (lf 774702703623634968) (lf 12684845205) (lf 12684845205)) (node (lf 1144019871287689374) (lf 1117015860944044086) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 61029808136231) (lf 7305649318299359805448) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 891813892027105312) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 837753097467133963) (lf 828759099868315690) (lf 2483134469)) (node (lf 11611185315) (lf 1116987273641361452) (lf 11611185315) (lf 11611185315)) (node (lf 1477237857281671176) (lf 9372062987713613070400) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 8523817079) (lf 828759097855049740) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433745) (lf 9060384822) (lf 8191237178713918963774) (lf 1433745)) (node (lf 846773498580074636) (lf 112155286749236) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5839151123) (lf 1035951066443415638) (lf 5839151123) (lf 5839151123)) (node (lf 17249067233) (lf 114361558532116) (lf 17249067233) (lf 17249067233))) (node (node (lf 86871620378758) (lf 1144026463994478603) (lf 86871620378758) (lf 86871620378758)) (node (lf 136352328261784) (lf 918836583665713206) (lf 136352328261784) (lf 136352328261784)) (node (lf 140202833862863) (lf 122060287156318) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522861) (lf 936859783234404374) (lf 3522861) (lf 3522861))) (node (node (lf 990895282853150860) (lf 1116976278525083672) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 106115691323553) (lf 102260353335354) (lf 106115691323553) (lf 106115691323553)) (node (lf 1908841) (lf 936845488643506184) (lf 1908841) (lf 1908841)) (node (lf 3211615) (lf 1044953871544025120) (lf 3211615) (lf 3211615)))) (node (node (node (lf 188423) (lf 1116976278524854283) (lf 1044936280431722544) (lf 188423)) (node (lf 3288653861) (lf 837764094328520748) (lf 3288653861) (lf 3288653861)) (node (lf 59928551710733) (lf 139646433149000) (lf 59928551710733) (lf 59928551710733)) (node (lf 1693419988264583272) (lf 972885281047347212) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214731785) (lf 102259413696523) (lf 1044953873959944260) (lf 2214731785)) (node (lf 11745452199) (lf 1116994970222805044) (lf 11745452199) (lf 11745452199)) (node (lf 15034163352) (lf 792708309462679560) (lf 15034163352) (lf 15034163352)) (node (lf 3547567) (lf 1044953870738718740) (lf 3547567) (lf 3547567))) (node (node (lf 88520954912905) (lf 126452897726550) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911211163) (lf 1144019866924613686) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025212065) (lf 7305577260705321746440) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522875) (lf 828759098794573850) (lf 3522875) (lf 3522875))) (node (node (lf 10671579287) (lf 837753099212242968) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 1144016568389894202) (lf 1597507) (lf 1597507)) (node (lf 1654954) (lf 972885280778911752) (lf 1654954) (lf 1654954)) (node (lf 3285391) (lf 114361558663204) (lf 3285391) (lf 3285391)))) (node (node (node (lf 83572078723204) (lf 1116987273641295883) (lf 1071975470382039088) (lf 83572078723204)) (node (lf 90067113590792198824411146) (lf 981879282807144492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990904631520952460) (lf 1144026463994544204) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1121531562716496056) (lf 6493929535256949604372) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1812111379) (lf 918839882200645643) (lf 1044957173837004894) (lf 1812111379)) (node (lf 401425) (lf 136347495497780) (lf 401425) (lf 401425)) (node (lf 122610245066955) (lf 114359545012250) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 8560009908611962896406) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 1035951066443415563) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 5772050486) (lf 69823350956091) (lf 69823350956091)) (node (lf 9445746397715736690848) (lf 6493947543058389352456) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3227975) (lf 936838893184253984) (lf 3227975) (lf 3227975))) (node (node (lf 12953329823) (lf 1116976278525247512) (lf 12953329823) (lf 12953329823)) (node (lf 46734143692867) (lf 105558888218688) (lf 46734143692867) (lf 46734143692867)) (node (lf 140203773452495) (lf 7010438364923710062604) (lf 140203773452495) (lf 140203773452495)) (node (lf 3473785) (lf 8560081975002093977638) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597575) (lf 9060122635) (lf 8191246172719034187814) (lf 1597575)) (node (lf 3422871587) (lf 9371954879332323426328) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768159698950) (lf 1035933474257289280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811091) (lf 828753600296828940) (lf 811091) (lf 811091))) (node (node (lf 13758734477) (lf 136348502523956) (lf 999910180299456586) (lf 13758734477)) (node (lf 11068532859376786243596) (lf 8486484153190006341676) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085556881) (lf 1117012562409111636) (lf 123709085556881) (lf 123709085556881)) (node (lf 141304358887615) (lf 7305658332095684329492) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10268876933) (lf 126450682888203) (lf 10268876933) (lf 10268876933)) (node (lf 11363716796102272647188) (lf 1008926169741606964) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690001951) (lf 108864000188486) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277089) (lf 1044936278686892054) (lf 3277089) (lf 3277089))) (node (node (lf 10805747853) (lf 9150359763266782461976) (lf 10805747853) (lf 10805747853)) (node (lf 1581121) (lf 1144050653250650166) (lf 1581121) (lf 1581121)) (node (lf 135805726957799) (lf 828753600028393480) (lf 135805726957799) (lf 135805726957799)) (node (lf 3539285) (lf 1044936279357980704) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9463472261) (lf 918817891967762443) (lf 1044936280029069354) (lf 9463472261)) (node (lf 3691307043) (lf 94562832269356) (lf 3691307043) (lf 3691307043)) (node (lf 12175256455500754599946) (lf 1035940071326974024) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523800679) (lf 8191147079233580695564) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695883) (lf 5771804683) (lf 8781541996272953114686) (lf 1695883)) (node (lf 4228259887) (lf 123151745204276) (lf 4228259887) (lf 4228259887)) (node (lf 1531287650685304900) (lf 1144050653250650198) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17248821441) (lf 936856484565254164) (lf 17248821441) (lf 17248821441))) (node (node (lf 13745439023113) (lf 126452897726548) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 1008908577555300406) (lf 1531963) (lf 1531963)) (node (lf 1008928926708908190) (lf 6493884492663606050824) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473717) (lf 999917874599149590) (lf 3473717) (lf 3473717))) (node (node (lf 4228128799) (lf 83567715991576) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171361) (lf 1116994970222919738) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121032807) (lf 882806691161735176) (lf 8121032807) (lf 8121032807)) (node (lf 3375457) (lf 7305658340891777351716) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1237127) (lf 94561624227851) (lf 936856486444302384) (lf 1237127)) (node (lf 7046832167) (lf 9371783753541599313964) (lf 7046832167) (lf 7046832167)) (node (lf 12249124496039062568972) (lf 1144034160575987784) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303956299993) (lf 8781541968785162420236) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10805715085) (lf 102263641784378) (lf 999917877820375110) (lf 10805715085)) (node (lf 16040452263) (lf 105558753935412) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007576) (lf 747674511809495052) (lf 136354476007576) (lf 136354476007576)) (node (lf 3227913) (lf 7231817313704694988822) (lf 3227913) (lf 3227913))) (node (node (lf 119307280490633) (lf 136347495612427) (lf 119307280490633) (lf 119307280490633)) (node (lf 855787295844155546) (lf 119852807815222) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025113761) (lf 8191020976244990836744) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375425) (lf 891813891624452122) (lf 3375425) (lf 3375425))) (node (node (lf 14966579351) (lf 8486340027006813945880) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 1144016568389910586) (lf 5033746499) (lf 5033746499)) (node (lf 7315497005) (lf 936859782294880264) (lf 7315497005) (lf 7315497005)) (node (lf 3457393) (lf 936856485638996004) (lf 3457393) (lf 3457393)))) (node (node (node (lf 221195) (lf 102263641554996) (lf 118760007991358) (lf 221195)) (node (lf 11611234467) (lf 1144008871808401452) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 1144026463994560588) (lf 6375989323) (lf 6375989323)) (node (lf 1007675) (lf 936831195797438484) (lf 1007675) (lf 1007675))) (node (node (lf 10403094675) (lf 105562176667712) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 981896874993221684) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253867210) (lf 101166210785318) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162391) (lf 7231871356900223533078) (lf 3162391) (lf 3162391))) (node (node (lf 10671579283) (lf 1144037459110920203) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 136347495596086) (lf 69823216705591) (lf 69823216705591)) (node (lf 15637979301) (lf 6125039683181291503624) (lf 15637979301) (lf 15637979301)) (node (lf 3424585) (lf 7305658338692754096160) (lf 3424585) (lf 3424585))) (node (node (lf 10805780625) (lf 9150503878454858579992) (lf 10805780625) (lf 10805780625)) (node (lf 97926090784102505085681668) (lf 1116998268757803072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449976881) (lf 8781325796003048243212) (lf 7449976881) (lf 7449976881)) (node (lf 3219847) (lf 909828290939273254) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548875) (lf 3473789) (lf 1071957877524906022) (lf 548875)) (node (lf 15101075617) (lf 1116976278525345816) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 8486421113790339317824) (lf 1630279) (lf 1630279)) (node (lf 202317522337840) (lf 7453178237092054122508) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 1400971) (lf 4832264203) (lf 114362364133444) (lf 1400971)) (node (lf 6862972516324592599178) (lf 9371864818334892130348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 8486511192379956658252) (lf 14027448523) (lf 14027448523)) (node (lf 1810621) (lf 936836693355659284) (lf 1810621) (lf 1810621))) (node (node (lf 14161207443) (lf 1035933474257109003) (lf 14161207443) (lf 14161207443)) (node (lf 105564995944592) (lf 5772050484) (lf 105564995944592) (lf 105564995944592)) (node (lf 14832853197) (lf 101166881873968) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 8560036930209727168534) (lf 3408153) (lf 3408153))) (node (node (lf 14698373275) (lf 1144040758250029158) (lf 14698373275) (lf 14698373275)) (node (lf 140200686117051) (lf 136347495612470) (lf 140200686117051) (lf 140200686117051)) (node (lf 15570862244) (lf 936836692550352904) (lf 15570862244) (lf 15570862244)) (node (lf 3342667) (lf 828759099197227040) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597603) (lf 136348502523915) (lf 1071971071664439334) (lf 1597603)) (node (lf 12013838499) (lf 864785690750517292) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 9150566950839874437184) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023603) (lf 8560036924712169029644) (lf 2023603) (lf 2023603))) (node (node (lf 253963) (lf 102263641554998) (lf 130855843856494) (lf 253963)) (node (lf 103915728511141) (lf 9371954890327439704108) (lf 103915728511141) (lf 103915728511141)) (node (lf 123159329751184) (lf 1117019159478976596) (lf 123159329751184) (lf 123159329751184)) (node (lf 140203773386943) (lf 7231916391796985692180) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84022336846697872777953286) (lf 112159246434380) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633159703) (lf 1117015860944044084) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825364451407) (lf 118760007491646) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162411) (lf 936856484699471894) (lf 3162411) (lf 3162411))) (node (node (lf 12684796045) (lf 83567715975192) (lf 12684796045) (lf 12684796045)) (node (lf 175926222913568) (lf 8043645209526441345082) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941351) (lf 8191102041038283653128) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490135) (lf 972886381901168672) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074117765) (lf 981868290710913048) (lf 999913477894815786) (lf 11074117765)) (node (lf 30239724199971) (lf 1008900880973873196) (lf 30239724199971) (lf 30239724199971)) (node (lf 13893198019) (lf 126450682986568) (lf 13893198019) (lf 13893198019)) (node (lf 7986667575) (lf 999900281742016524) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695903) (lf 126452897726518) (lf 936857587298123844) (lf 1695903)) (node (lf 4228243495) (lf 102259413696564) (lf 4228243495) (lf 4228243495)) (node (lf 47834326425623) (lf 9371981937213971415130) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 8191246162823429537812) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462613) (lf 139647037456468) (lf 101715094462613) (lf 101715094462613)) (node (lf 11585104749883086422042) (lf 918839882200645686) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 8190984947447971807240) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 7453223280784909303834) (lf 3424567) (lf 3424567))) (node (node (lf 4228112407) (lf 1008889885857595416) (lf 4228112407) (lf 4228112407)) (node (lf 141300197630113) (lf 8486421110491804434490) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121032777) (lf 999900281473581064) (lf 8121032777) (lf 8121032777)) (node (lf 3514795) (lf 828759099465662500) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4899020805) (lf 94563637493771) (lf 8560181059691454447664) (lf 4899020805)) (node (lf 7046832137) (lf 8043645201829859950636) (lf 7046832137) (lf 7046832137)) (node (lf 112713566560397) (lf 1144040757645852744) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303956185305) (lf 118761215590412) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14026940553) (lf 1035930177937129530) (lf 118761216098378) (lf 14026940553)) (node (lf 401455) (lf 1116998268757737524) (lf 401455) (lf 401455)) (node (lf 12765696389844703002650) (lf 909808496441638932) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260685) (lf 6493974572352735019030) (lf 3260685) (lf 3260685))) (node (node (lf 119309428007049) (lf 1035947770123173978) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548475) (lf 112155823800374) (lf 1548475) (lf 1548475)) (node (lf 123709622460577) (lf 6493929528659879837704) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522881) (lf 118761215705114) (lf 3522881) (lf 3522881))) (node (node (lf 53330676293657) (lf 864774697110732824) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161584323) (lf 9150593969139103825978) (lf 14161584323) (lf 14161584323)) (node (lf 8523735087) (lf 999917873659625480) (lf 8523735087) (lf 8523735087)) (node (lf 3391859) (lf 999917875538673700) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 8560145025396877279270) (lf 1138821)) (node (lf 8265006124671624741008) (lf 1143997876692238360) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 56630151028807) (lf 981890277923520576) (lf 56630151028807) (lf 56630151028807)) (node (lf 1007735) (lf 8559982881516640485388) (lf 1007735) (lf 1007735))) (node (node (lf 9887797105876965343236) (lf 9060401204) (lf 909835988728627270) (lf 9887797105876965343236)) (node (lf 24741897609229) (lf 1035922479140995116) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 9371981929517390020684) (lf 13893198023) (lf 13893198023)) (node (lf 14093884496544902529118) (lf 6493992585651732906004) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1220629) (lf 1144019866924613643) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 136347495596084) (lf 3557187619) (lf 3557187619)) (node (lf 1810637) (lf 118759067918384) (lf 1810637) (lf 1810637)) (node (lf 3244315) (lf 8560081966206000955414) (lf 3244315) (lf 3244315))) (node (node (lf 8043618172539877081226) (lf 774702702415675416) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551866527) (lf 1117012562409111606) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273252903) (lf 6125057697579801018376) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457357) (lf 8560081971703559094304) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409359877) (lf 83571943850008) (lf 8560289140584953397286) (lf 1409359877)) (node (lf 1351717) (lf 981879282806980652) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 9371954901322555981888) (lf 57729259970569) (lf 57729259970569)) (node (lf 958549) (lf 7453250294686092181516) (lf 958549) (lf 958549))) (node (node (lf 1187979) (lf 9060286518) (lf 1044957171689521246) (lf 1187979)) (node (lf 792728653582860428) (lf 102258474139700) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 1035947767908483158) (lf 6107603027) (lf 6107603027)) (node (lf 1153061708313116862) (lf 8560081965106489327636) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 711652314142883974) (lf 1008918473160097803) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 136902151184537) (lf 1144050653250650164) (lf 136902151184537) (lf 136902151184537)) (node (lf 123710025195727) (lf 14497218683) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440941) (lf 972886381230080022) (lf 3440941) (lf 3440941))) (node (node (lf 990895282853200020) (lf 981868287690702872) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 106115691389105) (lf 9371810782835944980538) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108013067185733798) (lf 8560054936911655288840) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3473755) (lf 999913477223727136) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221798021) (lf 1035911486239457304) (lf 114361558761520) (lf 13221798021)) (node (lf 126455045701766) (lf 7084387488397454164012) (lf 126455045701766) (lf 126455045701766)) (node (lf 1679437) (lf 123151745466440) (lf 1679437) (lf 1679437)) (node (lf 139654621749478) (lf 936853185493450764) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1140957193) (lf 139646432886795) (lf 999913479639646276) (lf 1140957193)) (node (lf 11879702695) (lf 981886979388424244) (lf 11879702695) (lf 11879702695)) (node (lf 12618104419007622332438) (lf 9372063005305799114848) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3449251) (lf 1044949472692207636) (lf 3449251) (lf 3449251))) (node (node (lf 101715094462601) (lf 123154362794070) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916399583387) (lf 1008911876090232886) (lf 103916399583387) (lf 103916399583387)) (node (lf 193520556818464) (lf 6124985639985762959368) (lf 193520556818464) (lf 193520556818464)) (node (lf 3440955) (lf 7010528444612839030810) (lf 3440955) (lf 3440955))) (node (node (lf 10805829783) (lf 7084387477402337886232) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595480224) (lf 1008908577555513402) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1949898) (lf 936853185225015304) (lf 1949898) (lf 1949898)) (node (lf 3359079) (lf 8560081973902582349860) (lf 3359079) (lf 3359079)))) (node (node (node (lf 684626317392527492) (lf 1008900880973791243) (lf 1044949474571255856) (lf 684626317392527492)) (node (lf 1333122667527831560) (lf 9371810775139363586092) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 121509793800333) (lf 1008918473160163404) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153058410315186392) (lf 1044953870201847820) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 7674638256168252833928) (lf 1144016568389681163) (lf 130856380924014) (lf 7674638256168252833928)) (node (lf 4362477613) (lf 119852807815220) (lf 4362477613) (lf 4362477613)) (node (lf 122610379350219) (lf 114359276625942) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211535) (lf 936836693489877014) (lf 3211535) (lf 3211535))) (node (node (lf 7969822186296669536392) (lf 1144034161180262490) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564735) (lf 1035940071326974006) (lf 1564735) (lf 1564735)) (node (lf 8302034753247350751392) (lf 972859992011096072) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227973) (lf 6125057710773940551712) (lf 3227973) (lf 3227973))) (node (node (lf 10625756967207516225552) (lf 918817891968155672) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 945866985711370435) (lf 9372062984415078187066) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 16040911023) (lf 6124994649384040972300) (lf 16040911023) (lf 16040911023)) (node (lf 3408249) (lf 7305703377987562766374) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 8191237165519779430438) (lf 1138823)) (node (lf 3422855203) (lf 9371927857734559154200) (lf 3422855203) (lf 3422855203)) (node (lf 98530627489893313900199942) (lf 1144019866924777536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007715) (lf 6493992581253686394892) (lf 1007715) (lf 1007715))) (node (node (lf 112711552868493) (lf 123154631229492) (lf 1044943977549987910) (lf 112711552868493)) (node (lf 11068532859376786292772) (lf 1035922479141011500) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714439) (lf 136347495612500) (lf 16040714439) (lf 16040714439)) (node (lf 141304358953199) (lf 6494001592850987663380) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10182836929063844724740) (lf 123154362794056) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 102266595197074) (lf 126450683002932) (lf 102266595197074) (lf 102266595197074)) (node (lf 69825498701915) (lf 107764488511556) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178785) (lf 114361558548502) (lf 3178785) (lf 3178785))) (node (node (lf 14832328853) (lf 7527046284777389129752) (lf 14832328853) (lf 14832328853)) (node (lf 9371810785588751483038) (lf 1144037459110920246) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 108203214782563847118798918) (lf 972867688592605192) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424597) (lf 114361558630432) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 864774700399067160) (lf 972874287944171562) (lf 4630618117)) (node (lf 11611185285) (lf 1144008871808237612) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 112155823800392) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 7305703363693911605260) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 5637586955) (lf 936857586895470654) (lf 1695889)) (node (lf 1433647) (lf 5637586996) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 1117015860944044118) (lf 14698569923) (lf 14698569923)) (node (lf 17249067201) (lf 118759605043220) (lf 17249067201) (lf 17249067201))) (node (node (lf 86871553228934) (lf 9060401236) (lf 86871553228934) (lf 86871553228934)) (node (lf 16644513944) (lf 102260219002934) (lf 16644513944) (lf 16644513944)) (node (lf 140202833862815) (lf 122060287205470) (lf 140202833862815) (lf 140202833862815)) (node (lf 3375413) (lf 118761215672342) (lf 3375413) (lf 3375413))) (node (node (lf 1302559) (lf 1143997876691959832) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 981886979388538938) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121032807) (lf 972874285662470152) (lf 8121032807) (lf 8121032807)) (node (lf 3277151) (lf 8560289137286418513952) (lf 3277151) (lf 3277151)))) (node (node (node (lf 319495) (lf 1116976279800709144) (lf 7453340386469849055280) (lf 319495)) (node (lf 2617548809) (lf 8043618180232095678508) (lf 2617548809) (lf 2617548809)) (node (lf 1495254455082893380) (lf 1008926169741606984) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 206716307161204) (lf 7453376395475658784780) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288473609) (lf 102263910105146) (lf 118761216065606) (lf 3288473609)) (node (lf 12819226795) (lf 1144016568389681204) (lf 12819226795) (lf 12819226795)) (node (lf 136354476007576) (lf 114358337101832) (lf 136354476007576) (lf 136354476007576)) (node (lf 3383707) (lf 8560289130689348747284) (lf 3383707) (lf 3383707))) (node (node (lf 101715631349909) (lf 126450683002891) (lf 101715631349909) (lf 101715631349909)) (node (lf 102816351084699) (lf 112155286896694) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025179345) (lf 7453151213295266594824) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162431) (lf 7453277323980437848090) (lf 3162431) (lf 3162431))) (node (node (lf 12819095707) (lf 837753099346460696) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 1008908577555529786) (lf 4765294659) (lf 4765294659)) (node (lf 15973564586) (lf 936857583271591944) (lf 15973564586) (lf 15973564586)) (node (lf 3375473) (lf 118759605174308) (lf 3375473) (lf 3375473)))) (node (node (node (lf 83572548509830) (lf 1144008871808172043) (lf 882809992917844030) (lf 83572548509830)) (node (lf 10994466657705893576714) (lf 1008900880974020652) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 990906280989720716) (lf 981896874993303628) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1153058409375531192) (lf 828744804740546580) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1812127763) (lf 105562176651328) (lf 8781695136252470034526) (lf 1812127763)) (node (lf 4362477585) (lf 139646433034292) (lf 4362477585) (lf 4362477585)) (node (lf 122610245066907) (lf 101165808181280) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 828752501456273430) (lf 3326223) (lf 3326223))) (node (node (lf 10404224882845061103626) (lf 1117015860944044039) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356211759) (lf 119852807913526) (lf 35738356211759) (lf 35738356211759)) (node (lf 9445746396616225063072) (lf 828747002958528520) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3260743) (lf 6494001599448057430048) (lf 3260743) (lf 3260743))) (node (node (lf 15100813471) (lf 1143997876692123672) (lf 15100813471) (lf 15100813471)) (node (lf 46734412161093) (lf 981890277923422272) (lf 46734412161093) (lf 46734412161093)) (node (lf 140203773452463) (lf 7231799293808627335180) (lf 140203773452463) (lf 140203773452463)) (node (lf 3506553) (lf 855785095410728998) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335435) (lf 9060139019) (lf 8560181054193896308774) (lf 1335435)) (node (lf 6644097059) (lf 9150620972045170425880) (lf 6644097059) (lf 6644097059)) (node (lf 113263053914246) (lf 1116998268757917760) (lf 113263053914246) (lf 113263053914246)) (node (lf 811059) (lf 7305658327697637818380) (lf 811059) (lf 811059))) (node (node (lf 7527046280383705464964) (lf 136347495333899) (lf 1044946176573243466) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 9150566939844758159404) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329751244) (lf 1144034160575987796) (lf 123159329751244) (lf 123159329751244)) (node (lf 141304358756543) (lf 936839991890591764) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 83572884127876) (lf 136348502523976) (lf 83572884127876) (lf 83572884127876)) (node (lf 1387172460461588500) (lf 1035947767908483124) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825498701903) (lf 13960151157) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260711) (lf 7305766419586253045782) (lf 3260711) (lf 3260711))) (node (node (lf 12684894357) (lf 9371720692151699734552) (lf 12684894357) (lf 12684894357)) (node (lf 35738356162593) (lf 864793387868880954) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777095) (lf 7305658325498614562824) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359063) (lf 7305766425083811184672) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000343173) (lf 83571944095768) (lf 7453340383171314171946) (lf 10000343173)) (node (lf 6912532515) (lf 918828887084285996) (lf 6912532515) (lf 6912532515)) (node (lf 13893214411) (lf 1117004865827602504) (lf 13893214411) (lf 13893214411)) (node (lf 8523800663) (lf 8560081960708442816524) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302663) (lf 119855827861558) (lf 118761216000062) (lf 1302663)) (node (lf 7449485359) (lf 126450682740788) (lf 7449485359) (lf 7449485359)) (node (lf 1531287650685304852) (lf 8486511200076538052698) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1157564758855778496) (lf 972885281584218132) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 18143619768329) (lf 126450682986507) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 1035930175722176566) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621479582) (lf 828739306377019400) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3506485) (lf 1044953870872936470) (lf 3506485) (lf 3506485))) (node (node (lf 6375612447) (lf 918817891968008216) (lf 6375612447) (lf 6375612447)) (node (lf 106115557105825) (lf 1144016568389795898) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047274569) (lf 891813890416492552) (lf 7047274569) (lf 7047274569)) (node (lf 3408225) (lf 936839992964333604) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1368199) (lf 837764092583575563) (lf 972885283463266352) (lf 1368199)) (node (lf 7046750217) (lf 864785691287486508) (lf 7046750217) (lf 7046750217)) (node (lf 114912724082885) (lf 1035951066443415624) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303956299961) (lf 972888579582279692) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11879456909) (lf 102260353220619) (lf 1044953874094161990) (lf 11879456909)) (node (lf 16040583343) (lf 105558888153140) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 747674512212148236) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 7305604289999667413014) (lf 3260681) (lf 3260681))) (node (node (lf 119309428007061) (lf 139647037456470) (lf 119309428007061) (lf 119309428007061)) (node (lf 846779546229620890) (lf 123151745351734) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 141302345490593) (lf 8559955857719852957704) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408193) (lf 114361558581274) (lf 3408193) (lf 3408193))) (node (node (lf 14966841503) (lf 9150422813661565763608) (lf 14966841503) (lf 14966841503)) (node (lf 5570617411) (lf 8265123232001670463546) (lf 5570617411) (lf 5570617411)) (node (lf 1957999) (lf 118761215557640) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 972886382169604132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 352267) (lf 102258474123275) (lf 999903583229689918) (lf 352267)) (node (lf 12550774955) (lf 918828887621337132) (lf 12550774955) (lf 12550774955)) (node (lf 7449731147) (lf 8265123241897275113548) (lf 7449731147) (lf 7449731147)) (node (lf 1007725) (lf 972859992816402452) (lf 1007725) (lf 1007725))) (node (node (lf 12013707411) (lf 105558888153099) (lf 12013707411) (lf 12013707411)) (node (lf 105564995961004) (lf 1008918473160097844) (lf 105564995961004) (lf 105564995961004)) (node (lf 999920078253867162) (lf 101166210834470) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211543) (lf 7305658333195195957270) (lf 3211543) (lf 3211543))) (node (node (lf 12550660251) (lf 1144037459983581280) (lf 12550660251) (lf 12550660251)) (node (lf 96111964126363120197550110) (lf 139646433132598) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1900740) (lf 6493974564656153624584) (lf 1900740) (lf 1900740)) (node (lf 3457353) (lf 936839992695898144) (lf 3457353) (lf 3457353))) (node (node (lf 12953329817) (lf 9371864807339775852568) (lf 12953329817) (lf 12953329817)) (node (lf 11953832472922519257092) (lf 1144019866924679232) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449944113) (lf 6272586616372495335436) (lf 7449944113) (lf 7449944113)) (node (lf 3375485) (lf 114361558679590) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 548883) (lf 3506557) (lf 7305766428382346068006) (lf 548883)) (node (lf 106113677861009) (lf 981868287690981400) (lf 106113677861009) (lf 106113677861009)) (node (lf 43435608825923) (lf 9150503900445091135552) (lf 43435608825923) (lf 43435608825923)) (node (lf 202317388120112) (lf 936833394283855884) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 1663115) (lf 112155286732811) (lf 118760410644548) (lf 1663115)) (node (lf 1417261) (lf 94563772039212) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 9150593979034708475980) (lf 14027448519) (lf 14027448519)) (node (lf 17181671612) (lf 972865490374623252) (lf 17181671612) (lf 17181671612))) (node (node (lf 12013756563) (lf 1116998269764829248) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 119852807913524) (lf 1466419) (lf 1466419)) (node (lf 1810651) (lf 101166881923120) (lf 1810651) (lf 1810651)) (node (lf 3522841) (lf 7231916392896497319958) (lf 3522841) (lf 3522841))) (node (node (lf 120407194820755) (lf 1144040757645852683) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200686117039) (lf 139646433148982) (lf 140200686117039) (lf 140200686117039)) (node (lf 1892455) (lf 972865489569316872) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 7231916398394055458848) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7158066364012550996100) (lf 774702707851493400) (lf 999917875672891430) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 94562832252972) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 9371927879724791709760) (lf 57729259987013) (lf 57729259987013)) (node (lf 1728691) (lf 828755799320117260) (lf 1728691) (lf 1728691))) (node (node (lf 385035) (lf 102258474139659) (lf 122060287705182) (lf 385035)) (node (lf 97318390243469) (lf 9150620983040286703660) (lf 97318390243469) (lf 97318390243469)) (node (lf 123159329734800) (lf 1144040757645852756) (lf 123159329734800) (lf 123159329734800)) (node (lf 1153061708850118878) (lf 7305703368091958116372) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 84023517438318590189256710) (lf 112155958018059) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503578662) (lf 1144037459110920244) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364418591) (lf 114362363633732) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195179) (lf 972885281718435862) (lf 3195179) (lf 3195179))) (node (node (lf 14832279693) (lf 918817891967991832) (lf 14832279693) (lf 14832279693)) (node (lf 106115691421881) (lf 8265006138411358617658) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108016365787996358) (lf 8560036922513145774088) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3359067) (lf 8191246169420499304480) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 981868287690473483) (lf 855785096081817648) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 1035922479140749356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698537163) (lf 136347495596104) (lf 14698537163) (lf 14698537163)) (node (lf 17114800375) (lf 1044936278015803404) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695919) (lf 136348502523958) (lf 972886384317087812) (lf 1695919)) (node (lf 7449468967) (lf 918836583665713204) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 9372063002007264231514) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 8560181044298291658772) (lf 3293443) (lf 3293443))) (node (node (lf 119307280507029) (lf 139646433132555) (lf 119307280507029) (lf 119307280507029)) (node (lf 94905178124557991190806554) (lf 105558753935414) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 23623114846) (lf 8559919828922833928200) (lf 23623114846) (lf 23623114846)) (node (lf 3522871) (lf 828753601236353050) (lf 3522871) (lf 3522871))) (node (node (lf 6375596055) (lf 1035911484024471576) (lf 6375596055) (lf 6375596055)) (node (lf 7121298999747529801888) (lf 9150503897146556252218) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16712016103) (lf 1044936277747367944) (lf 16712016103) (lf 16712016103)) (node (lf 3539297) (lf 7305703376888051138596) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4899086345) (lf 94567060389932) (lf 972888581998198832) (lf 4899086345)) (node (lf 1333122667527847972) (lf 8265006130714777223212) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 121510062301381) (lf 1144050653250650184) (lf 121510062301381) (lf 121510062301381)) (node (lf 141303956185273) (lf 999913475881549836) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11879587985) (lf 1035930175722176523) (lf 999913480042299466) (lf 11879587985)) (node (lf 4362477613) (lf 1144019866924613684) (lf 4362477613) (lf 4362477613)) (node (lf 12765696389844702937114) (lf 792716006044074006) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293453) (lf 828750302432985110) (lf 3293453) (lf 3293453))) (node (node (lf 6789122479188201341064) (lf 1035947767908483083) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953559213) (lf 112155958018102) (lf 12953559213) (lf 12953559213)) (node (lf 141302345441441) (lf 828744803935240200) (lf 141302345441441) (lf 141302345441441)) (node (lf 3547567) (lf 999913476821073946) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293649) (lf 8043645190834743672856) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624729795) (lf 9371954898024021098554) (lf 13624729795) (lf 13624729795)) (node (lf 69826438291535) (lf 1044953869933412360) (lf 69826438291535) (lf 69826438291535)) (node (lf 3424627) (lf 1071975469576732708) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 8781505954281794551846) (lf 1204357)) (node (lf 1335331) (lf 8265123213309972791320) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 1008911876090396736) (lf 56630687899719) (lf 56630687899719)) (node (lf 974947) (lf 8781343810401557757964) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 5771788299) (lf 114362498351174) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1116987273641623596) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 9372062994310682837068) (lf 14966972619) (lf 14966972619)) (node (lf 14093884496544902529086) (lf 936838892378947604) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 46732801122323) (lf 9060384840) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 139646433132596) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 118759067967536) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 855785094336987158) (lf 3277083) (lf 3277083))) (node (node (lf 10805797005) (lf 6862963498122637312024) (lf 10805797005) (lf 10805797005)) (node (lf 864796144299262110) (lf 1144034160575987766) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029808365639) (lf 6493992579054663139336) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490125) (lf 855785095008075808) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 837753097467133959) (lf 8781650069469870669862) (lf 4630585349)) (node (lf 29140078338083) (lf 1008900880973856812) (lf 29140078338083) (lf 29140078338083)) (node (lf 1477237857281687620) (lf 9150620994035402981440) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 958517) (lf 8191120057635816423436) (lf 958517) (lf 958517))) (node (node (lf 1187975) (lf 9328721974) (lf 1071984267011932264) (lf 1187975)) (node (lf 846773498580123788) (lf 105557411676212) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5704933443) (lf 1117012562409111638) (lf 5704933443) (lf 5704933443)) (node (lf 1148553160883421374) (lf 855785094202769428) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 711652314142883974) (lf 1035940071326973963) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12886417560) (lf 864793387331960886) (lf 12886417560) (lf 12886417560)) (node (lf 140202833862875) (lf 127557308424296) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457325) (lf 8191246163922941165590) (lf 3457325) (lf 3457325))) (node (node (lf 990895282853200012) (lf 1008889885857579032) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 106115691389089) (lf 918836583665827898) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076870068535266164902) (lf 828759097586614280) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490139) (lf 1044949473497514016) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 1035911484024225803) (lf 118759605272624) (lf 1105927)) (node (lf 126455515504774) (lf 837764093523214380) (lf 126455515504774) (lf 126455515504774)) (node (lf 59928551710789) (lf 126450683002952) (lf 59928551710789) (lf 59928551710789)) (node (lf 2039929) (lf 8191210129628363997196) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 864793387331960843) (lf 1044949475913433156) (lf 2214731789)) (node (lf 12819243183) (lf 1008908577555300404) (lf 12819243183) (lf 12819243183)) (node (lf 136904298930329) (lf 9372063008604333998182) (lf 136904298930329) (lf 136904298930329)) (node (lf 3482023) (lf 1071971070456479764) (lf 3482023) (lf 3482023))) (node (node (lf 119307280507017) (lf 123151745466379) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015911276715) (lf 1035933474257109046) (lf 105015911276715) (lf 105015911276715)) (node (lf 23623114784) (lf 828743704423596040) (lf 23623114784) (lf 23623114784)) (node (lf 3473723) (lf 7453250302382673575962) (lf 3473723) (lf 3473723))) (node (node (lf 12819112095) (lf 837753098406936600) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933327044768) (lf 1035930175722389562) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1949866) (lf 972881982243979272) (lf 1949866) (lf 1949866)) (node (lf 3424615) (lf 855785095276511268) (lf 3424615) (lf 3424615)))) (node (node (node (lf 684626317392527492) (lf 1035922479140667403) (lf 999917876343980080) (lf 684626317392527492)) (node (lf 1400875) (lf 94563637723180) (lf 1400875) (lf 1400875)) (node (lf 990906280989769924) (lf 1035940071327039564) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1153058410315186360) (lf 8781650055176219508748) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1204243) (lf 105562176553024) (lf 1044957173300133982) (lf 1204243)) (node (lf 3288702993) (lf 123151745351732) (lf 3288702993) (lf 3288702993)) (node (lf 122610379350171) (lf 118757323137046) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244303) (lf 972865490508840982) (lf 3244303) (lf 3244303))) (node (node (lf 7969822190145161576584) (lf 1144034160575987723) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356244535) (lf 1117004865827602486) (lf 35738356244535) (lf 35738356244535)) (node (lf 9445746397716005191840) (lf 8191029983444245594120) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162439) (lf 6493992592248802672672) (lf 3162439) (lf 3162439))) (node (node (lf 87046201075363972919787536) (lf 981868287690866712) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 918839882200711232) (lf 1613893) (lf 1613893)) (node (lf 17114718415) (lf 6272568601973985820684) (lf 17114718415) (lf 17114718415)) (node (lf 3424633) (lf 936845490656772134) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 936857585284857894) (lf 1204359)) (node (lf 6644080675) (lf 8486511163792654336024) (lf 6644080675) (lf 6644080675)) (node (lf 98531217785703672605851654) (lf 981890277923536960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007699) (lf 828752500785184780) (lf 1007699) (lf 1007699))) (node (node (lf 11610988677) (lf 126452897726516) (lf 1071965575314260038) (lf 11610988677)) (node (lf 11068532859376786292748) (lf 1116987273641639980) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040845519) (lf 1008926169741606996) (lf 16040845519) (lf 16040845519)) (node (lf 141304358953183) (lf 828753600833699860) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10182981044251920580612) (lf 123151745351691) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1387172460461703204) (lf 136347495612468) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332690001999) (lf 107764488560708) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211553) (lf 118759605059606) (lf 3211553) (lf 3211553))) (node (node (lf 12684845197) (lf 774702704563159064) (lf 12684845197) (lf 12684845197)) (node (lf 1144019871287591070) (lf 1117019159478976566) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 108203214782563847118798886) (lf 8560027915313891016712) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473749) (lf 118759605141536) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483200005) (lf 864774695634010123) (lf 114361558712362) (lf 2483200005)) (node (lf 94569074278532) (lf 837764092583657516) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 112155958018120) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147479) (lf 7453277316283856453644) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302667) (lf 9328820278) (lf 972886383914434622) (lf 1302667)) (node (lf 3288719403) (lf 5771804724) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 1117019159478976598) (lf 14698569875) (lf 14698569875)) (node (lf 17249018081) (lf 1044936278552674324) (lf 17249018081) (lf 17249018081))) (node (node (lf 1253401) (lf 5772050443) (lf 1253401) (lf 1253401)) (node (lf 136352328261784) (lf 102260353220662) (lf 136352328261784) (lf 136352328261784)) (node (lf 140202699612319) (lf 5903588682303826657288) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391797) (lf 999913476552638486) (lf 3391797) (lf 3391797))) (node (node (lf 2214846491) (lf 837753097467379736) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744801) (lf 1008908577555415098) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047274569) (lf 8560081958509419560968) (lf 7047274569) (lf 7047274569)) (node (lf 3318163) (lf 6494001601647080685604) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 1143997877296545816) (lf 972881984928333872) (lf 581639)) (node (lf 7046750245) (lf 8264979109117012951084) (lf 7046750245) (lf 7046750245)) (node (lf 1495237412451287052) (lf 1035947767908483144) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 206716307144808) (lf 972886380558991372) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 3288604689) (lf 918836583665713163) (lf 1044949476047650886) (lf 3288604689)) (node (lf 16040452267) (lf 105557948629044) (lf 16040452267) (lf 16040452267)) (node (lf 16644776088) (lf 118756383563784) (lf 16644776088) (lf 16644776088)) (node (lf 3178761) (lf 5903651740395191353366) (lf 3178761) (lf 3178761))) (node (node (lf 119307817394325) (lf 126453166162006) (lf 119307817394325) (lf 119307817394325)) (node (lf 855787295844221098) (lf 5637734454) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025179297) (lf 936830095480487944) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309887) (lf 936845489851465754) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 8043618169236979400728) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 1035930175722405946) (lf 5033730115) (lf 5033730115)) (node (lf 893005) (lf 972886380290555912) (lf 893005) (lf 893005)) (node (lf 3408241) (lf 999900283352629284) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1138699) (lf 9060139060) (lf 891817192172601406) (lf 1138699)) (node (lf 10994520702001000833034) (lf 1035922479140896812) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1695823) (lf 1035940071327055948) (lf 1695823) (lf 1695823)) (node (lf 1040507) (lf 7231799298206673846292) (lf 1040507) (lf 1040507))) (node (node (lf 5570224147) (lf 105558753935371) (lf 5570224147) (lf 5570224147)) (node (lf 106114751783085) (lf 112155823800372) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245001371) (lf 909815093511405600) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 936838892513165334) (lf 3195157) (lf 3195157))) (node (node (lf 10404368998033136959498) (lf 1117015860944044043) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956087) (lf 123151745450038) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913024067) (lf 7453178234893030866952) (lf 6913024067) (lf 6913024067)) (node (lf 3342663) (lf 828753601639006240) (lf 3342663) (lf 3342663))) (node (node (lf 106113677910169) (lf 8043699234030272217112) (lf 106113677910169) (lf 106113677910169)) (node (lf 42336097181701) (lf 1008911876090298432) (lf 42336097181701) (lf 42336097181701)) (node (lf 1144045712428351662) (lf 7453160222693544607756) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3539321) (lf 882806693175001126) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597579) (lf 102263641554955) (lf 118761215803430) (lf 1597579)) (node (lf 3422904355) (lf 9371981900930087698456) (lf 3422904355) (lf 3422904355)) (node (lf 1035941177349128326) (lf 1144019866924793920) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 679987) (lf 7453232280287582666764) (lf 679987) (lf 679987))) (node (node (lf 139275) (lf 139647037456436) (lf 14497218744) (lf 139275)) (node (lf 97318390292621) (lf 9371927868729675431980) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322190992) (lf 1035951066443415636) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140204310388959) (lf 972868788909555732) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1237015) (lf 139647037456456) (lf 1237015) (lf 1237015)) (node (lf 34638307680279) (lf 1117012562409111604) (lf 34638307680279) (lf 34638307680279)) (node (lf 69825498701855) (lf 13960151163) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309863) (lf 972881983183503382) (lf 3309863) (lf 3309863))) (node (node (lf 14832378005) (lf 83566508015640) (lf 14832378005) (lf 14832378005)) (node (lf 175926223028272) (lf 7527136375461634375738) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777063) (lf 7453232278088559411208) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408215) (lf 972881983854592032) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074084997) (lf 83568521052171) (lf 8191210146121038413866) (lf 11074084997)) (node (lf 3691372583) (lf 94563637575724) (lf 3691372583) (lf 3691372583)) (node (lf 120410282221763) (lf 1144026463994478664) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800631) (lf 891813890684928012) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433735) (lf 119852807667723) (lf 1044949475510779966) (lf 1433735)) (node (lf 3154468903) (lf 136347495350324) (lf 3154468903) (lf 3154468903)) (node (lf 12544308434414017740820) (lf 9150593986731289870426) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162371) (lf 8191237155624174780436) (lf 3162371) (lf 3162371))) (node (node (lf 18143619751945) (lf 136348502523988) (lf 18143619751945) (lf 18143619751945)) (node (lf 11585104751532957909034) (lf 1116994970222805046) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9371954918371161129118) (lf 7453115184498247565320) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522869) (lf 1071975468637208598) (lf 3522869) (lf 3522869))) (node (node (lf 2080595991) (lf 83568521297944) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 918836584202731578) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121032777) (lf 909828288926007304) (lf 8121032777) (lf 8121032777)) (node (lf 3440993) (lf 972868789983297572) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1630343) (lf 864785690750451719) (lf 8191237171017337569328) (lf 1630343)) (node (lf 3288637449) (lf 7527136367765052981292) (lf 3288637449) (lf 3288637449)) (node (lf 121510062301387) (lf 1117015860944044104) (lf 121510062301387) (lf 121510062301387)) (node (lf 136905775456473) (lf 8191264172823892541452) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14026940557) (lf 981886979388424199) (lf 1071975471858434118) (lf 14026940557)) (node (lf 1450033) (lf 981890277923356724) (lf 1450033) (lf 1450033)) (node (lf 52232909905995) (lf 1071933684980760588) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178765) (lf 936833394954944534) (lf 3178765) (lf 3178765))) (node (node (lf 101715631349897) (lf 139646433148939) (lf 101715631349897) (lf 101715631349897)) (node (lf 855786745484361882) (lf 126450682888246) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709890961617) (lf 5903633718300100444168) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440961) (lf 999900282681540634) (lf 3440961) (lf 3440961))) (node (node (lf 1318945) (lf 9371783742546483036184) (lf 1318945) (lf 1318945)) (node (lf 6644359235) (lf 9150566947541339553850) (lf 6644359235) (lf 6644359235)) (node (lf 8523735143) (lf 999913475613114376) (lf 8523735143) (lf 8523735143)) (node (lf 3506545) (lf 118761215787044) (lf 3506545) (lf 3506545)))) (node (node (node (lf 614411) (lf 105562176487476) (lf 1044939579503476798) (lf 614411)) (node (lf 11745452195) (lf 8043699245025388494892) (lf 11745452195) (lf 11745452195)) (node (lf 6375989319) (lf 8486484170782192386124) (lf 6375989319) (lf 6375989319)) (node (lf 208915397509228) (lf 8559964871516177481748) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14161191059) (lf 981890277923356683) (lf 14161191059) (lf 14161191059)) (node (lf 97318457409680) (lf 1035940071326974004) (lf 97318457409680) (lf 97318457409680)) (node (lf 999920078253801626) (lf 114360350367782) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227927) (lf 936839992024809494) (lf 3227927) (lf 3227927))) (node (node (lf 14698143899) (lf 1117019160485757030) (lf 14698143899) (lf 14698143899)) (node (lf 96114251522628260181950494) (lf 119852807929910) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1900708) (lf 828750301493461000) (lf 1900708) (lf 1900708)) (node (lf 3490121) (lf 972868789714862112) (lf 3490121) (lf 3490121))) (node (node (lf 15100813465) (lf 981868287690965016) (lf 15100813465) (lf 15100813465)) (node (lf 13758931139) (lf 918839882737614912) (lf 13758931139) (lf 13758931139)) (node (lf 202317522370664) (lf 6493947545257412608012) (lf 202317522370664) (lf 202317522370664)) (node (lf 3391869) (lf 118759605190694) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p37475 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50e8fc808e80db050c036527385a20c0a938c2cf073149be1ce81e8a4db1dbc36b526580ba168c21151e7a45e07ba3c1c7710ee71fec3c146ef810a0b2c06446eb8156479c093400381561bac37787f90fd21b5c3b9806b000610520e0c1c100f64992935c0b5018e0bfa934c4890a85499e24b8542a4cb03d4191812a849f01741275263816a0c0a930c56509491bd637a80aaa4bf055c269525d80a204f40935231827a48c292dc6eb01551f9640087e50c4149661f08402a4af1bfc38651db801202ac8ed86c0a4ab03e43bb5253818e12923bbc05b03b604ba1bec1c100f60df23b6c7e90ed91d5e11182ae825b03e4096413180b604c2388c7590eed0df61be81750eae1edc38851f9a3f202aa928c1370669493e02282a3249b088c11b46ed8dda02aa925d2250749492606e82faa48f0144066808b00d6491636d86e2a48712c428884e4a43b017490e524183aa48fe1678394a47b030c916427380fa09ca91dc26724731c8c3f9521b8c56486a91bc2e7074948d61b9839ea467203c3a5c8010e9548c602880d3037207a4092922f8dfe1c62916c0b1060548ae0738302883b017c24383e108391ca6024811c8dcf1ca43db86e6a453037415382faa44f0b3418152258fde1d7a124c2cd0491194e32992238cfe1fb440087fea4431cec391c7dd0e45487e02d80f90261195631584ad0ca91b463688798a43b0b348e944a7894e152290dc6330ca5486640787a990021ea23a4c749101a1d6c90bc2f1073d46a68d487488fdf1fc43f747a58f4a1f1440a479390021e4a90ac62f06160c628d8c39f23621d22348c63d0a321a42909c30b062d46f6187837b0681202e406880b23794846315830b06821d2440687eb0ca5483e24580c8a40b18bc902412d80b60764096520586164812393c2750156476c39347258ff21c92906c03f00e5482e0629209818e0e62903c7190db71fa436d412b80a602ac8f3812aa40b0c5c8cc8340a40720343a446e18ff61b82900c6d50d2147fe3fd8726a3fb08141e851fb836e02ac04691f98dd61fe436f51f7807600f40d846cb8eee02ac36586f4a3eb1bbc05551f38fd21dca8f8c3db098e106a8f7c1cf073147b601f9132a3d7021c8f4c485019147968f280aa8dff1fa437f51e78dfe1fa437751e58de2456409246fb8ff21bea8f1c2d923c30174124470f8fa61c3a8efc05900d91c2e3fd870aa3bb123c2a1476f8ff21dba8edc7fb0dd9476638a81eaa3af035c0f480ab23ae1c5238ec399059e0f42380c7010fa61c7238fc7170def1fec37b46f3859e037417f46c98e3e02ac36486f2831b020c080818ca3af1fe437551d5816202cc1cc51d3844209223edc6010d9f1b3c3ed51d18c661a3c8e7d10b0ca1473602f83e10841472e0098025046d47260209128a38f1a3c36ac80b0daa1ff63fe867ea38b038c17f51c381060632886c63322190e4e249856a87230e4c06183908e8f16fc8bb46d38da61d1a8ccd1990e9147061148628a3030da428691808cab12f43cc86550da31b443fa51bf812611d28dec633233946ee3f6873790021cda8dcc62d095612f28dbc641081e13228cfc0c70a81152e33f854b233e1ffa8dac7c30da21d8c1d051b3a2a2009a8d8c6d50eb546be2a4862d09561efc3ca84bca35b18fc34851ab83ca0e828d4c6d50eb60e828d3c75b0e8320343a051a585e2448a8d1c243203d46862a38793233f20043de519d8cee1a428cdc80b2333203439a515386321ce633f91530e71465e3158654a32b1414343519382420ca28c8c30904860c9a3f3c7e70c411e563f88794a31f191c354518d8f5e1f143a8518b8f221e9e40687a6a3131e9c40687eaa30f08142ba46cd8d9a1d14194479d901a1e728c2c7f10e71460e2868093040606ba8c0c201012606ba8bfc6450242132a8bec2d5050945ee282844308dd45e633b868d0bfe202c40687d4a2ef19448bac547094f1fbc3f887be893b127405a84a6a2e71ac433751718c7e0ddc193516f8c5a12ac25d516d801e008c201516b844a088c1ae42a184460a841425169870a0d628b3c05901c601b2039c05900e544b61f3912ca2cb1adc33a516386c60d728b0c0b1016a14ea3aac7f90ea9457e35a915d86ce1a1a8adc05f08391dd63ba91598fa61c028abc1db0269455605d80c1004d454e3f88802a2a30894314514f80be123420e514d8c8e14e2037c05901d201ba8a5c4970191452607f84b8a28f142423851458912450e0e8853aa283038402c815f00d944fe070805900df0584037513d82ae136a89dc50908e944e63238670a26f156c89ac489094901c602c80e300e144ce02c8070a263039c1df8302a25f0b442fb512d810e123422545698ad21584343453d8ab21544343441f80be0f8420f45398a7a031429c512b890e1292894c05901ca01c2893c05901ca01ba892c4870839448e33f839f0ffe20043ae51218a1a447e1b58686a23b1434343511b89c6446633f87a7101a1ff288bc2270509445614a91138cfe1cbc3ee8804a2231424343510f8c5618cc33b85ad0b6216cc2ee910d8ca61a3c885c7eb2213203440551078c5618dc32a51058c5618e432a51038bb20bb430351018cf60c3c1b7833e84a3089c1698250a1ff19e428884b109c543f62eb8454a1f70bb42ec8294a1f3090c13346518c56194287bc40f085d) (ReplayFast.packedGroup 6 0x4da613e85cea6cf4d2c343936586d6176443753518f5e13a29a5d3512696239c9b1c3650d0d4d860ae81aca6bf19fc3069196a6bb2264397935b84620a629a5d34b0cf601ec03e889926b31ff4185920306894d5e1b08686a6ab4cd449e535384fa0d5a9a8c07b00fe141c286893d12ce24bc99a9345269f1e343d6534d8cfe4d2e316893ca693239c44c934786160d129a2c07f00f211629a1d223232d4d063518358a67f1fbc3ca8651097616cc99ec3ef0af94cee0ef83caa6731fbc8cb53378d761a1a1a3c30f06f60d1a99ac4ad09d14cce03f847d0f014cc604080db01914cbe0078236a65b141428052d983d24b64045532b8062014c067808b0ff24ca637d86dea64f03442288035011d4c960688451006a050a991c50b03654c860178429082e4c7e936806aa63b418c2b9c42920b915b62b986810ad94c6e04592d903d54c660719317808244ca98ac1c506460492989c2ff018e1282988c04302394c3e05882fea61b137429d530b891215020d0c1a10d0d4c262b38686a60f030c09753058d6e1a1a981c3e90c514c062b2849ca5ff0b3c1d692f4a5fb481420143bd878a0ef434352fb890e109297cc4ad09c54bde28881eaa5eb03ac18152f380b6076406452f187721a1a922d24501194bbe8d3839ea56b038c95a52ed801e477a8ecc6fb23b14ad601e92b4a5d70b4417d52e985a20bfa973c0eb09414b96063849ea5c707741c752e1859e0c0a1c1c383019149d616781dd24e9452e0ee914aa5bf03e409a529b83b2016c94d52dd825e008c8ad52db83d6023496cc6e10e2d4b3e24b92cea5af124c212514b85ba452a96ac49308454b4e37c86e2a5a3124c8ad52cf8d4a4aea966c021023909d601580cd04e94b2e185833ea59302cc058838e9cc339542c68e608e030c5c39b875d073d091e3808246a58f049c962d1590d894b0e243849e8293073c0a4813287630ec434352c1861e0d0490187fca57f0f848ad52bd8f02476295dc2dd0bed4ae62aa84a4a56f45ac11b52b582b2477a959c12724ae05da956d2ad071d4ac600c8236a55f00fc8ef52ad85ba1a9a955c0c7071d4aa63b2867ea54f0da40d652a58d4a0b741cb527d8e6a1e9c271525d83b204ca92dc0f5036e1b7c37287090e3605d40f4833b07360e3a923c0df08d2027213ac08b0dce09d2908c67f0eca0e82902c3e50c51480616e869b072d44e635891388dab1b54346415381c2054c8fdc03d23bd47c63ff91d18f86151a8dec0e9093d46b63c787fea2af03e4097510d895a0fd425d480d8cd617220a1c0790285202633b9200900f18e49084805819e47ea0e0c2c50381200e23d91f0900301e492347fb8cee44323fcc1b924f91fc60dc925c8fd319ec90247e78cf646f23f1c049046d1f7633b91d08fa719dc8d647d180b6455a035c05100d513ae33c84ea89cf19e427344e38cf2138a0bac07b02e9023e03c808e84eb01f413a417780f605da0bcc07b02f1105e02b8416811701e4045443980fe10e220ac0570829106e02b841a8833015c20c424780aa091a093c053024d04a60298128824b014c092443780fe10da046c07901190c6e317831a863318bc18c431d8c5e0c72260c62d098112fe31684be897b18b425e43178c5e0c5a21dc07f08751a3633b868c867f19ec19f44e98cf213a2272c67909c90d1e33d8346868b19ec1a243438cf60d0a1a0c67b0681195e3158656897718b425d468f8cee1a3a349c6770d2509de03e827680db016c03647cf8fe21f9a3e6c7f10f9d1e863f887a08ef71fc43bd47458fe21d12390c7f10e411f1640087e28f1320043c4472b90021caa361c7e90d851be63f486f88f031fe492d46bf8ff21afa3b3c7f90f011d963b387648ea71d9c3a9473f8ece1cfa399c7670e651c1e3b387068f871f143e147af8f8a1eba3ccc7c50f311e3e3e2878e8eff1f143bf47b98fba1f423c6c7dd0f191df63ee877c8c43203431047b7901a1f323acc7590f7115e63db85788f6b1f4c3da471b8fa61c6a363c7fb0d8d1b063fd86c08ed71fec3b5467f901219fa3ffc8070cfd1f8e3ff867e8f97201433f47c9900619fa310c7e30c4115e63e585788d8f1f242bc40098d8e0022362c6c500111b0e36180088d831b0400446bf8d7e0022948c1b725214a8e06c803b23bd092602e8248a42718bc90952438cf2490a348c6770d2145f6042917c85430214150512580be4492950c0e5225544de07491368897021c225409d81020272126c05d0499092e02e824a850b02141425117810a445a09ac05b026901d602c8074825f016c097442180be1082211c05f084504b60a2812ca29f0f9c8a74071807e01c294fc0e523d9094602e8250a53b1acc343529b85ba483a94cc71903d14a5e0a2921ea52b04dc90f5293850e08da948c07b01e605d2947c46909414a3639d872f8fba1cba0d5c1cd0267016c09941a983561a140d4528b8d760d9c88851458ab64512212c05f08494a2633584d8a50f07442a043cf8d021a141e443c7879e1a0c1e352858a322a4a3c2c7590f094a0e01f916680db00f403647098ff21c22364c6c9048d4a062458470a4ff01e4068828f0066022a93ec0f10272049293dc0dd0605474e02e91d2a4f3088493bc2db23c1449e02091268de316dc8bc40ab8de202aa8a0c03f228149d60758489019147e601080190269)) (q (ReplayFast.packedGroup 6 0x1f6c3e553ff855e02e40568302a7eb4fd432853fd8f961b3c30153fb8cf61f129fbc63927ed1b363668810a7f3175c3ff53e38e7e4f8a9fbc329232e4fd636987f6a7e7021c04285d2a7e30c2c8a953ef8a2a13929f6c1fd07954fae36884bca7d31b3c3e55387a70e1f229f3d36b09754f9634283d0a7c71fdc32853e1808e02729efc22b0c514f76110824aa7b70dac9d753d98a8202c4251478388f20f6c20d878308754f5e07584a2a7ab015410886be8833164c20c53d380fe11ec3c053d184ca400a9e7c0d101ae34da9e6c0dd053e02729e5c63b0d1d4f260e780c8a78f039c9e2c1d101914f0e24a8422a7830b2c17f53bf890e12829dec2cb053a4eee1118284a55f0384957480b90161faa9dcc4ad09c94ede1769122a76b18049d5c6cf0fe54c7e98f8414a72348642725383865e19c29bdc4e1086d1b9e145808b0dce09ca9bcc70f0dca02329b9c2cf071d4d763e187fea6b7021416a80c8a6ab041c8e146eb80a61baa9a6c1bf02ea495c093534b809a009a9a4c6b30d4d025617c8367012a0aba9a2c0c7016a092c0089132a677074c864c101026939762468e5ca0cf07541a982d5071d394e1a9917c99e71844328498786da09bc1ab430581ba027217ec30501660bf24c0d1850ebd25ce286809b0365259e2508570920b24141e849558bbe16e4300493d899e4592497c36d2675241693a8574909f12ac42748e78a321a442a488998f862052427c691097a1e54408478b899e142c2b744578d721a1a14bc457052e259c42789730f16261c28a807f00f64e34437c7a92721213e9aa8981052e259c267884f127a4e2c0888898852f4d544c085071ca61a1c35c8905125e01e403e88e710de176417682970e5a1e5422b935513020434332857d07de130449e48e78a0e394c343895519e6239a4aad35513021ae448286b712e61e2c4c3807b00fa0dcc1a18753102e1a444aa4cf3830a4d544c085071ca61a1c35b8973125e01ec03c807d19e609f46fe504185aa0e5a729c07b00fa0dac1b2886f1132239c18583450e9e1cbc2ec937285430b5c150492f8a0e4d544c0878b130e01ec03e86870d7224bc48281b1036606140ef88e706e646a41a14cf18c5a1f2a497c50726aa26043c5898700f601f435b86b912e62414729886f013624bc2eb93450f0e480c67881852755394e9aa89810d7224143c589870cee01e403e85d905da0a5c399934c99e7141c0c88cf18f1601ec03f807d19e2110c27f8f4f0b9a0b5c24b85f699e31e2c4c385450cee01ec03f8079125e175c22c878f0ffe33cc678848501be128a48dc6b908b70cb433844579236394c086845b08ae1a0449e938b12ce41043de879309820fd44978583088611cc92785d2a0834d544c084570d6e25cc3c589872706151a72ec3e70849115e48d84571cba1a1a22bc45712793976729810d00f201f444c8e5d0e761cd43979203269221bc2ec935a9cbb485418e88e704624dea22dc93d08b6394c086938b1cba110c4b3445b925e0fbc03f8079127a4de42eb845a9ca7394c9a5807920824eb4732845d09394106729934b00fe397424e90e49ca7246c49e935d06d6115c9aa898100fe01f472983f5125e432482084730d0e0a7c35c906705e22412864c91b127a115c9a5935d06d6394c1fa892f013611d424284a501d206ca729d34b00fe01e48648e5321964ece230849ca7631f2c3678606a6bb24f49ae886e9cbb01fc03c8e5d08d243929d7c0df01394eb60238465274f0f8c201535d8f16261c316867700f201f42ec935d0f954d96184873f062d4d2e48d893d08ae4d544c086b70d0e4d949aa89810d6e4d2a9b5c7990ffd115e22b850b12e5115e9b5807f00f21eb43c693a712ce141449783f508ad4e9e3d487bd0f16261c28a8546a73f14542a444eb8a4613aa9b7c4ab0f2612ea9aac78b130e4dbc3f687eb0f261ea488493a7125e4d544b3893d273e110c25485d30b9a0b5c2fb848b09760fbc8bd53ab91ce4ea61b98342a74f4dbc3f7878b130e18ac33b85d70f914e962eb9344a74706140d8539f8a0a18cc22184fb273e17329d0c5dd0d194e7e2ee850f0d194e76184837706514e6e3ca84baa73315fc2be804d07ca100a9cbc74d230a48529cac20507954db6282936ca71f141c9c753938f2614649c8c7bd0a8d4e3e0c284fca71b1454273538b80f601fc99a84ad27131eac9c3c79509794e1630f8344a70714644aa53778c66465a9b3c2d507294cfe3f691969047175c22c478ba6ce1acc4b986b113021e2c4aa86370a1e1d1c48d478b8f16259c99f87ed10454cfe9b386b312e601ec3d4924312a9208e9b386b126de26023c5d3670d6226043598681104601dc03f807926ee12a44aa893d0c6e1e2c497844309fe174c2e682d70bde05fc064809309a239723c5d3670d62260403f80790bae4cfc3c58458a6ef4d9c35889810c561a0403f807909f613f4221892f0bae11643c687cb0cf64dda9c0c62309f54d2603d807d06c64d229bfc07900fa0ba414b537d86c61a1a9bdc36310dd4de63c5879522de2552912d225074107d610181f501914dde0c288e6a6eb1fbc882537380f201f41b4836b120a21bc9b8c2ed052d4dbe2e086510c6e25529b6c44309f54d5603d807f26a94dae03d807f0a0e4db29b3d367269614349b5536da6aa259a9b5c5d7125d) (q (ReplayFast.packedGroup 6 0x1641ba9037894a37721bac375206e050ca4e805b1e6a0cb435c80c1017a150432382590cda41a41df8fab0b8e04f487a54ad84b23c2aa53c2551f9540de0a19036a93f4bd483750f5a98e20b2871c0591bc9438645c888d04b2095419183210e01402e1bb900a86eb050c1ba90a6a06f030405784a521d140be4a9824311710dd606080bd06ea1ac42a04375818202f433886470a81050e06080bd028615041ba4fb59d023ed46a7805b00b2406e09c8d669f6b016c74080591afd3a06740813d027e39d2740ce8102763b9a7a0cd6b0272355a481c01700160472460c13b1e290dd61ba8137017a02bca4f866b0cc62304106949d297123061ba949f0cd60164460949d1bbd230602e805b12062304781494d827a3e62481c13d1f69230602d825d1e81212649a8111111916be2d7902d2036162481745af8b5e43842c590e28b5f16342c990f486eb0dd43358143018202f42a0949e86eb16bc424832d0cc605740b188c109de40dc1ba48c18b0e0dd412188c1116652b445c4849a9be2124a5388c49093050ca6f80bd0182150405f94dd10920e5c83e890329c2190c207894ca9c3247c1bb88ee9207240c1bb8984a9bf017c02e89718c9216b2424c0bd028603042a094dd0d7251243188649109241f44a694df081e26141bd897111c9537e05e81430182150483e86b9123e0dec468897186c24fb24a6c0bd0182150402e895d129a254c2a387bb22121a342c98589205921261b694df12e2103c4ae8849129925c64c2884912e1537e48f88491229537602f9092909318c4a6d45af8286030405e884910ae16bc41694dd0d72512431288410a82537c1b694d70fa5537e424907d06f620c41b08359079605cc0ef854d030a1ef442287a924855376416814310ae030405f80bd106a0e5c1bb854120f9536ea6b919ca9b3177c34645af8286215c4248663105a18fc2d794d70d1916be02f805d0bba16bc2ef884ca9af474440a54d586ee1f4ca69c39f29a31d9440b54cf84a636da4b9c36b12e5533628381850359532e39b8318a94352848bf54c9827a04fc73d54b980be017402c84ef297237546f08da10b1a170c48c54b980ba016c03488ad1232090c8118eff04ca04f47f783bf2971531e121884ca98b143420154c380be0174215825d202d530605f80af06053ed602e80591f02362412e8fb4a97f0e141b083cca97b141c34354bba8164852a5cc05d00b236147be825d1f5d52de81182551fc552d61219016a967017c02d80591e2636f409e8f92a963213441c840f1081050e0a184d2a95f017402c8d9b1fd6097c7dc54a984b209547e24143a952050ca4f54a98c8e030405f80af00ba0164335832d295212941818da1204609947f7437580ba01641ba891912e224ec4a988c5095619142a387bd0f7e1e4c3d084bb0992109c2148da686eb017c02e805b295e24444a68821117223ec44685bd0c860c247c18f05203a3a8c2a381e703c203c420687bf0dd61d141ba8326a95f52bc48a890f295b52b42a354af80be01742de840f203952b625587bd0f7e1cdc3c987a1097646dc1f788ad11060c2418b94ab845a1612a54c4ef206e090ca53c8ad118222e4a5288b2a06f25c449d88c51206225c18485470f7a1efc3e387370f421d9418b8253073e254c25586450646132a277c05f00ba16b20a1c0c1017a14ec35880af294e129402c8dc100be423c02d8f15017e02bc027801b0016096412a904d1fa60c0c17f829d054e0a1c1b390371c861a1c15f802b019a141427684ef080642647ae908508f211440df81429fa3017c02c8dbd04aa3f42a53c0c1015e01742528ffca94b12ac8db94a38a8e52863ce87baa93f4284a4ec0c1015e1292a4dc111237152668d383a0a92f041c07e81aca92b141c0d95493808201caa48c4950849523e2d193dca91b17ac2d3548b88ca52261f1844aa90f0af406891f4a90b13d48e15483a38247826d4c365223935e603e807b1b520d4c6bc46e7856e1b9aa40c0af015a0f8c0258026a8ff13dc896547d820a04d2959c1bf01ea04e4959547b81b244caa3cc36b035e4c8ca3bc0fb238551d60fa9466a8e705cc1a0547180b601641048168a8df192c353546d8c6a1942a35c6bb22b951a601e8072a81f1844309940ea8cf142c2b85465835e06b4021809c8543174c15085cca8c7110c23954618afe15f402693a6a8bf09e42e7545d8d0210f4238545b8a2a138aa2cd1ad21f9515e1b5809b055d51561bb83a0a8a70f2416f8600a8a318bca16544f9b363fdc2148ff8a89b08b4a21c62f2885512e32494498d7219baa23c73706355116086831aa8871f248c28316a883021c0409146a87f0db43544e27851e389aa1ec3150c5150ee884868ea873143423854378f8a1fb488254358a761ab2a19c5dd0d1d508e2819422a84f509c18c543186120c62a0ec3690102020ca0e542f8612509c18b47fb8c560dec3fd542d8e72484aa15c7ed28531cdc90954278e7e1fdc8cb54258c72507aa10c6392841508e04380830a5e13faa10c67b283f18ac9a1541d8a1608140d7541b8b6615faa0cc1110632502ca0a54178222505625684bca32719148c954138e7a1e6425e54118e7a1e648dc540f897a503618c940b8e7e1e6aa04c1fd0669501e040808505611fa611887e8a80b003400e8236a8071f2c36785fea803) (ReplayFast.packedGroup 6 0x42d477a8f1b098e3af42524ef5a16a10ac83082f50642017402d857b293a3af42638ef904aa3bd275ec3ef1206133c49a89591d7a195a85ad06100b20bd419080c1015e016c73a84c7094a15940b38fb51081418602c805d20c242d46e0506180be423a1dcc01b0016531217ac2f50a160bd41dc80c1015e143424f4cd981ea54421dcc05f21aa431c02e95210852549a17ac05907720bd4a6f8ddc90cf096483042f587720c8402d82f519b252748dd84290856548ca56832107720bd466c949d237610a42159523294e0c848dd83b905ea3364a4e84290856548c43382591d55219e263850f018202bc86984a110ce15caa91c50f018202bc02e805b1d3e3c04809902921a6131ca9151bb80be017480c83b900be46ec831552390ce12828ddc25905e93efe32891bb0631336617a83b900ba3ffc66bc259209d0bd602c8dc3293a3efc1dc83210a1e017c02d805921a636d46eb8d6d08fe071c263952300b216cc4108cd700ba368c66c805b1ada017c6eb804f0d0e0eec2b486670d6623ec6c3895912ba0bd41ce812b0fb9548e02c805d1b460ee4a8bcdb504b6379a433c57b08d20acc43386870b66199c35d86b312b223ec4ae91032756486a869c683033a15ba1ddc6bb0d0e0eec2b74fbf80b235621dcc3211f7e434c84f83b92981434e341850f018202fc05784a50ade0ef497a4fbf864201647df8dc3213e0304057805f094a424484f805b00b23c5c263856902de545c42050c7864a54827dfc68707825302762d0c7085a4372747c4290856434a192c42b21d50c86762832506423a3c7df84292a76548c05f80af0d0e0dac1b48300aa7302fca9c9086aa774ae4868855121953efe19283211d1e10a402e8fbf202615ce12c85729f7f0c941908e8f085601747df9029294f09648384fbf864a0c8402e8fbf1fe215eca534fbf864a0c8402e953b0af6097c7df553b84b20c82a6fc05d29bd3a3e1928e8f00be4352747c3250642017c02e90191d1e097486e5533854a1f8a747c321064a017c762953300ba406484885512a4602fc7478259263a54e6a8f86869d1f0c9402f832100ba3a3c80c553785da241aa9ac2df04b23ef27e3c2551f8d54ce02f90daaa47548ca98c6bb017e527c2ac94c120d1527ea4f90e8aa47017412c90270ab2407a190c3250642548602c8ddca573006c005850908050c8619280590642370a6d6cdad0516219a190cec506420c9487192b90ab2154434380591b2a01746d180bf2a3e094c6da551f87724bd2a8dc2531b614ae600c87e306d614f2866c6470cd9417e47d82ed10cd0c96762832100b20c9482f85551c8a371284dc0bf015e0bfa82fc32500b20c847228dc0864b3b14190832508520fbc02f909b0aaa417a84dc05f002e002c7f09514864b3b14190805f00ba0c942aa909b02ba421484790b59ffa10ac859d0a30af63b5284dc90306410c96192890302ba055c7cc505f9c8a424a192c05f002e002c19290931fc3057408e43259fba10ac7f0855f0ac60c9281bd0b325fe417a192c325211239160ae8902864b034c02e805b009e006c0058403089a117423489030d0e05740c98f5f20023c6484d8e4501ea06fc1924fe180ba433481090ef0af609547f04fdd802e002c09b811c9d8b541c7624ed584aa3f4a762c059206e3b1406080af08563b54a8f80c1015e01742bd84a52a46407a76ac429018202bc25290ca9d8b0304057805f2a0e548275fc32321693a3e2bd82551fb90c86190805f1d1e3b0275ec7ed0f261302748c01b0016100a747c05f06423b14a4e85551d850c8606080af064210ac7478ed31d9a4ae476a4e8f8642546c190842900ba3afc7488e9d1d1e3aea748c5551d7a01742bd8e909d7f01747508ebf0af6095474944d9818202bc250432588f25442190c0591ab654cc190814309b23562190c0592a62356210ec21d04361882095c593058e47d48f9841b000e0f7c1ee812b064a0c8432886210fd554ce02c8d4f2a66352c0b18d58aa6701646ad805b03be05a4a8395318aaa355aa97c4a51aad54b639d872304d154ae2138dd0a06f03040579036a99f533c6d3552986d20ce2a93d01f219654962bd952384aa3f7aa90c4a521a9547e25290eaaa3b1cdc18e5505817a02bca82551b8852527475d805d1d3a3a3e2bd82551d1d5466848842b2151545e78b813d1f2d5456847951388524212a57d4a9295d544603c802b011a1b8c36f86ff0f0208fc092550f80be016c775813b1d055436319868caa17110c2e65509813611d2365c6cb0835541e0a184d0aa0b058c106550387b610daa80c0bd002e36a48e154ff895a12ec3c887a72406139494881e906e20cfaa7ec7ed0e6e0c5aa7dc0bd015e04dc1068fb4a9f30234969d2d3022d45ce3239172a9ef0d94a6654f5895646daa79c1fd02cd3ed602d80591f6953c61b494bca9df170c6ec54ed826e134a748ce9f04aa3a42a75c111098153a61788ff08e030c2438054e385e20e92990c3d526413ef602f805d00b236747ddcfbb04be3fb21bac05d00b236847de825f1fdd050e0a1837529c5539e12982551b6953962ff91d10fbd52e66d194b91f7d538e06080bf015e017402c8303094a53866ee94dfa03e537612c9068a98f030405e854086eb050c02e8375293a407aa5cc25f1fe143d649d824311650dd60a180c1015e)))) (q (q (ReplayFast.packedGroup 6 0x1746a8931d1aa7096480c4d518aca54126a6d0c5085a435a438c3bf2981219e0ce812b00be01744338f931ef621c47c48d4d21360a9c6a84d4d80be01747bd802d1c2203346a686e301160a1c6a38d5184aa3dc26a6c05f00b63bac078805d1ef60434a8786ff262a3e7497f8fa290e30674433805d00be09647bd486790e235340ce805f00ba219a6a6c871033a04ac02f805d00b6423c80b8f2b01e253041cd83ad1d7e48c2433c867202d352e282847090e3030405f80bd015e017c02d8871037206dc0dd81bd1e263b7478e8f2f1a9636fc1d3834b072a14bc2524d4b90e206e402d805f037a3cbc29e949c90e3030405788710949336637f80f10ff208ec3614925aa6a017c6a54871833a04ac086800b10e2249466c93db017e02bc02f800b003225cc17f82371a99336602f805d19b20aa480c4cd9821a030405782590552128405f80af00be25cc23482ff26390aa62af82a8924b04ac0869323033a04ac069802d0e2e1b8406080af124a33626a6d5351a973f1c7de4d4780164ac269ec0bf015e345685a82fa99b31a1402f80bf00ba38fc70e82591ce638d2438c545033a04ac09f80d303d51bd603e82190d81158e01883b9819e0232190c6f90e19067602c805f033a3752180c6b7222106760ce805f00b253ba0cec05900be06746eb85b300b2017c6de84310efa1fcc32b805900be19ac2b180af01821284284805b1ad201746ce88c70646372c97f8db10d0e02fc05e83a7071e54dc1b18870833b016402f949d1ba904ae06080af0256129468a80591b820ee468a819d03810bd602c8d848383017c02c8dd52a5637820cec1c105ea0574944812b9a2a0ee417a832100be01646a6812b0602142c37a8d83033a354a37ac50b00b21bd46a8819d1b011bd602c86f50aca39146a546f587aa11fc2a280c1017e016402781c103c636140e384c7033635048988db30dea1c443ac841b0a56161c2c986890bee378a37ac0790572034437a43018256345417a80591afe15946e0412b9a9a151468a83b905ea0c8402f8059037a04ac6a78dbd1b760f546e0855f0602336469e81a50551336637480c1015e033c01a892589421134046430180b2017c6de805b1ace131c23f80c1017e1c443ac841b0a56161c2c986890bee3722095cd1505ea017c02c812b1c8a354a154c5630d0d04ae285832105ea0ee468a82a90d0e158c0f184c70255078e02d80591ad504ae1dc8d1505ea0c846a682a90d0e158c0e086b30d7619a423f81bd12ba256447d86770c66465c2df87f30d9e2494095913a838301646ab412b8c5619dc47d8821017e02bc02c804f02ba21040f1812b2a1206443ee830120be07046b949258b7e18ac410832108fe06f468a82f5009e3364492815d0bae21042ff81e302550aa602d80591a8e0aa46a48d7102ba19aca944d4780b2109c7228d508553131c05f80590032160c1548e771aba351ca99836b06ca36dc1428dac9cef1a1400580190cd608dca3583308553002c00c82a9046d39ce85a92f49a9b345417a805d00b2366c7228d4c9a2b0bd402f805d1a2a39cc7fc8e451d3539ce68a82f51ce639dc2af85631d1a1a1c005801906d608dc7e84e8d8abe02fc02f8e451d2a42d47464e95a5ea3a3612c8ea69cef5274739cd1505ea017c8478e451d8106760ce93089aab0a3c0474d178aca527268ac0691a29201615c88049a2b3554215842906420ee417a80c1015e017c7398e772a2a129402e8ff71a2e345426381c708fe013c2b288411f22133c069882104b2256409586572756181273bc2f5077210a46aa805d1d1a057474c8e770a12434c12c8ea49d1b0c8417a83b9085210ac6aa8e731cf7131c4204e77a93a3aea739c0c1015e016c7888f251cee3ca4335815d10a2129432b85090ac61fb439b882b242a4d8c4184d5588520ee419080c1015e016c6aa80691082131c2508f249aab0bd41dc84291aaa05741dc80c1015e017c25095149aab030405784a11d750ee600d800b0772100a66cc0c1015e01642508d5687730ee417a801700163f841908cd907720bd405f80af00ba3a742848e731cf635542158ecd1d46159412c8ead216a25cc1804d55889a11fc02e8059009e355c6a68d5d08ba16346aa880307b61dc4745c773087139ee1908cd905ea0ee474e8e73098e0fbc2d9866b1cf610cc3be87f30cae256273dc3b91d3a1424869857b1cf6017412c825f1d1539ee02e8e9504aa3a32739c509017e016c73d85630d0e3bd4a8f8e729deb016c02c8d4900ba09647384e9d87723bd4a4e8e9d1d521434869d4c1216b0f049784e9d80ba096474e4ef580b20304057952e99b3017c66c8ef51d814236335816309ad41861d694c09deb0ee472282f49d071b4432b4deb8bbe0ddc9e54cd987720bd4190949d1c8a017c2b2801b00163a0c66c84029b7f02f400b83652385336602c805f1aa6016c73c813d01a6071c2a2844d08d237ac01592da87730bd419080c1015e017c02d801b00160ee48308403089a11742348dbf1d623c4c8468e3f038e11ec66c84a49d7b1cfc18e4cd980b2017c6de80cd00ba3fe402d8f13009e15942b194b30d0e064c66c8f5a9b7f418400d800b080611741dc805905ea0c84287805b1d7a353c6b38dbf098e52742b18687032635d427f84e112913af6190906105ea0304057805b0856) (ReplayFast.packedGroup 6 0x58c17a80d7037204dc07881c1262a1bfc94c41c180b20704335816305ea06e4a95813701e2013c0f4855900b2373466a807b104a35e440e881b100e207a2adc059042a14ac1788db28ab31c6438a86ff0f02154620581268a5708541dd823902c604dc0958059042e0bd40dc909b2982160c143839b054e350401884df819e4b621bac05d00b2368210bc0c1017e02bc6a94215842a0dd40ce842b08520eec11c816300ba085c7c18f790af63db466c825f1ee9085e1ba83bb0472030405f80af042e4bd4252855f2169085e10a83bb0472067410b816304b210ac7c682550af63dba10bc215033a10a41dd823902c609647c3421586ea0674215842902560eec11c80c1015e085412c84a50372034c016813701e2006c00585450aaa137c10b8403089a4b6c2958867262a393c97f8e3a8a57034c05f80af0dfe1c640f7825507360c0c71e857b1c29085e0dc80f1042d137e2a281b901a636ec10bd1d910ce4c5481b42158372034c1ba819d085610a4095802d026e0eec078805d293a15542678215042e219c6dd9014842f151406991d8842b0eec2aa8545037204ac078819d00ba085480a91d910cd08561dd85550a8a06e409580f1033a0174027801b0016100c226845d0a5615442bd92db19ba336c70f8e231c2611e41ed84c710ce256437e87030cae1dcc36087110fda10dc10b82151006137c31a87e48aa303c4712902d07724ca4433452b80f201fc70f4375833a10ac214812b077608e40b1805d0aa2156c2b0852b0ab2408c80890d30af60dd22acc2590ab209542b9455984b210ac2ac906d054e34f22acc4290af6434c12c905a8a5710a421585590a5639442bd8e688a5710ac214805d0dea14ac81146f580f2034c016804f0016006437a86fd0dc24a4c04546f58372034c01680f10ff21fc411f823b0812102c8ed4559885601742ac94b68ae7434c7e44561885210ac02e85608ab7067411c83bb0aa210ac2148163026e01742ad85619f423df47d7857b04aa3dca2adc19d08560eec09580f10ab636b42b088672a0d158600d800b08061134016805d0dfa1b841dc8e211cd209542bd8e188ab70eec11c819d085210ac86785598cd613422a8c50b085210ac2a8855b298201742ac455b80ba42d42acd06d20b63fbc2bd82551f911546215842905be017412c902306ea14ae2bd9010877704ac086805d0dea21241dd901f0a5651c4a6094dc8a5721240ce86f508520eec86592b900ba407c095813b047239ec29585750aa221c4834455180ba096480f452b84b254c21ddc84902561bd409d819d00b2043402d852b02d239ec1dd85510ab210a402e8573033a212409586f502760164086805b0a5605a473d83bb1b7614f41b4883500b2043402d81690276156c6df852f10ae15841b288308ac305cc1b5882b104e0dcc3f4455b821a06a21ddc19d085208e486892b907761d62295c849033a1bd4095813b047215842ad852b0776210426387588ae7404ca9c85728a5704ac086884928e2156c2a2819d0dea04ec078852b0eb302fc02e902704b2527a295c0bf017a01740e3847f098e219c47d87030eb222e4295868906ee0e5c87090089093030405784a5033a1bd421490cb00ba407ca9290c690331f0c2a746f582560674086805b00b2212446081690dea102c42046f590920164095810d00b623040b488191b0e01746d18239033a1bd41918dcf2a4206e402e80591b460304057804f25fe36d415c80d701561c6c2528d438a8a07aa37ac8190372016402e8da301e202fc057804f0ff21bf46e491e5019e035c6ee8d431b6a36ec6e983d500721bd46d5829f05fd372602e80591b460ae41628db520c2373a460c0591bba21240ce80c1015e129402c855b1bca131c0ff8840909301640ce812b017a02bc09b81391b0e3774460820d0ab63794263884891830814a4e42398256016411c88c11b9204ec6e14dc99182016c78b48c18256043411c8fb500b2016c6e48d671a2e23026e4c059047204ac09d810d1f6a345c6e0423980b208e46e48dc09b970c8c45c4dc9818202bc6e484a4848b00c403c80f103720ee406786e30dbe1bfc3618781048a04926e4cdc9047201642b28dc29b93016402d82391ace0674095810d02ce21046e184c70aaa37126ddc0c1015e4a3a11cc067047136b600d800b08db11b42014239833a10ac02f805d047254548598ffc9b0715ec7e94239833a10a406080bf015e017411c90871fee09648248d5385fe4bd4252855f28d508e611c8cd90af652ba66cc0c1017e02bc97a84a1094a0bfc233946a8473067421580c1015e08e484e892588ba128211cc19d085604ac02e900304b2414c12a8fd900b63c6c078805f2a3200b4027807f08f20f6c11c86fd1a2e3e6c3fc81b919b208fc8fa423980b63c6c02e9003017e02bc02786c10dea08ec11c903b23ca0a740dc81c505f63e6c1d9907e90cf071c2638126833b249402f819d10ce03040579261211d249602f9091033b219c02f8871124a418c4928d53033935ce12c901c9aa3006c005845d080524966a8819d10ce21c468b8d730af62492147c28f011536060e381249ae721c402f805d2986407412c90649aa3219c0ce805f1aa23b1468b8d4c9aa3067402f88671aa2423486a4d51a93a156c2b08d17077635426a9c05f00ba354a6a8c87100be)) (q (ReplayFast.packedGroup 6 0x3c4631f83770d1d3c260f880c89e0f1ad43534eff8cf618bc9f84efba2324cd277bc64b0b613bd6111857e9c7716d47538e3b10213bae2da946c9dd3466c3474ee58b7e1942771c22d0b05378e8cb87ed0e6e1e4c6f14ee18c3e12f276fc22d1dbb0fbc2c14edb81d2129276bd4fd0cad37c61c28df09d8b171c7524ebf8b8e15f2756d36b097d3a9e31d94d89d4b19242d34e9d95ae0ddc5584e99aa3a1fb274ac4ad28b539ee256945b0c6639ea748c4ad266a462c25d4e8f8a4632ca746c981074939ee8c486509cef209c0b74e7385f20aca6f8c6b51be10e8e95483a29ca34d1c8cc92129017202c8cb4e458f361cfca184e3fa44a441271ec401046a160a71dc7ef243538d6315862d161938962ef93ca9c43163437a4e1d8cee1f143f6921a910702a44414e198cee18cca0f4e1585e24ec2709c2cb060538462608df9a8160c726fac0a9121d37c62e586ac9bdb191c3554de3897a187c18c4ddb8cf64d626e6d2230cad372631b93429b7f142ca3c4dbb819e4c6a147c0d7051d091606782448dcf03443734db380f2521a6d6c48927b135560198d549b5710aca954d9f9d1e3b126c5c50528c51e2e0ff878a8833120420c4d7d81ea4d326bdc031011513ae25884ea900300ac4004d418a0e3502114c229049935e60b083b89ad71434a844d6585a244c26b0c3770fa5357e0ee92a48ff3014c3fc4d5386c245a2388c1d70e21354635890cc9a8f00eca3d4d458d62463a6a1c2d3222d35060c284fe9a7f061469ec4fd0c4e0d7269dc07b00fa4d1a69cc4971a6f0b5c0644d1789264afa68ac6770f95337633b867912dd336e317867b0f953366312835699ab0b7c1e646d18da2441a631c20528cd23062e385a90b4e0b6424992bf23a6160244bc1df05be0f42166c3850d510016166824e8007000c0008005263d21c6110824c9093181c9d58656904f04cc96f817090371acc35548078f2612f2402ce811b85200e07580e70ad91fa62e085b918c50c961928ddc8eb3038c1814325864a4352388c10929091c0e0a792a28deb18cc8e7868c8cc70e641cb836106b915ce2ce94908ab7042427c91c288d7075486443bb9f7609647e343b981c201d211cc4410b99085e0ec839683c709f415541c98bbe1a3c40887450f9a0c9c30e8596838307f41b486b5079505e692b8178833b038c03a412b80ea01cc05a801322b502a602d812b00ba02a40ce81c11e023cd42148f2719b252b20e0c05b00b235b2095c05b00b202a411c819d039204ac0e08d5f1a2e35aa0e0c0c1015e006c005855b0a1a1bd2095c1c900b602a411c819d025601741dd802d085210ac2b9846b0382527433141c1889a016c02e804f0d021414a8081c108ce117c77d8df51db63c8c10b807908f2201478341c1889a017402d81e31dfe3ce46fc8edf08c615ec03c83b901e63ccc0e08ef688d715cc37a8dad08d6078a37ac0c1015e129402d805d0cc73bfc86982591e1115ce06080af0036002c2adc49f0806078a26cc50d03650eee02c80a900b60724a4e8d6a842b1b7c3b38438839302a411c819d025608541dd82a90aaa159405f80bd00b613640e481b7037606f4770855b1e41072602d80bf017a3bc40e181c91dae3ba42adc34b074e0e3a26cc56500b6017426c8ee3042e096477244d98852017402d84d90ab63bec10b82591e0d156e02d805d1b7637b410b82591be1136609f80d3005a151496d844d09b10eee10a82a90abe0dac02c80a900b601746b18239017e02bc6a38d6104a634546b2421580b602a402c8d6b033a02a40f1805b00ba10ac79c8eff0af6095477b41e380b6078c2148f2481530eec11c8215015114ae25684ba815302a41dd8239033a04ac2ad852b027615cc277866309ad15ce02e80590ae61bd42c68da11a2e35ea37ac93b0222225a2b9c0591bc2345c6c545618f7a153a2adc12b027214ae05483bb04720674295866309de52c2295c0a909ae0eea17ac68d2216465a122c03125b5085633580a909ad070636f83db27a902a6095819d077608e410a82450382058c09b805d00b2013c00d800b0a560bd46d08d850152113420142f58a560fbc0b181371d22113410b82f48ab34d742a742f5806201e4078805d00b2013c17a8d7b1b32367c0dc80cf077211e41ed94f90dc61b7c37286f90dfe1b0c38487670f021c6c08a8867061a10dc15b94fe85eb022402c804f015235f49e782b905ea071c6c485552a0d0bd6027803100f203c417a86e1011902a6018807901e206e406780a9077114ae0b1813701e2030405e805d00b2013c2958dbb1d2234fc69b8d39089a01fc23c83db0372085c69d80d70572154417a84c70ee6351421b8555261914ae0b180591b0a35046d6852b21a636ca295c1b900b2376c23c807f00ba368409b80f1009e035c15c85510ab2131c6a19506848b070400d800b0806070411c846321a614aa054c6e30dc21bfc17a812701521024122452b838211946a8821500b214ac03c8d408a5707041dd8d51042a08e40b180591b0a0704232844d1aa2085402c8d410372085409b812b01e2067402e8059009e033c2b186e105ea368415c8db2838314ac0e045518372035c375452b801600641b582370b0507061dd81c1018202bc1bac2a909490bd637e85510dd907060ce821500b214ac6d983bb047204ac2ad83750572) (q (ReplayFast.packedGroup 6 0x17221c0c3810705531eaea836b030a141c69e835b22be531c8a555dd8be20e1406495db82fa0d6aaecc50b28d5575e043836b22c60d5c0be81850702032400d844b1b520ed4a2b55d586d6024417c82aeaba72dec6548c1306ee326c65495af192957460c28500ab9f02cc0588396ab9b0b3c1cb55cb86ee0e7aae4c4ad0956305aae3d0571b9e096480455b98c7a56e434651af896246ba9c8c63d0a4612c49c8868c88b71adc267845aab8b0d941c6817d06b1570e267832ea52712b494955c18936126406455bf84623e826e4c62b1b9156f60c28358ab7718f40908d612b731e94265480b8c66202aa9ec50f2a793b9e0f281211dcd56de31b863916fd56d6184863f0f9d56ce28a93ef24321f4aa1dc7670dbd479631c91e4a39f473c3e4429584de0a528d7c645235d502ea0584bea35f04848d784e48fab50ec3ea55b186da56ba3dac0ab0f6a14a2ad7c63d0962148c9c8919cab5b026426c55ab865e45ca791c3091e4556a63168808ab4f05cc0d64ee182221f248a987951dc13c2e09d8f0aab4b18f431f8a40a50b145494255a39ac2466e8cd90c4ab4318f431f8ab6ab3f145428c8a06ab3b5604303559b85da440cac0839eab330bb49db87c506da1f5c9ae8d449033079440c55978486408aacac0e10365564e8d58981063156461218596ab1f1ac46a284971bd94b3600892cca35f46bc265558d891e14eaa61c1852985562e8c293ceab13191c9c1558784863fc2988c1ad262206baac2c3092831560e2be804d046d442e8cb910b0d1d56063678760aaff031424f5435818e0b5ca1a557d83ca2662a1ac6b5286955ee0828130a94352842a3557980d23772abbc64b0d5155d61788a5caae746bc87f55118bb216d42ef9510aae34ce43ec85fea7574eac303556f82721522ab6c86f09c555ae1748600aad31704424c2e91091559e1769400a7fb0bb49fe5393a72645baab2c3f52ac74684295556183fa05aaaafc66d065a134aaaec5191d4d556e2878142aab30db47bc5557aa56555602381b0aaa712c4288917eaaa30fd4869554fa96241061ae904106b1553631d8c4eaa97008401284b8a19b044486655378c5e54da9b0c16326c1511ea23880eaa93165caa3c7b70fa90bae17582e1015555161738600aa870b9ca6a5541816a1502a9fc3f522dd54f62ee86a68ed30c248a946bf8d7e1da41fe553b8a1e1aaaa9cc50f0d4d54de18487c9230a4fc2a9ac1e5074954ce1fa84bb08aa54c63c68796aa5f45d48cb5119a2324ee2a95c1ad0362036c04e552980220094201552787ea3a429afc61121a54d0e9af873f062e18643099342a7df12b49f7552599120fd463055238b9215f2a90c3ff0b05547e2ec8652aa3318e431a8b78aa2b18fc347551185d25032a87c2e90529072631f81c8aa130c2431c8326aa0f0b9c1cf55058d6a0cc2a80c0a9107100560418015296d53fea5883568b57456c2d554fd81d246fa66bcfff19ae370aa7cc63325b553be921851110dd537e2478491218d537631c8637156d5366a6c8b210a222c62a6cc5190a2a2c42a62cafb0a222be2a61c365290e0d64a60c1cf035937363158dcca96f0d641ad8085296152ce041808506b552c61888313004d52be04180810361529e31c86371691454e31791529fc33f84a3c549f870a0f2aa43c1ad0362036c106535f8fee4d7aa42c2f116a151ee23980df09494e0e35893828e3f045c38f81eaa8f31ad41c286aaa8e30c44314546d8a2221bc87f46738b8e19caa31c2010799516e1838316a827534c347540f8a465432a06d3b524354fc61188316a7cf16b42d493db892a456a9ecd0150b054f568a882369f1b12c47c653cf84624312911c67924454f2e3e2875d07494d9623f9320a6bb1774300535986da448a9a6c6b10c8e37b41a88628a35f1e843d550c78d62431a6f8c3611be21ad48d7533f8e561fb274cce990cad4c7e1bb8690a6372e346128377198d4c26291851519694bc61849426a5bf3ff412c8dc0a06f18cc81b52db8c6a18dc65c46538c56194a96cc4a7232d4ae60869430a563453c2d552a98c5e426a952c37722454a661bb8700a52712c464a51bf8a1a46fa947c62d0f894a260cc82b0a4af044425e524b82223e728ddc73f237548c63169118a44712b486951e586121f9499f51cfa30a46ee3098316a35f0e1466c51998a321a328c7c189071a13f431186aaa317090c2cc51898486103c7f651698f8614642a35117845a15fa888c4ab282650c2870c4f90c51434e31693e6a1a318b486887fe9f433e8488250d18f32526a866d40d293543268828abca18f191c35350c586120c5a69fc50706ca34fa85ac3eb0c513af675e867ea1670d8422b509d81d60bea84dd3650cfd423605488aca0c30c2480a505f85be0aaa6f1d40f1bc540de31b8c1ea02b08b418b4fef896e062c27e4fe18c4a354a7e8c73d0e7e1e6433f8617097d3f2631793429f8f14648d74cd999b21aaa7decb7506ee32727ddc33102cd3e8618494fc9f3b3a648cb4f8d8a46138a7c4c0c5072d3e1e308919c9efb0d9c22b4f798d6237b27bac0a9123d3dce054891c91df02a44774f718c5618bc44d4f6f85aa3db60ea83949e6705cc9a34f2b8046004c08e4f29a81612ea793c02123853c96184831a9e47044418c4f21a496465a32ac1110ca93c7639b861f062d) (ReplayFast.packedGroup 6 0x8b411982350662139c2be83e3089633cc3928b6b0bda478413a8d3d207143e61b787009a7b18bc2e0903b1a7a1c041b7837717d934f65cd8b6f1a7a2cfa81dc62f180e30cc5d585d70cee50b281cce350b822b4c5728b01165a34f633d83730bae448a13ac287200640ec83f905304320b1415387591c8e09d46e34cf38922021c31184b7004e02fc27785f696d70dac16f82af0122174c248801b0a164c143438233046a139c2be83e308960cc439285ed23c244cc5b58caf84b609946cd4b6ba00609646e34805955e0dec56144e78922021c2738449100a188c25b802700ba017c05f80a90bee3dcc48f88ad11a20dec88748058892142c24880870e4a17b42cd8629062a525c00b81f48e4b142c24880870bee02fc013818309fa157432694970c51139e248844b00460fac18a86290b36193213bd0331fd6411c7a9833d15a2090c55641ed8bae507a00dc36b04fa173c657801b030a141c69e8d5f06b5006e0f6827d0b9e174c248872508960fac1f1857d0b66160c116801b004a09dc6578087086a17741b58287100a17c42f495db2bbe47840588091060e189415782df0eb24f5c073931b0d0240e46798307045a0f8c21a85dd06d62dac30287d70fb21cdc3d4872109ce43fc0d4810d06362c5487c8ab6a347488487c4b6b8cf20c1c8d1934d16d6321487c9221062d4d3631785d72801468e5918aef16122aec9c88afc99e716cc1f583e3285e468c3358cf30c0a1f5c3ef87370f86151c287934d288a06a2679cab919e62c728d1d383026e468aa17ccbd18aa2e2464b8c7d2723090c1fa9010a3474e44a178b69234631faa17d0cb1bba39941fa8800a7232dd48d18c98a0730c1c2d9822d066240e49c881a9021a4a4ca17831b0e761cf43918799097a2dec87c8ca4a85f2c5ca368b24a7230d4429d8cd8a63716cc1168687035e06cc3588173021a0cc481c931b06361cec39a87230f4e13a42588b8521f232da98dcb1729de2c9281ccb8d198633ce1218ffc900b07b413e85cf0ba61244392844b07c615f42c1801b04ee44b4657808719e640e475f84d1100940e61b585f7257602ccaeb835a900b16cc11685dd06d60cc498d8679285e40e415782d10eb244bc18185870162032c07395cf0a7e0d6c0ca8804a0730dac048819906b6452c98490a699e707b4657827d0b9e174c248872508960f8c2be858300260dac34386bd1d7e199433388710bee44bc0598567a266335a0f6c27d0b9e174c248872508960f8c2be85b30b06006c13b8caf010e10d42ee836b0a164c1434386b303da0a9c16881f5035e05cc116931b0cf250bc9c895e12ba6549c62841ed995e1c9413b827d0ba6173c248844b07c6160c2be836b0a164c143439039060e1acc116801b010e0a1c157809103da0aa42b3931b0cf20cc42d985dd285e413428585dd290a209c31f8cf3019205f41ad81ad06da0434a23868e99e7177416e835b02e633caa17cca9191e30cc31685d726cb0bc4a00531ba636309458f8b8d05e21c020f6c33103d933ce9c882f11839209e1788ae48e4b32bc13e85d3010e173c1b5809b0a1a38f4a2b844105620b441198303015e039c0138181035d09de657827d0b9e174c2488087086a17741b5844b00360f8c2c1857d045a16cc679850b0d0e1acc81c830704ee0b7c15382d103ea4c8c0d7810d02e6195c3f687370f520c6c413872509d61f7456e8377156d1c9658c84b109d109de13e85cf195e174c248844b07c615f41b58cf30a161a1c81c83070d66160c3278331045a006c0438435050e0abc04881ed0ace09f41b5872504ed40e61b5916306ae05f490047258b66195c3f687930e6e142c2ee903906b606b41b6810d0fba0c6c3928b03221a2bd281cc5b30cae1fb43d4817302fa4cd406485ed29f21c942758b05285e2dca392ced7161d09de2d985dd04fa0dac39280c902fa458c1ad830706da1f7413b47258b660b741ab830726ca175c70c82779dae2c820f6c5452bba0d6c0be80c9056a0cec827903903da09dc3928714abbb0b748a581f5094215b20f6c35b20f6063c7cb839d01ae06ec0f64cf384fa174c2e7849108960f8c2c18caf0afa16cc11683eb0026006c21a85dd06d6577404882af05be33cc2f486570fda1fcc39b87230d9e577c18386010bae0c5c55990f915fd577e1ab940d8d4218a2273c17306a2139c2878cd899e70dac04882af05be16cc2ee95cf06ae0d6c1838173104e18143eb87d90f521fbc67984e8904f209c2eb93659dae2bea413c62b281a4d0c5904805904e20148489087214e4d946e155dd995e09f42e785d30922021c1b595dd2bb717c4064838d2bb5577632783310b6617741b586bd26fa575c1ad836d05ba0e5c10b8303039e0abc89981a709a21f740b4880513963e844da55d786d605f40cc80c9298f0b441574caf84fa173c2e980872bb2531caeb95d904fa174c2e784912baa0dac04384350bba577c225801b07c657741c0857d06b616cc0b9817d01920bdc157808903323df4657929309d21eb43c688232bc331e49c88c8e995f32fc6578c81198e146431e85d722f1575eaec827d0ba6173c24895d52bae1894043836b0136143471e945708820ac48af94b1225e13bc2bd84a508e9577e13e85d30b9e1244043844b00360f8c2be827d06d657541c0835b02fa03242f683838c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x16c02c8cd0a1eb25fc441863121ea465c3f587412cee0c24121832aacef18c48cb87eb0f3a133420788ac99a3334412a8316a1eb192c02f805d00b612ac26190f51df959ce1878326acd712ac2644e218b2638828cec05b06463c624bfd6732cd64674463864b12fe017c02e824309a24062a79c05b00b23dee08694f29d37017c02c805d1b3a05740b18e9b1ef659d6089920781a607a4903806aace759ac4ac919d0c9625fc207891ca33b59ac4ac8915018202f42a089892cc2134402e805b204e3cec8ce9671a2d22052b37c9152cc2030405e8541127e005c0058851023a13540888ed0a33b18c48ce8323118d59ae48a966b028559b621490ce92db24544b685190a2a2522b35c6472cd302a4b31566790ae1464420566584864062b31c9110a32247ab30c9890a322562b2fc8b90a32232ab2ecf11266245c2b2dc05f00ba59667fc8e7f898e40026a4ce7100b6016473f825d1a914fae9f58650acaf0c3c1b78326acab08b413782aaaca74dbc3f6535386c64d4a4b8c05f00ba25c248ac0a912290a3e018828eaca304e4b28549f8d6a527a73dc09b1cf5574628395d098c71aec63141e386c6078a6aac0d11aa91e2e35b878a9af7033c6bd4ded8d6237b2887c507221d2f8633b8be091831924460565183723bbab27c03f23653a367469214ac9b0be417b80c8ac771acc281963aac97012c97e4ded8c8e1a9c16e8decac9345b49eb45f58c9617d435453aba756465ab23c62d234959166a382acac87012c2015641841658f2912d2250ca158fe1e493c785a24f1ab1ec389070e0322b1dc52f0ae1527e1b0949eac733ad46e1813b1e2d58de28a87d29ce7024473955f18b9e350c2d84dd3ac060bfa6cfcd9f1ba657c46f356359cba4bec237563388f61384a81401586ca02dc05c8397002958c606c809cac5f44fc0d9562d8e161b62b15c369040a4c8ab14c4ad097d26de1b989b6ac4f07741ca5625a6ce073c0ea81aeac4708cc2bf56218396470ab0fc1b3035e03ec39455f5abea30cab0ec1cf0351586e7fa82551b71406e0138181296d3ba628c91f09d030dcc77492129a9f3a046bf901b1a9d586633d8ad497c319e433d8be0ac2f08dc4bc561584de4b2ab09c1cf2bc60832a99c231163d46b634181b29f8754cc22a86172359389e8198e271f853c9e7938284ac23173422e94609d0f021c743560f83ba0d62b06c37706e628dab05c3730681582698584feac0f0dbc560510f8306443ab02c54109fd580e16582d10b9d58060598284aaff02c4abf55e18afe5784ac1c04d0af908961129582abff074c080812eabfb07548e1532f80424cba743c3e3004d38763158e1c9b0f361c7438d59027a39f2afdc243193d3bbe07881269b0f361c6b6813f1ddd361e09c813b1b0d38d63178e34abf30b6412555f7831e06440b8410b82f606b40e6810aa73b18fc9ce55f597da0dbc5cd4fb19f6243041ce906eabe741341ce9078abe3109c6eb55efa0f6429c34590aaabdb05fc27e55dd8c464f9a9c8d3912bb957ae1b98b30abd32f9428c8bd8a95308c4728497992f23644a548fb8abcf08c413355e5820a18a2af1c0b301620e52af0c5d3249a15fa923c047248d50b60ed816e92f325e4a1641d183a2173a24fc489093d577e16d824aa21718cc88542f58c660bd2aeecbab06f62d42aedcfff1faa09546e155d786e64674919834292f3097c1298d9a92db25e44b6851112b9574e2588523236d567e6e3905304b2400aac0c1b3036207c48e1556d82b606a2a93cbd324262c3aa8ec09b2871525e2eb8ddb8c5e376aa42c37306ee2cdaa23c9ad0a4626aaa22c373067d50be1b789de9413567c50785231411283650a8511141950b67f594a91b5d500618a92048007015c00153d7809604725d0cba106f62d1a9c8c37706e62cfa9c1cb7d17a6440460a534d86e60cfc9198692a6631d14408531b8a164c1207ec0fd01fe18a27e3c1111f8d466e05a80c5041940ee084862892e3171c4b84f0983f63c22657ccaf1fd609746d74e7b8a1a11ca679c50709f5238e1858309167513be471851911b50faea15921a84ef466c7884275848645c20e8c2770afe08cc2be804d0ba60f8c13a8491010e0dac1f5850719e61a1c35e8e7b0a0e19242f684ef0c52009c07e9497020e06c427e81d1266139ee13a85d304ee15f42bf804d04660fac28383e319e6124404385f7017e030c01381831cf5139e17894d487d70f8c248808706d6112ca45850d28ae0b4418180af01ce009c4b980fb035d09de27382750ba612442bd82771d7e166c00d836b0d7a1a1c28685d30a0e112c011823307d650f213bc5d3092217dc11a823304ea174c2488087017e02cc06182d105b60b7413b85070892009c0c184b71cf7150427e4277a8ae128c2e984350036112c01183eb04ed1c9628a956c8acf1454ab24277a38608d411985b3062a18a431882770cbe19842b34277a8ae08b419882770e4a40ec178904c904f090c66447258ca21fb439b9213218a2cec59c8b411cf62cd213bc33104ee209c1788ae115ce2b7c73d8ada84eb174c00d84e70e4a09d296dd5810c09443e25b84fca07354743eb4dbf8bae4ec269ec5d70ca52dae328921b25b51c9604d945708860b4418180b1040636fa273c36b05620aac048927284eb006c1c8836b0a161a1c98285d30922) (ReplayFast.packedGroup 6 0x91e42089148007030405e8541122a000c12382c490832144b338142858b016c02c816d2c72599c85342478006030405e8541122a017c02e805b1eea19dc420862b0c664ddc3f591090c36146434890e321b6409c79d8ed111ca0b142628e2101e2071409d8125043a091a420cf750006030405e85410426016c02c8877111a256449a887f1082044473e887b1b0d21fe05f80bd015e017402c891b06060e5c41695c690f702f4057805d1082083408883af1d72372c74f4877922a017c02e805b00b2013c28c814321c6436c8138f3b1da234cc412802d027603c4428816903be24fc1eac4c50c7a146433b85490f7a1eec3c99109043a45bc34883d5258a4c52426c5d728b1000e001895d113e043410980170016251408e91b90f361e6439f87f512ba030405e8541017e48544758365220e26240a1891b12da0e5c9c78801830a08fe31383588007030405e8541122a017400b800b0032047409b80030a32438c81380a904b209548378fe5046e0a1c15388011cd5000e00b800b023a24540868213111a24d4426851f0a3a378cb30891b026e02fc05e805f00ba016443b8155015222e41cb882d1f3e42dc8048dcf047e034c0014877817e02f41cb882d20f521360a18de312b121168ce90008427084c4bf45178c4a188c0c2938f06ca4d021efc989017e02f402e88c7072e402a18dc05f00b642442638f1684270f7c109887f0c6223ec4548fa1045a465c3f6879327ea23d2109c31b122a18c443b91970fda1cdc3c982130a2222e4862822d126a0dc676e852a8427084c18d891510ee0dc428b8631232e1fdc3b287ed0e6e193c1ef88bd06124314a13822d021a0cc402e805b00b2059c0ef83a50f730b7c4bc4517908a144442043718c6224548cb87f70eca193c1ef80bd015e017402c813703ca08341d283331afe09647bb42138a0e18c448a8877232e1fb43a5831b0a1e188c27e817310f606f40f3821306e222441b786c686e30f7c18d88770c46143c27e817310f606f448a81e503ce084c32780bf017a0dc4199938f071e20c41b7884c86e3245418d88770c620f7c311850f09fa05cc43d81bd03ce084c1849427021a077c327805b00b23eea109c9150c46143c31891970fda1d2c3dc87370c56013c45c85170a3222249c788a51166254c33d830b0d8e484c1b893470956043c08991f504261f942bb86c291234e3c46d48899196192c462487b8c62465c3fb876529c521de18d850f122a188c43b91050fda1d2c4468511112222241b7938f10f52526312862309fa1a141ac4889a71e141c43d84fd061e51ca426c05f00b63c3c26390768a9b1fd43e181e70a9912ce07884b309950c6e48a8631232e1fd43e1894d0fda1e4c18d83df109a2224327805b00b225248dc484d922a18c44a683df0636465c3fa87c312a60434327805b00b221324a9d1970fda1e4c8dc9427061222ca4a6c91506360f7c31891970fea1f0c327805b00b2223445c8309284e2526086884d8a92077c7dd482d91f60ddc45c431b87be20b418d8689015e02f4106864f0182016c02c8541066620d678c894d1b8920b618d83df106a202c1bb882c8637193c1ef831b06662134a7d8840909b0c6c318810d111a4bc445c431b92920f7c05780bd041a193c48a80c106660c6c485854110ae07947cc431b8c62245432783df232e1fac3a08333015e02f4106862500be192c18d882b106a2134416895306121a7c3519427021a2594418836f2cae42042c9907692cb141ca61431b8c9618c432791970fd61d043f687370666189402d80591f6a04344b28953242a1a8c18d88a51d370614668c36506b10c6e184812106360cac12a8d6692cb016c43f8ee710ed25261ef80af017a083448a864f0c62030402d853b1292192c199895310ee3c64090882a92a718ac02f805d00b601646918f19212640046e28f99098a04f4426882d0b2247924a4c90b10ae465c0f284a6927710d42e648e580ba016c81383231e7519563a586c68c3702a448844ef88864cb220bc6b529e10f7e4bf891507be18c4a9743df910624544bf841709de19541ef86310c96465c3f687930e6e1444287861b12ca334447292131276207e11693f48c3702a426385110caa1ad40e3850f0c36243a3bacdf109f5186e30d87748f7334ec9c7881e8eeb53c445e461b815204dc1cd805f00ba186c1218e9b2031186e121965a87bf04dc35a864b0c6222e418491970fda1fcc3f587930f721d041ef893481ef03dc07884bc87bf02a445c8953038e143c81785bb064e0db435685dd0b32165c23f861b07be12f420a87751ddd195635a8369297a195445c85111179195635a863106d252f487a88411292195449a50f58a22048442246c786160d02277c417038e220c48a897f0c6225b4b3b895d21ea13bc18596792cce1b1ca135679861613743188137232e509c3f680f11dde1d2c37e870b02ee1f9c45c5677922a14644bf8883220e1fb439b879321ea23ac909822d128a4fd676e916ea1eb25b42878cd18c464e3a20bc915082e59a23b8c05b00b213544a28f7b23711b1e0888934882f220c4bf86310c96105c45c8953061240bc2dd93f50655105e3258883122a25fc31586310a2e43d44628309220e1fb43f587370e820cac20b84ab1275105e668879d0152133410e862107be105c363877099a3)) (q (ReplayFast.packedGroup 6 0x28265048a0d14353c8632195909e074884af347b7870a563c7bc8d4506c21ad478145978612190c12193f10b2e1edc39a4f03ac7e527a778c5e90b9d3b9e1b79101073e09bc82f4ed186de3a2633d91229cfb089c2d84e79873e1774a1f45a78bd2169a460c5e9118139d633c87c89183351446090c69ce3125c9e34e6b8bd2431a710c4431a81372e24b848f0b9936960eb960e9b13192c2f485a89adf090cb394d6d9ada533c6cb4d6d9ada096412a8fcc9adb3f0412f8ff29ad3009400e801900220d94a7f4d63a18e49d46a24d338a2a5432691c6370a2245da671c031019e022c2ed85628e3f03c40dc871e975300ecb18433f86f60c3c19f4989a1c20d724c2c62d0c5e26a24bfc46100864eba4b6c5df0c7645e24aecc3117520dec5a749598c86090cb2b4953890e108a4a6d10106de46c24a2c9451fb2414c1299002928b251413082571fd525167e2825b1f7124fe35a963d0d5524d6a689454923715ac074856e922b16b42fb490ba24a004c8994907807e4f5247dc5d9276123d66e1813d1e2d23ae015808a91cb03d409348db8bda09fc2e748cb86d206ba463d3df050923162479488917b06e409e920691734f7c8be48b3890a1282454c02b00d5229605880c509410d061878340913f076c099489b80fa01ec6fe4891804a008ca0041258372479c092403380660232446c0e500e922261b5931a90ff26bc4d58519136921ee07284a51a8e1274242847290ef1adc2ba42d38b8e15fa113c22705a64782082c4c5049e0414983485781c6489a428d487039a06b2422c03d02392106070820c907b04cc09880b125d920c671282f129a520b61689263225d20ae2418546904b140c29784fc8bc7178c28e868c90430b6c127481f8222532a3d9d33d22dd1c2e247844a8a5314a40bb870b0f6520762ef85b50ff5202e1b687d728a51ee622484fa8ee3013474346cd8f8a152c3ae850f2ab20e82364d0fd2a6245ba32ad65326ed18862708f468b23164c2c590948a9b18fc36687d28347072c04180e923d106860d181a0898b470412644b3805a03cc06981772c5a01aa20cc08505a603221eac47907b6105218dc0f3036e05da17ac3b707561a1a162c0e50aaa127a109c6550eb903063c98778809f186c0018213211a0b1402781430d6244e428786ab0152030409088388183017402d80591ada3c0479a92ff2959013e17a83d5211a0484428888306120b1432280c1017a02bc10683330636429c29d9427009e0f7e08694f687ab423417a8121058a000c02e804f070a0cd4194cfff064641ea17ac2c500b60cd478b42c5a11a000c26a88832a02048435882130286143c355836d0c8a02a418483290e861e4ca4d890e843b504490a412386da54ea027c82b10a2013c418405f823a361a027d1070fda1cdc3c99213103e20f2001c003122a048c162889f009e441a001c123058a24548838003009f14648ba40038426000c09182c5009e193c02f885702ba058c19889450c6e0da410e88eb299a24544b6952e843b441c3f6879322de0fbc39b8ee32425017e327813709a9013e48a91070fd644243f687930c9e030405e8541009e017c1ea877080bf013c48a91070fda1e4c32780c1017a15043b8805f00ba146417a90932002177471085b11189013e48a91070fd618dc31580c1017a150402f805d00b6013c1ef965f103a232c4548d2305ea202c78c909320021534164848106f21314710821d0d910f7e48a91070fd644243f687370c6e017402d805906120f5448590c5284e08b408694fb10ae059c0ef87b91e410f5602e8519108a1a42162c123111a0b14086895d26ee1fb439b943111710b160018123111a0b141ea895d11f64ddc3fb87650152208448a805f00ba016c02c804f026e24d46f1810f02260f7c28f851d105a0e84885839f03ce0af437591f523e61b6c0358d63083235a21efd3770fd644246b088b8858b000c091895d122a0b148ba937687ab193c26a42c592ba193c06080bd0a8225b426a8633126a0f541ef93770fda1d2c162850703fa4a9a1efc4a9232e1fb43c9933d09750f5631985b30ca21fb43a5850703fa0da40d68173030a22e43f388da858b05cc45c87e71121048e30d89150246226c44f85190285048e16281230006084c48a805f00ba016c31783d50c8a0c2409083df028614644a284ab0222526c73a8ce31cf239c43c8866b0c4216442d6898487bf048c1ea8121018202f42a0891500b659849288f1887ab048c09b966f122a597c0a142c59fba048a123c63d0d9a1a42091c003018202f42a08915048e048c16281431ee2231c0ae810d127e2624259884f10ee0c8cb2d42c5acd22452091c2470006030405e8541122a0b1405481232cc6050a091c16300be017402d8059009e3dc44c49661104a226c49f83d50246241c1ef88c72b46094ca6a43df87be241a091c8770152017402c839b118e048c42083231b4a59d47504841909e044c4204877895618f402f805d00b6016426595b91ade3c0c797879f0902164c0698793264245ba420c123240e369431e832329b50f566c48e891f023e9c778802d021e0f52162c247018202f42a0891500b601640b381df058a3dc4b30893f0967262431e8825009e12ac2a487bd0f7e1e4c3d0916f2372132c264803929e612cc48383d507bd0b1648a96690285) (q (ReplayFast.packedGroup 6 0x17b42e656b98c9e0cc2092c0f1024952eea5d9414955b0ddc1b98aacac0f581c56a56b786e619dc3fe88092406184cb0556b58bbe5a22b59c62d0c5e2b6ab58ceaf1f1e04e478756af82064e22b56c4b10a461322348c37b0d215aae1bd87d2ad5318e43198b86ad4f465c3f9877d0b7e10ba475c1b711d559fe2ec9544ac9f03a4b3f44b3836e12ca99ec1dd2679466631e9198a8c70da4a314033819e00ca739c3691ce550d633b9434a31f030c8c753d184b24f42a81c4792a05577607596769e771aec79d51fb82b647ea454c0cd1151106602e8418801b007c00645f38d6617ca44dc079113506360e9818cab6b0164b274fc38c5a3f0a80dc36520354d0e3179342a7fb17649fe4fd18c5a3f42ab4c4b52bb950d631795b4a31f0e1ca1a40158bb255a2006c00d002914de29b918ea6c7141c9b156a59896316c28c8c54ad47453c20e84709a6f17342e984951a6d5a86315862f163d534e27b94d2a36701248d948eb819e07aa472c1bf11c90a2e14588ea924b1214492569f86a602c405995fd1e4e03ec97643b583aa4d6a1d4c3a9076a1a1a95dd2bb21a95a7694f909ead370b6412743a38cf60e8a227c4ad0ffe488c3d7844f09c55a663cb85dd0d9e5a22a6dc51929b5352e0cb8d4aad2f0dbc9ca518b8b7a462aa9ec7c50f7a500ca9e8546ad2b177ca014e718d6a39c26b7c6431add402e28c900a894f129c88356938a2a536ab48c6491d8a16b4b47d2790afd5a3631b952ead1744d424480b10a815a262eb85fea3171914207918aa72b0c3c8c949058d76142c1b4890527295a1e284929ca76b4ed432851878a16461aad3c10d2b4d5a0e31991972d061fdab42c5d91c393cee2858f3aad071d94ae556818bb21f22b3fc48b13d559f629790c6aa1f1764a87491b923612842b5567b95ae587455856798aea47240b4443f8a0a10fc1ff8472acef122c252567582be01d2b39c5e90b9959be1b28507030a54aab34c5d30b9a599e16b85f6acc71f542ff472780fa1c9ab30c0e70419597e7da9302acb7090c090832aaca70e142f48d44ac7f3ddc77c813d1b3558c61789052a70f18b49c34e719ce21aaa9aec6cf26b958b68d38326ac3b0ddc418560f8c72194ab06c3851ce251e2b02c36d0d5d57d61218feaabdb190c19347e58cf60c3c3f255eb8f9a3c82a19c6070d9e1cea307c60f2866173a770c62f1dc1579e1b98690abcb19dc86855c7837207aa259c13f0965167e2cf88208be7192c29985f30d4d39c635a83cb079239c435455c381120a2c713559fa606456aac8c6bb26ad556632586aaa55b4ab4355554d86de0dec5fe444f889e47c29bdc47b26f5010e0d780430359522e024804503612d26a428b489b23174c1588491291514c62988d90a6f3009414282d7047105de01a80cf26f205da903c15b240d54ee1a98710a47718bc89152398b82465c178923a84d317048cb923904d154c61b581acaa1b175ca0154fb8bae55429e2c087091e4f12a79ccad0a3232f2a69c1d72b1916662078598a72b1aec1b49394a60f01749834f9781d644d247ac8f51f2d5346149928da51a0c5aa67c5dd0b9d533613785cea98710d42ee85cca95b1cfc2ec867ea93f04644b9548783ba1502a39c27d0ba54f2622185d2a23319e4316911893d70b749e449b7936e27ac1bb837b139951661b483cca35b1a048d6545583aa5872a29d4530bed4f0606e829f27814f8623293e0a60f08849835427a84e51ac25254538922174aa1fd1c104954e461659390a68b168c9a28422a85f0f842b954278942142425253d3837a4f4a907c0eb241d504624485550a75500611385cea7eb02d48ad53d5829a477a9e3c69f0c51483e168920ea76f004c8ef53af8b9616a29c8c29d05fd4e260ec8134a6d7040caf2534b853a0bf29a0c1bb05761e0299ec48b0d4a15542a0531587ce4492983d20526954bfe012915aa5ef053c89352f18b3618a2976c36b012206ca962d50713024fc295dd0cb085237724aec95d17d60dbc5cc52a792ba0ddc1b98b3c949b49d451c8a4d06f629b293ad60d14960dbc52d49eb936e50bc4f549b7936e272a936d3912be9371e5a6837b174d364628395ec882b14342374127837e4564387871b024e4bdc0bb4007800e105212bc2571fb2400c12a8dc684af49b412e82571b2149b67dc82631b35489e33695c30cdd4796657959e936f26dc4dc4d8f9b1e35b28d8c4ad2712138a86dc37306ee2cea817c53f21b603226c7c165111935b66b691e5205e46c46b691e5205e363a903c0e523f547a61bb95eaa3cf2df45e9836f18292f6e5ed8b8706de307a8f2cd6d04c2098c12b8d98a363096c6c6519d8bb60a628bcc6770cf62ef28bbc63d2a9945d6071816500e9442e23184ed118943d61b98e8886bf021c042808306b60d7c34286270a01438e285929c926b24d46b050e18a2247c286dc0bb016e021c0419604a10346e4316936a8bab021c04285d4a0bf17649db4d4d8b6610ac6a6502f84ba09941318fb6a0170dec4044fdd810a020c7e0c36106b5169e32585a69f6b009401183149f4f0594a49418b804609f418993690ba6458c248818b08953e7e16e85ce9f33124495d421b887a1732094c0f102510846108821b062d3e0631c93e321893dc693683d49167118406f88b29e7708142b74f2f838a3bba506c0e70565) (ReplayFast.packedGroup 6 0x4ed41058cd49207050c41c852f0b2e19e402c86250c965b845ad8c5704a21fa42e488d58486340a41cc14300b220e4312869f1aa6534c2e648398cf220e42cb8c59028601641c283610d6a183433e86a90bba17a424b8c570b6a4ed416f91430799165e33c8059070a1854b298d4515da315c2ee8b5b0b72165c468c01b14e522b62829356910709bca67483980b20d8430dc6b52979050e02c83850d6a55640a18775015e186a3bacf790cf231642da8c568c3701641c286b51ef21ab4aac93c31fc24cec1b08cd904a20e962688d351a4a34046958cef098e0c8c5ac414380b20e1435a86ad0bba0e940a194790c460e147bc8df109f61414268849d1a59050e7bc860d0cfa19e40a143a580b20e1435a86ad0bba3de4306867d0cf202bc0a1d57118b102bea3c86230a061dd2054c5e928dd017e2688d2c80b345e433d8059173a1ad433c94f11769016633d80591589016e29786b30add016633d805f1776186402d8737062e08c433c867b176a141c8bc86b100b21a1a02dc67b00b62edc3ae87bd2de219ec8bc805f17761ac433c8bb51ef20db41cf82ed00b252f202dc67b00be016c5dd405f8cf62ec430b860d0cfa4d0c8cb805d845a1fb43c98edc80b7000c33c867b176a140c8bc852f11aa1864323967d2c9e133c4e78bb3219a2ec202cc36506d6293a027d1b50a9d0066b1081b2802f19e488d400b81ce384a001c0af00be000c1969501001602bc02f8003065a005c08e804f0032016c02c82051b0d013e00180a9015e017c196805d00b6005c005866b1072243c441861b115a047408881211a91006600c949d204e3c5a00cc0af00be000c196804f0016006402f8889046d000e48180af00be016c02c83a50286143c00180a91ef20e144418df5122223447bd821ca15710a4808502780be02bc196804ea01f183430b93ea9ee742447ff8593215512f635d836923f9017e7b984bd026e02bc26b805f040a013a02fc13700b6016400b800b00bd12f625e8971015d12f6057805b00b2540430d84d1220e37d43f684ab0f2612f408681fd02d13f962a396890a1e17747834f1780b23c5c6e04de59fca379412a90269e2f0174785cfd304aa3ff2755c3ef22dd35b612185b9039125c62858369266d247e2079016874b133c1d24903815e005c005811d009e0814481491d9e163aaa48cc4dd089523be18490cc84eb430c807858d217502fe1b582aa817b16d432940af81523c5c48e88ad017e02bc02e8059017a09d41818d6c84eb02a445680bd11060c24477822d218a25c439a89190e82190c1218275064e247c1b686470d623de4913955a817b02f433580a911de02fc057805d06060bc44b89587123155de18496c0a11b0dac04d82b29eeb1accabb46d18da245ba78bd6b901790e9602d805903fe05ba194c3291e2d02f61d28903021a02f47b988831bc637d21d2c1df017a3dcc05488ef115a220c88287f70eca3e841d2822d05be5c5a481c05b00b2059c6a79500817b423405f80bd12060e5c47780af06065c647ba56178c9219c2481c0bf015e0c0c3588647227202f448184cf0286143c956805d00b2002c00c801b2c2d240e3588647227202f402d8059009e240c98d95011a9e155c1b292acae330ddc1789046ae2f017402c89789def17a477b4f3f898e3cfab80d7011e3d5c5631396f92e270a0c1ae555580965552b88c27d06b60774343920126d158361b0838529665832738d63d1ce159b66f0966d21ad5c3e2e685d305ae231a7e8c89f24ba3de2756cfd10632186430f8eacaa8f551c300570d849a5c2e110857eadcb143423a54d9a9b25b9458d57098a0612e2068ce4301a24132b83d14f0b99439e241847d21cd385e1448e16ae0b0e3c7838398a7eb0f849fa5703884e4352b18c67b0bae5142702c07900fe38123b5c5c12c610ff637e876b07f95aa631b96a8ae03430426390b6981b12c460656ff8bbe34cab7bd6f70a755bf631496f9896e5be2b7dc1ff0a1654c2b7cc4b5004d5bde2a186b30d5149e693c9400adeb4bd406396d2ade7175c30185dd218e5bc62878546addf5aecb34564f8d66206c2b7964f0ad55bb6a39849126d15bae33b867b17d95ba613d85cea84f155424e52e986c609f41574d39810a34e2939c0eb25d2122ca139272adcf2d745c8840f170127ae05880c509490f3e34283cf07a2081c4f556e5964e148c58956e38a2a1444629542ba8561942b70c3852dbf0d841ab56dd8cee4aa2779c1bd038e3bcab6dc11903511646857859120055b5e22396d6adb343b42fe9068aa9f553c1c856d78a0614b427f5495a92a06a2b6ac1a90366141cafe5495a92a0632b69c0eb094938ae03e80791c554886910826cada34c746da40c1a2de030421756cf845a484ab66c5d70ff95b2eacf85b0842705cc10956c98b9215fab16d62d07415b1e33c867b15994bbe1b792ef12b146368c6938cad8b580c97a56c382d244cc07180e520d15b0631c8fbea7c74f8c90a54cb8c26532a9fbd1e9177921ee8e4887aa35703848f641238f7a1d740f2812323554ace7ea904f04a63ffa091c1230a91084e10983a09dbb3b7425d4e3f86de0c3c8828e3f27ee1fb43fb8139037a03c4b28874b0eca1bfc8808341073e1c6403e82b72566035c2a8851303d55afe248844aad7b0b741ca43938d0a1a0c2438392ad77)))) (q (q (ReplayFast.packedGroup 6 0x55c6268816aaa8302c4aa0536fa6de203a9edc3e127b5556e2a081d70a01556600780972da9553e31985152a5d26069098981246955362eb8e74aa8f14b422384fa9f9334847e455018cee471aa7fc3352151068e28681a28e3f04e438f540b895a502c90a54c18a1215d2a5bc4490b993136b5285150a463132a58c36b293b026c28681ae848f0484123454d8242148c2a6549985e2572aa46c6bb040a5162482c205283a241479d53f78bd617b40644b9da7ee2d0c9fb954d173951d62f5948d091a17329fbd3f706de47a45b14de39bc61732a37cbbb17f60dbc5b053eb8c9617a435750bb82fa42ea9eece43213211448425027a7e6409a00cc01903614f168e188caa3fb191c8fe90c6a72b0dbc0f2949927294eae2219672a7470dac04d958090030dac400538fa35a4e0695694550d552146aff8850a6b7189cb655179a2f207d406480df26454d260ea94c0815f14bc057400380065c5269cc0031a7139c60018e70a66f000cb7e52cf80065be2907c0032c1947f6001964e879f000c1e751b3800646ca8f5c0032a9d34de0018d368f6f000c3db43b580060ed2482c003120946d600193c4a2f3000ca3a514b800647aa3b8c0030ee1446e001920ea05f000c817493f800624fa6b1c0031ac5430e00194fea177000cb265027800658f280dc0032c813f86001901a9e13000c7844e8780063a1a1c0c00307013f7600195c09ef7000ca584f21800652da377c0030ddd3c5e001935a83eb000c0fa4ed78006452a064c0030191009e00180269c2714442534df58bae15626f1d14f0b61357e9c087749a93110c27f4d418bae47c269ac5b3280534ae17896f28347000c04d89731ad639ec0d181b09a4b0e7c13782df28ad340e2ee96049a03434c308941e99df133c0ff887698930da4286845692370db482f480181360ac227ac5d7244513161b383d0828717bc863405f86c65c4202ecd5f0b9d016648d8677028619e462d805900ba110c27a405d80ba246c24e805f100219dc0a1867918b601641b284f52b7a13cca3086250b8e1312400c50f0cee050c630860d2a5e319a02fc05d093a33bc02f44f586ca2004ae8405d8cee050c33c8c5b00ba246c02c8c490c4e13d46684c498cee050c33c8c5b00ba016448d80030a060d940c295d126c611242ae8043296d017633b81430cf2316c02c8e210cee050c33c8c5b00b2017435b93629763580c924405d8cee050c62486190c2e319c5d893990b662bd432b805d1dad2ec60a1867700b219e49c78c5a923734040ee891b0cee050c33c8c5b1762312ca854bb19236127469686770286246c630849d189234042878bb10cf2316c30b85470f7a1e4c25d83ef0afa3afc32f92cf098a13cc2e64d019236016433b86790286316c710849d176233be33b81430cf2316c696850719dd13160a1867718ca13145b1824319fd33be33b81430cf2316c6779461273213ea677c677028619e462d80590cca4d8a48dc91b1762050c33b867918b6140c02c9591260a357c1a485ce923719dc33c814318b6140c5d886b700b218646248cef06960d2457a96d72792246c62984cf219a27d2677c1430cee19e462d8cd58a064c125d8c6770286312433b814315ea2ec4633867918b601646f1810d26c653dc1db86bc9897125c2a04bb1828619dc6338af5189219dc33c814318b601646f1810d022227d40ff94f68b2f0d940c2835a8287165c0a1805912931ac49b14143828614de32585e9074b17342e7914f1cf9050e2cb81430a6e1a641d28685297914de2cb85cd2a1624421d2c1430d321a1c1b2805882872ec42cb8059028614dc34086850d561ab466c825112924f0c99d83a48a6f165c29b950b189514de001859700b2548c0a18bb127e614dc34a8c4b26da4f24200862705065bf2625c59700b23fbca9193f32a521ee402696c88a6f17c49e180590b2e3fbc29b86ab026a188c1d2936d27ba092ca9485829763165c29786b30a0602a40a1881b0c464db427d89118b9251823dcc0032df21ee401345d186ca4e8a0a1c143066234842cb80590ba2244469f8d4109a2172c3ba45d18b2e016434e86a50a5e174424e8d1e9223016428b8596921f17a49b4483985fa341a3bac52f2691174628284430ba20d2434345978b2e20e43ba867902862fd402c860d18b219443f986cf26d2440c53948398cf2165c2e08c588b2f19e40a18bf50eea20e453982ed0b2e31548638d450a1e0db41cf91d10ec520e69b480588eeb19e42f48c570b7219e42f48c570bba2ec22cbc6791072192c3238c59121e177434f86a10eea165a487c67900b220e49b48a7302862fd43238c590c96315c306867d0b6a0bb49d5438b871617c435448398cf220e462c890f122219e42f48c570bba16cc33c8bb182862fd45ad8a4f8cfa185417895471e41244633c86191aa2133c4888c4a91ab16e446a490f8cf220e462c86191a8a312c4878d51099e244662089ef219a2bb2487c5b30cf20db40a18bf505e219e40a18bf50cfa240eace839e90731acc33c88390b6616d462b85a78bd25c1c2d348398cf2050c5fa80590c1a19443fb87650b2e1774354836d073e0bb49b48a728b2f183433c814317ea19f417893b48287000c02c860d0cfa19e435a8361070a3f740a188390a5e14d4299859718b2240c35485dd0bd217c462b80c90b6a) (q (ReplayFast.packedGroup 6 0x346ab60d6c10f895f0687e94c32d11586e2ce912d0b9952de9fb94b6aba31aecae85167ac363f3a4a2c25722ce2512bdfc5d90bae2942bdec25d1fe15eeeaa591c0af734fccbd557b787624bd2bdac48b09121ab26f8d4d31be15ecebd586acaa370eeca8d8d9caf470bc4bd157b1887a03226f1c64b0bd2378abd7c5d927695eb6a45952aaf5717c42f780c8af531a64a5b57a78f265e82bd2c5b919915e863de87d71fc90a9e02282a68b63192c2f497a12ce644b42d845f58d6a0e1c2fa57a385d229aabd0c5e928010d161a293352f3f09bcbcec4350ba53c1e32585e91e0e59cabcdc6b50c9617a4b3980a90d52123c1c4853a9e0f3c1c8af5799891e59cabcbc4430a0a13fc34c950aaf2b175c5b251a586de4692bc9d793170a19045cb57938c86191465b5791849a5d14b85578f88860a829dac2e927693c1e2768f06af1b17642eb8a82a31f463c9dd578b8bd252da6e3cdc71b115e2605984a4aacf1764ab357878cf219ec4eb57859fba451abc1d0b508e55dee2008582ac4f188cbbd962687db0fb401357338ba617342f893baa9935ae41f185d29e8353247a055f9849657e4b9957818d2a173292ec28522fa030c06385f12dee1aba44fd25d113e1aaabbfc9dd06de2722bb2c0fd004d1c2e34f870b0b9923164629764aefb135485443eda59e0fb2b13cf6d2c4e13f2a5bc5cf010a52dc013577b85ba0b542e75779892e59a26e3cd431de12e565ca90db1b8d013e0f2804eaeef19dc33c8cc6aeeb14ac53f577387fe009abb8c7c50cfe1d743a98ee6aedf0274a2a576dabfe41040ec8358aed714c4064575d86ae0e5c1ab81d506b95aee063824aa85b417c4f443938726108a73bd42d1ced3e4eb5d93bb0ba52e7e7c9837b06ee2e7a7c9cb3306e62d12504c39114113e466bf8f931f2158be0c28507096a112428041cf839e21027c4c0c71f1152165d4962ea00f162c2c49006a6f34de4bac4b9597ce30b41b78b9497b702cc05a85f696932f6c5a4837b290a2e8a36ac6770da93a3e747975cae07176454850cba1d65c0c86543ed88920fb28f3d1e717432e841b9837716695da62e982d70b995d9e6678cc90a3232da860c5bf1b993e4e2148f92941326dc29c8a0921815d962f786acaec719e433d8bdeaec3177c8e3575f838e3d7a747ce8f198a144465c575d9d1e332abadc06913ed5d6622085d2ada749acb6957579e2a41e41918ffc8fd31fa4854439981620e62baac5750ade03acba9c48909415c5e76997171bcd5d4619292592e955d3e8d696d507995d3604984a4ae97432c6ee842d21d55d2624a8f06ae8f453c9e185ccae8b089c2cf85ceae870b741e456178d72585aa73d4e70b16163484b54e79ff2162480254b98b063a1c2e95453a29e478e2ce85cc9ba7039c6e942d785ae0a12780d4530b9d3a7e12491e307993656a5c94e71b2a09647e5491d9d3e096448e4e9f9d3e04ec7805013a026368aba0d04b209210a46d756e3a0fa3c641919000a15742ac6d056a59b56194a1d9c3b302e159b60b883caa027404c214901898c3121cb694c4d989a5a94b718c60a15742ac80b4d4d9a9a59b2b9fc4890add4c4e0759312ade35bc48515513a11e544c6e0573d893a4aeab6cd6d921d55cee96a93c3218d4c3e9879086ae7301a40a057378b8e512a904c1dd2412521a987cdc308524242938c3d1079649c4167930eae6b16dc060c3f501811b2e1fa840f0181130e0fa804287bb015c1ee84c30d955cce16d86a8ae63484c59c572f8ca25cb63f68737279d4ffe042808127fd4a76281929c80b7140c02d51d78bae5a242a785470c0e20ac15e81bd23ad5cae6a38d9aae530dbc90b4a2b9cf228aaae4cd4726320aca606d5c91819477627b81d723b95c9e137833eae4b0ba4531572392e65c86846800b1001565603a92a328d25652b8fc24315c55c7612c9046ac7b58f459356ad8bb60fd468055bd81220322085c1310266040c085435f86be56f2b48c63d2d590a2e066828aa30f1aec8c34cef8a1633ba2e8c5070ba1381603d8e049b2336442e750e18cf24382913c6b7244d049e07a81268a53070c2944fc387ea3f0aae1c5c72d2152ce16f95c2a683035c9a04d8f9b1e2512a28c67b28a1430ea5990c29a07143c681535b8c464d6ab8dc48b09415c6626b90a8ae2f04ec79e4e798fee1d943f986cf05da39e4b3f4c0d981a302ab8ac2050a1658ac07d88ca860b0dec56542a7854e0c120b8c16f02e24e22953c48909165c120b8c17101f205ba6d2c1d52401076e0ed81d90d5506260c492a709fe189c6d252a7831214024aed2a712b936ae31a8daaa9e704444e54e8fa9e614547475711a92a05a2b7ecc0906de2f22b7cd361066956f61b28f7b2b794dde9bb8c1e9b5718dc31c8b829a9b35346d58dd4ade33704215908e9a035b0468056e19122100ab6bc7350e8245c2b65cb0f1f422df2b60c6170975061e96781872659524631b863516294b5ea4892d70d4d5af61ff857cad73173c2e985ef089559f602280490365593e78481b2ac9b16b41f093e6950317642eb8a80ac834b3c27d52e581fe4f5a1d8c0b325c90e9e1d383b0ac7b2b3c1b98ae0abbf092caef945e97a719ec5e9562183aa5af2b06d20d29261612b02c2250afd57462818686ab97003c04e55c180860274465559d82d605bcac0c03d2251) (ReplayFast.packedGroup 6 0x527cc0258078bae54f2c02d623004e08d42bf58038466160aa0ac51523425052c00c5051ef95ffe0e59660affb1ac489057fb88865782b9ac40f2e695fe696a8e5d08420fa427d57f78f4a3a9aa9cc7fd2ace1e742ee953929e95fd62db96b4afe719e42888d40afe3160c2219732aac31764519453b89e614eaaa4c3ef21ed047e08f95608c2b500c2ff86150c1a5522bf5c5d90b72177cbf557efa3961082bf6c5d92fd74fa4ab557e98a2a2262bf3c51911315f9633b867919615f8e316862f15d15f868e6857c9133151c44c8ea6afbf123469b46f18bbe1bc2beec5b72d295f6e224976b2c9d0e8e16f83a2afab19dc33d8a5aabe317a4af84851a2ae2142ba6c63d0a461b52220c4411cf51f563ea967eab4f0da40fe95a697a719dc5e94ee98cee3ba29b7d36f23315a5633b9694a2f7362cae0974d22f55f3e32085df0a321b52975cbdb25d55f1e9b684432ed55f0e9fb85ceaf63351c8f680e508e95e5e08c935eaec319dcbb056c7ad8e0a0421e8f08ad8f0d9428696c69f9f411c7e7825f1b715de613d8800aeeb4fdc10d5147a28e17342e980931a715daebbc85ccaebf1104013548181360dac2869721100242344b981af04f209ec97a80fb060650e4a408474ae7f5b0462557159f3a04444c84c4b86ca312ab76c16302ba25cab60c50d06ca5b0434356c7ab4e5804ad656c1830a5e5ab27c507221e1ee2b20c6b52241570621e95c10b9958060c081190359572e28681d503ba06bc23284feab8310f424584148e3b1c741e54ed98926125435641bf837e5d7c76c41bf837e070c78c4fc19f824ba2ad6c2390b9e0a0c01355a7823656b2aacc5cf0b9a0a04bd84c4b8a1a110ca858e210312312aaa3c50d088605fc27f551ba42a569c36354db8fea1f0c3f986cf0fda1e249d291d6a173536c7f043c5abfe04bc1898cd086530f1419491c2a01b42e42c9900ca9b70a0c86154afad8e3732a42c44328e5025613e93532dda02541c045ed84fa4da42f6975c9e0f3c1cbcd4e8986da3a22a04c26f28894f8e1299170a78b39e451653a38cee1f229cfc0e50941061e007818683470dac0d1500b8c7a402a9afd4af2c9d4d1e28693a2879f1a041e74187816e061a991c36b2ab101761a7805c949f16e452747b99bc61ee295cc0c72ddd4a7631e94da82ef06dc0bb51eb87125eaa7bac5e91ee946a6a0e850b2a8e5daa85dc63916f90e66059839907993f0613e94731f824da424890baa2cf17749b44fb585d2181a790c2e905353c2e1b48f0a925f24bc9cf4f0ba8b250241e44ef79f6a42d2739cd4d02ca428a6f1c083010e13fa6c9c36d23524b2a6c8c36b297934061fa8a7c9907175c5424c739d0e590252fc5d90bae297a636d73f0ae91156b4494c308a929f631588c50fda1944306935e918b1e4cb6045318bae31b21ddc3bb2a36364a194d5cb06510f16102850b06d25702194c2050a165c549e2400b8b820ca42c183ef001614c400d88c517c20f1490d86330fda1e4c69e8b650a562da2528c6790cf62ce2462c64f0afe5d142e485b1ac363bda005c00b0c9e141c2d885311bc6447a298c3290b060fbc2e097c30a611fee32793c68b630ca4283858307de17041b486870d6a5aa432883c52f822d9432a8b668a635f5c70e83c596e25f0432b400b8c9e002c327932287831fec1d4c883067d000e4b8850b06ca0614b17929d2aaa3c84001853123d50ca63278a510652002c1b5858307de006c2bf97450c72170432887f30efa0ea4198849d0b9257242d8839122ce3c2cbe343a98b8218e432887ed0f261d2c1948a5106d6160c6c8827904de0fbc00d93f31a0239cc1e093e3268e0cfc965810d02e60db41e286b507510f1631c8be1283e175c641852b18e50f063f687932f822f042958bbe87530ea40f997ab019223142e643a986d606a414f83cc8017142c00543298b0629442bf97450b8218e41b594bd0ca229f43f687370a0e34043278de31ce64c5c1e28329257254c2194ce73262e141c268933b1b2a0f041d483289bc715fcba28de30d790f161e283c312f129f6283864f001751ac0054a518c9e15fc2c19745290a294419882fd12f245b4a948041262e5804a5c4a51a90a160c1f78d010b825dd41b483ef0c72141ca5e86b50ca21fb439b874b0f264f3cbe783ef14fa294454284c1021a1f9c0b99556af9f18e4bed54858b060fbc68085c1290a5dd631c86512f9e1fb43c997c12eea29f2a42c3650a0e58bc0c296432aad4c8e28589712909002e28583310afe5d142c1948506d6006cae490e30b9245b4a94831512f20744b01800b27820c0c991964b2902166c2e65485866215fcba2858305fa45b4a9492b32faa25e4020815b262e5214a5c80b306ca0a12680c58307de18e42e08d0115ee5f6ebe091969a03160c1f786392fb634048cb57c18fe61b3c3f687892f815f6e2c183ef0c72170432887ed0f2645bc2eb8af8afb3090c65357d78bb2175c51e4d018fda1e4c68043dd88fe0f72639cc73067e2efabeac335292625e2be9c5d70c0d5f4607182b2af9f18e4b9757cd8bae176451457cb9faa370c12f904e840f07dc10397b8a78f5d146f1cde30b914cb6221950b279209ec01392cf265a4db408393c6af932d245ce840f12b95f1e2198b9caf8b1a1415957c3870615fcba28de287070e0c2bf4d1b881e))) (q (ReplayFast.packedGroup 6 0x454c3c78753021a1b1c965817304de06a4044979d104532de6528983196e330c1b395d10d122e5c1bd863f1992322c2eb97672b513326221951d2a164ae4c054cb7972e0dec65b8cc92c6e203c3a587a9067e5e7c74a4cb7abb2260a625c5d9279e08c439d872f1e41260e4b88aa7165218bc4c18c8b0bb62e5c62593ce8dab145474a94c30da9312e39f91850cfe39d433b8cc3082e333a4c1caa70bb22ca4627862f19920da45cb8983199e19dc31f900b0f921ff45f487a12212312c66196370a2a0db436a85dd047242e4ad38a1d2aa632da805d00b196d45de33b92a49197034c95e4399aeaa232c1cc84a09f8f4fcc9fb4fa986ee28ea7d2c6b70ad7142c2b54f3181c259d274ece9d15e9114e5808231150509c628c94d7233108be372845308f601fc0678d7b015607a4117827105d64452761c02b019a3b0a796c3d708a23b0e9bd943b011920f609b8121107a19ac7988f2d260606ac94b8dd71f4a04fc7614f318842254c01181311e6920f609b883d0842254c01181311e7120f609b8f2d03564a5c41e8fa91d8e04fc6ec4f2d9e6219ac7964f1f95c20bb45174f0389ba14e2740c201019139f6bb584fa9c7754840054c538b9e17348968e7c98a318ac8e7941e989f0da435a911c989b142cb0f4c3783ba3c5a339c6490ce52fce2ec956a9767493c0d845ed8cfe46ec32940959c7a0d8c13e936928e65d648618f7b1f3202542f648cb840a142c35b91871e765d5424488a524d23c7c1c0818501be232a3e9c649268d0c9e31f832726621f4a5acc30906ee564a575c1e51f8d29c6173823125311d262e3864927ce474c06382db22b63b121d2c243279e0b9c78141238222048c05fc7370f2602fa05ecaeb16b202f461b8a70817b0e9462780bd18a216d47c081e3845a5b2205ec0bd17e61d2462681e307120db41b38bb306120e946278d6f0e861cdc3a58317259608b413785cf05560be4bdc41e3874a313c3a48d450b7217740f14c4d986e006c5384c37874a313c48dc5b905d2090c78193ce8e930e946299177017a2fcc3178c4f0bbe1d2448d8a710bb230dc35c8369297a313436a4c37817a2fcc1b4931a92371d2444480bd17e61d2435c8d91074a313c629862f189a3a9c4078c49186e175c9fd801b17651d2662980bd17e60e946278c511c76143c3a48a710b92588c2be857f2bb20134b278c4c8e930e94a888c4e817f0c6430f9256817b0e9462780bd18a216d42e4857f045a3e045ac40bd817a18bc1d28c4f00b216e405f97ed14e102fe1d28c4f0b7202fc62980bd03c718bc02c97fd2a1a30da05ec0bf18a618bc1d28c4f00b217740f18a71017a314448d8d44817b176431a80bc83c74da45d985cf04de02fc62983a5189e078c1b68d4518a21724775857f0fda08b4a1441e38e924b2a05fc3a5189e177c05f827716b102fe05f8bb3074a45dc1168e8128260b7c17681e314e13a061bb8b58817f0e948bb830b06e650e4740868f045a203c40b874b0eca511491a826f05be0a2405f8a70a8730e942ef8c4ea4ef18bc9fd4987a0be261c88a43a5874a29c42ec8b5900b254dc57552738b825eba1d2cb5924ee171c62891050fda1cdc1d2822d218a2baa1d2d2770b8e31441d2800b211a200404d92730b9650e293bcb59074a15fc2be9623045a2bac7d08c510c9249dcb2643a595d60e945388b592e5a55bc628910516b10e96ab78c510b9e4da41378bb316b20e94882864b0fda314c3a5833ead630bc494c556fae0e3b12970d5cf25c14ad62638f3ca507038498b5251846a08cc0134d8181e236026cecabb156a2adcab7899e9ae749446b98dd904b636726b9c2651ae549468328db104ba3fb275cc05700fe11e48fa45859d7216149284eb9826e077ca348eb88b0b04dca348585026e077c75cc83d2d61161609b8eb9292619ac0ef858525066042422c1b3035e03ec4224eb9826e4a8c0ef8eb9256a60461978f1f8d72516275cc1df026e604478f81391d71609e92e8ef0afe3330c1218b8c9b3f5d2c97d8d9e9f830e147e05409ad82110c73d97f0a28f5fb444191148c3b0bc44c0460f8c3a50243074e218d664d8a0c4c3650a0e110c71081890a7a451a40ac5d325724eea3fcc4ab29f51526881981d21f51046118945087fb12ac31d851923324dbcadc880f102220543c987a10f8646e4264854900721fe420883fcaadf146425591992b72203c40a87930f8655bc8dc58258b86181ac11c25504a636f498c904a88df453c4a991cd08dd60861169450b03f176488a9567303b08b4a0d4ebd8c5e3af2aa5c59d27854f5607e87288df7089c2d5435186a24d52003c6fb0ede131c23f800710cd4dceaa59150a60704c4099800f01624f524c8c2e905e2264296bd30325ad48b69b982cf2459606e7bc8d450a6a5eaac0cc27905615c961789724a4c7031c93157ff80ea22340708876ae2f06ccbff81b0923b5c5c48e8da304b636d2c0bd0b508955f4695197d100e93b6e8cd8edab02b0b3c6a24eedad3620846a24e859d0a361409d8eeca76f108c21080b5276d604e02880571b796046aff81a8b01f4b549e186a690831a0c34091ad0362072c420580d8916431ac05c48b0bed4f9634093e4b0133fe423f9000857f015415f523fa6ce48fc15753478b8e19ba15fc219057e1c9a21fc023013610fc9a3549fad7a) (q (ReplayFast.packedGroup 6 0x12c1f084030a1a0644b51406f9ffe322c7bb8ffd0aca01bc70d8ce31b3600ac06681b7094a127423b8487090a11347fc8ffb011a0f6c10a419b883a3fe20a9c1531eed01be7fe8c8b1eee352c04c819b1b3601bc7ff4d4b9a96355624e8ffc9a97322c7bb85e19ffa15947ff41ab8bc240120cdcc8b1eee04dc0cd8e97027606ac77c4d3f8af625e2692d5ff1df1322e6458d9b19c704dc667c1b700e9329607c93d71fee00ac030944f229e57fc7fd8f2d1e8d322e03081df027e3a5c94a963e985f1ba47ff4be9820604ba374c15b28d11b662598f468903040c09a443989ba52220dbc1b71ff90b868ec96508517053c77c41b7819603ac06f80e51fd6386c6cd802b09020a2c12f806b1f7206dc617944e836f06dc80280eb1fd603946cd954b27a10a2e0db900501ca366c06f8e1b01d63fac36b86d90ece1b8414582e120021ba420e8ff7085a400c2ce85731cba0f4c7fd845108f610e2374cd9b1ff2513c21590030af649fc7dc408f850e023a170cd9b1ffe15541708ff9289e10ac801849d089a35542bd8fb885c3345c7fb954b085a400a145cfff090206dc80280e51b3603a47bb80df1c3603ac7f580cb17d20a2c74b86e92a964792145c6dd0e361b6437086d700a233ec67e8d7b19c607ac0f4828b05c23fa42e591f127a63fea5f4c1bd0376400499e8ff48dd33fe436e871b090206dc80280e51b3601440748f7701be386c0758feb019602c43749809267a49bc7fa46e98dae01e49a08ff5267a40040038ef9028e455a240c0e51b3603a47bb80b117d106de0728d9b01be386c01580e91eee032c6458ccf20021ba4a2781b700d604dcb1f813f24aa3a5a0dbc6e91ff21204667900101d63fac15e80e51b36014406f8e1b00f203a47bb80cb0dae32943c081b71e8d1ba67ff8ccf2002322c7fb80eb1fd6037c70d80b50162456ca08914f07a613747fd847d08a210dc3c286e905d24c9a667c0e91eee06f406f8e1b01ca366c24180eb1fd60af46458ff700a236cc36d80b1199e513c4bc9125229e3fec99282872395333e6cd8f7711522fa609b8be8994b1b6437086d719163fdc0758feb057a03946cd805101be386c015807901d23ddc0658ca526821e047fa81b91df202342288ffb09ee06341458cc386a63fa2652c0b1016602b4240847d1ff23feca3f84f71fba4582645c0eb1fd603946cd8979185f15ec9e84be9ac7e04fc8ab8e96972f1ac432390c725c61aa2594c6b11b512a9e221950b2ed659a427f848b1a961a1a504d1cb265e12e2420c6c70afd1fa632183770bbe504a363c44310291a560d8826f1e65017e0c2827d00bd19761b782128ad318f43198a96888319ac831443faa52600a20cc2ed25310cce324866c83473c5c69c96f682db10f494085cc82035ee42fb401986d600644b9949d01f6068a00cc4190a1a0dac3438019034603f408081d102331a542e741018032068c0b684190232040476d8d6a820300640d180fd083204640b6919b0d8e2ca4197829d255e0084080850d06d61a1c22e857b22b60ccc324824d23c90cce197913d0d7a0c9432587e88347040471e93f324a25de4013410187fe110200cc16d0036006421f81a280330dac286809b0362072c9f9816d1c7a1a1c00d841902021af4996801926aa008408486290c961a54bc0824d28be10f478488412cc213541998cd682db4fcc286836b0d0e106404d90e30ad20744a2e827903e904061b5850d013606c49f9868700361064bfe8889154e5c8408081090306041c8d586290cba196c0b6963914112ca620c972083471064011801307fe53f410680c3023a068a363d51d01d21b1a553c41924a25c82363c4a52a391066286915f01360dac34393f3154e15fc36384192c3e0ef410081f328ae09e4064843d28ba602c2e64aa79c7a4fcc1b58aa712e6527407d8b291002160c13d977296534fcc2bd844124a12a9e28683bd040207cc84694570af609e473d914b1ad510669f9809b0a1a0dacb5e857f0d8e587c1de820103e6515c7e39775083216aa363c1fd293d017e02f8d3e87bf1b1c6928be906ca30bc00d8aa70bb20bb41ef85d30b9e10d42ee8b971916180c3eb87e10e6e1e243b290fd073e0fbc1b6858306ae08b4a2d8b28972f0f7c2e785dd1a4a2fa400d8aa7172e1b1c617973f19862ca433c862f27f90f7e652826f165234945f4801b154e17643638c2f199e1cec3b08cf1246e19e430c81df19860f7c18c4ccf8e5e1b3c2a44b97965238843638c2f1e42333c1bb8b969e4334945f48ead86ca438a710cf2119863ab46928be90cee38846674f218cf23ab63178d2517d21b1c617905f00362a9a692cead06d61b1c6178b9706de2ca4317867b0426322c2eb9451045a5dc24c1c62f0cf6175cb6692110cfe480c0ef89828a970db435586a90a1e17742a5839d0c052836340836b0122283497642138426043490a87350e6e480c3ae8d252595084e286809b06d625cc0d881df04253ab65538b29082317642084cc98c5a3ab24c1c73f2a351b1e4c186c700362fa265bc27d1e0128768e3867f0bba1d4cb9385ce8d8f2ca44c1867b172e18bc65b8ccf0d6a313c6c88c8b194a330cac28a1d03fa1b1c1b6945905be175ca28981d27611b1e5cb8983196e333c35a8ca51b22330cac28a1d03fa313c645862f061e19ec2eb93f90cfe) (ReplayFast.packedGroup 6 0xac74b803902a611ec0de807f036e1274252844d090e3fe402b828b23ea1bb437f876d0dc20fec2b1944f1c36028638180cd042901b6190831a800f06dc08a80071b36007c4858ff8803f01b40a9400780c200b47fb8033000e10b4a279003090e478c2114007805a01847ff80a1056a00ac74b8ff70072054c0ef806f036e01ac36e871b000e3fe42439125003e03240cd816702ae134a003c06f00563a5c01c80a100d61b5c15a80331ff611ec0db9321000e161c77c819b0356122c080419b80663fec0e9862108ed0456050802b1d2e00b47fb803900663fec03781151df2066c6cd81bf1ff2513c1e941bf856a06dc2439125084602f400f842d25e6400c7fa859d059240120cdc1151df2066c7f58fff029e06720cdc1b705760adc15e8ff51fd24014042929a822b00cc7fd802b1d2e59440cd8d9b022a0b820cdd1590dba1bfc38c80a1056a00ac74b802d1fee00e40a981bd00de06dc030806b289e121c2528545037e07ba016c153037a00ac74b806f005a3be40cd96510dfe1c6411782b5014207aa117c153005a3be40cd802b1d2e03c40198ffb08f606f403f806f0dd615440698feb2632366a0cdc4c7033500b601680331ff6054c23d81bd00fe01bc8e48d9b00a2034c1178f4703a60b8c8018fff083a0ec47fc84dd07b6063416188cb1d72151428891f30836161c2e48665087736a424e42c3810606dc15a80c90916401416482c319863fd21d8c41d1ff247241178f4703be0ec40198ffb2392366c069805102a611ec0de807f00de232c37685450ee6540c226849c8763074c041802b036e0ad4064848b200a0af416482c31fd63fd47f492f506a60da49e0949485c710ac0cd422f9b36034c0158e9700a200cc7fd815308f606f403f806f09c20c6c387870901561c5415a81eb83d206fe1cd82e325ea3faa016cfff07623d1c04181bf03a600b497b8d9a805b00cc7fd815308f606f40158e9700de06dc028802d01a601ac36b86dd0ede1d9c9e9871b056a07ac06484871ff20f6c1ea8511087506fe0a9802b1d2e01bc77c81bf1b3600b4069806b0dae001c0cd41bf8762077c0198ffb045e386c23481bf01790ec67ff815300663fec0158e9700de03cc27084b30636366c38691270dfe053c77c88670335054e0a98ffe85c3351c70d415382a64002145c0cf01a65cac70d4153836e3ff424484a50aaa3ff20a3d55b0a7100ce8a782e11c360a2c7bb802b1d2e3ff41d88ff700723ffc0378153089a051c6cd944f00650b8617084611ff90b860a98ffc80db01b4667428b9ffe06dc1708e1b1ffa1214230828a85c30ec47ff8ffd093e0b848a7944e85c300ac7ff83b11d2e3ff424f8d9b1fee00e40378033089a0b8224fc16111190ec61d88ffc88ef00ac74b81cd03a61b647bb43d39ee201aa0abc56502ae3dda1d8c45d02a50b860db8ffd1ffe1214145c565094508be0158e9700de3be40dc8115045e11342b182450dbe15143b394ef2a064a847fc422f9df204540dc802b1d2e077c03781bf1fee1144122854502ed06fe77c802b224e10740b58ff9058a39fa0bbc1b72586127cb2c4115837200ac74b80f100a6033c018807f00de06dc67d8cfd2ca20b8437e86ff22b2151437086f70e32158c08a844d08a23fdc0208403093e0f4c800822f0d89051e226843508ba11840a38ff71c361b8c37286e100f2033c37f871b02ee3d1c98a81be82ef00ac74b806f01e623ac0bb946d11ca3be40a7888c837f06fc0eb84f728210856b288ef8837f3fe402b802b1d2e01bc0db9001301206f406686ed1dde0ad477c81d32295055e03785450aaa07ac0de900082a712140db84a0828f00ac74b844d08c2158c70d40f981ae49ba066c4c700da3492044c0f110cd01b6263828b1ffd00d60a792dc805700ac70d81a5005e00d47fe402b9ffa00ac7a38193005e00d61548ffe805701b47bb8c2f1b3600ac06680351fee0224017850b0a8a01bc0db817311d606bc38c87170d061bfc370808d089a3ff407c97530add03e6017806f0aaa5924b219001028e0f8477c8ff901ea219a036c5e1005d00d601a80cd019e054c6cd4035805e06dc7ff806d1df247ec01a83ef0a8a01bc0db8d9b1ffa15947bb95c70e321c5c36d86e111520234a27844d277d01b67ff802f0a8a01bc0db80f9028e1ddc800806d1b363ff42b28f77037a07ac38c86db194a22a2019c8a9019a4912017cfff005e497c7bb402f9ffa3ffc0db92071b36034c10a8f47037e00bc36b8767226a127425293b32002121c7fd8ff9089a58ca017c0331fee3ffc9038d9b005e01bc0ab806a837f00cc7fb8fff240e366c017806f037d08560198ff71ffe481c6cd802f00de06440dfce1b037e023437186db02ae22a20dfc1b7089a1144abf83b122963fea0abc033036e513c8958ffc824f0c24b6b943080673ffc0198ff91aaa3ff422e8ffb07b611a470d8467089a134c0a38ef90dd2366c26881272002131c05e842b2006199434381931d863d1a093cffd036e44d2019c04b07c2100c00c8033265e0f8407e857f0b421082019c04b023a3ffc02583e10806006410a8f4700de06dc68b91fb028e055c80081bf1b363be47bb80d3024e00cc2bd91cd09a21924b2640338dca034c028807b089a06dc7dc857f0066097ca178e1b1fd6401423493ad05fe439c15a80aa842b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1acc17143878d66140c1c38623104a064c34343878a5e1acc35580af070e07540c292ac870f1acc29786ab015e4d8c96485030a5e13fc3ba81f52c76122c22186b312cd0c6e6fc84be83eb02bc29786b30a0607d427f84fb0c461aac83385d283eb02bc29786b303ea0b8e3ba86ad0c46209483385ce83eb508c24885f103e902bea11852f0d6602bc17181f92036082c06485f10d590b8eb1d852f0d660c6ca46881b0d5a0b4407582e2863758ec057902700b6508c1c383690d6614bc1c4917901d612f40ae910f09ae0474394866b00223a7c6c740af894614bc05786b3018e02d406282052c761264bda848b0635128e359850322b911e6ab9955283d7124cba441cd83d612cc6278177896605dc23c89b282ef07ac25981770bb25ff44c5417783d612cc0bb8b29039905de0f584b3134626941788177136226a44c284a30d6214244d5973b081e16844d0937d0b220bf468445a185e24bbc4cf4591896607ac4d585090d62191c9be9539131512ce4d384b30b2226c2259c4b302ee26ca2c8c9a9134a5cd44d54579865e14c677682448967269c4d485c10bae34044d2449f8d6a52fa23bc2f121e907ae2518477093e07ac4d385d7130a5a544da44a38b86269223bc9b30b8226d44d9863303d6269c2eb86770ca507ae4da89ab0c7a12cc4d984770ca21fb43c989a922de0fbc4c287ef0cee5a044c584d7134a128c28485832f6251ac19c81eb261e514c2e444b3936a128c4d286b70a1205dc4d88aa7135626d44d694472fee574a251c9ab0c7a1a2443f89af134a1d1c44c89b3093f26c40bbc9a502ee269c24f88c11369127e2eb89a9135612ac33b95508667171c199447b848617fc30a87d90c1257aa23cc0191316176442484778b7e2692230c9e313fa269c13b89bc88a3103c41e441b87ea02f21fdd5830afd0f6e91795c687b32de458593cf15190f56152868687a718eca0943b1ae3a36e21baca5915560dcc535435fa9ce16421a2c40107fe0d946d4973f030a3dec1af81ff0d66460c1ae8f892b963c5a085d21f2af6042a194c62d1dd10c8655b8ac10a462ae218dd70506520b8e31191a885c34a8c42242cdace24c7a164c4e10a8d0b0e3d5874d0689085635a85e90bea02a43258214857b51cc11982350316112401342b7893646fa145c5230962503ca6184e2848b090c00341cd934607344d0422f8afa4afcae142159de2372c6a1935b118d07ae2e2971883a70d3427f41cd935e261433d87fd0f8a44243f681cd1356579c4da86cd03ca26144d481df0cf61ffc3fe87c50f8644243eb87ed039a26acaf389b5210204340e98d2b134d074e33d87c50fda07343fe91091356579c4da86470d621f5c4b9898b0a96417a0e6c9b3220a267a01cce931d4209546ad400980720f6436080090d7e15e437e840f1b0213320dfc5c10cad066e286836b01361a544004157a71205aa08ac7db19b503ce90697d0819b03cc0668b7702ae57ecbc88007065a28046218069022a066c0dbd493035748342c1419b893a36820abc0f302ae05de16985c72d7a1d220abc0f302a73afc16995c3009a4962066cb77181e0bc40668b0901e61c04184822d073e0b4c3af8c9f2bf61d14af640cd819a2a2c1b7801b179904560668019151503ce0668a8b003214c40668a8b003632845bb9421179903365bb80f3019a170465040cd822a328c33b80cc822b2c2448d88c1193d03ce5bb8b0902022c245bb80f3181e19dc33d8ca3179a045465096531236327a08ac0f3181e19dc65186b50cf62f3433c8c9716122ddc7c0822d115a002a080c5d92a6d03ce2ec82e701e60e6c5bb828716120cc441c953681e703cc33b8ca30c322ddc0808d4506da4b1458441018cee328c2ee85e9149e327a079cb77019b1764a9b8b08814317643178231228d017e283805e80df0ddca09406d8a12002a035c52f0eea0b7440d40358d6a0b32019d02321e2164c86b402da04a163486c402bafb22df200fd5171b45001e7fe801f000e3ddc0db92611ffd007e00f84871ff9007e0038f77003e07347ff814b0265007e0158e97003e3be407880331ff63fe41ed847900de3ff4016900110ce3a2c37e402d800e44dc7bb401f9ffa11340038f7726023ffa003cffd1ffe001c0168ff702a606f40198ffb00563a5c03780cd00d6007c70d80cf08a2158c08086e30dbe1b8428886ff27a603ccb2880511ff23be46cd848703a600d200fc0cd1ffe001c0168153037a00cc7fd802b1d2e01b47fc828b1d72007c37f80a1289d01b606681151ffd007e003802b1d2e00b47fb803902a606f40198ffb00de0a2c75c91f30db6007a035c0cd00da3ffc00380331ff600b47fb83d700563a5c01c815308f606f403781571c3604547fc828b1d7203cc8f986db0ee610dc1fa801f80d60f5400f8d9a822b06dc08a415787ae11442b1943b086d0456243819706e903ce00380331ff6054c23d81bd00fe015c14586ec819b01b47ff80331ff600b47fb83d702a600ac74b806f1e8e138418d870d0e261bfc3c2937b089a11441fa8e1b0966366c38192a317523be4b7d817711c901b60158e97005a3fdc01c815300663fec03780cd1e8e03cc270806d022d03367ff802d1fee054c0de80331ff600ac74b806f019a15140808e1b032e0aa2080c451048903367ff800700663fec0168ff707ae) (ReplayFast.packedGroup 6 0x28ec2ec8231189231445b045a196c616443018b430b420bc400c8a3b04621874598836500322d0c45796bd0c5e01641fd857f1ef649349ac83568c0701645aa85d70c0604345ab862f0f9233248c283ef29560c72301cb550bae18bc02c87c50eba1f5c70c8b610c4216e45af86490c062d0c19694488c072d542eb82f1242e538c30191e903be1774a7b8c528d1b116c913462196aa175c02c87c50fae188449e832d1c2a2d0a310cb550bae127430390a305e20cb45a1459196c616445b08633232e1fb43f787370c42002c5aa85d1845a484c598862f06ca553418e831716b6043418381850ba2493c1ae46219376006451d8b570462492a2c8c591189226ec2c8862116c622bc5a1832f05e21f4c5af88310bbe16e48f490af20a60254975462180b21ae45a185a11dc22d5a2d0cb63115e176451d857f012a08b430e8b308b232d8c4dd80bd16aa175caf28b5687fb0ff405e44f186124f8cb6e43c1904e2e4a112c225042a16845918f070c422c9c55d863f044a08542d08b2307823df42c8881306ce4da413e94730bba1a3c346836d06b613c4a6c4621964e2aec31f859110261d3c035837b07521a3a2d0c5a1164a08942c397911576090c003832d039a2bbc30a866b189216ae24e901e8b4316443f98eea8b2316845928abb0c720f0459185b50b5601ac33d8591003208521e0cb25157608542e091050fda1d2c00d8225042a0f047838b26878301ac1e08aba8b4308946248afd15de170c57785d70d9e1e3422a83f5019908963108afd0bae2b841128b230b4201ac33d86c11de209bc36b8b250c5619fc3a9910115751b5e360822511822c8a360c5a12c7a01ac33d862115fa175c5709647019916861128b23042a2b843108afd0bae243c593867715761b042d0880e8d83459c78846218c422b841128b23042a0bc4778890f04de01ac4a68aba8c432b8410a8895164e2aec31f82f1293201bc3ae85dd0e9602542e7972700d508962d58ae105e2089455d45ab803608522c8cd3d15f908962c88ae0842b2bbc2d58ae1044a2c8c51785b7042a2c9c31d85df0c422aea10ac215164a1ac43238f1f044a2c8c589980f081e0bf47768abb04863fb235fc2fd20c517867e88f128b572bbc1128b23042a2c942d5857f0b061784196866b15765d140e69493048601a46d145e18b5615fcba280070b561afc1128583239a2c8c2f098228b57089459188710d8216ac00346c18d8201c4b698225239610845918215164a0cb455d81cd048618542bd90aa8d8328bc17482251646085459286c1065a2aec0e6920d048601a46cc46c1844a28bc1748b232bea2aea35fc225164616e451782e90d823f34ba286be8d831b04b698fd28d8b4c642c146c1844a2c8c10a8b25065a2aec00281cd033a090c0348d8c8d7f28bc174822516463edc2d5c24315750896112821511822c92112caef0b8628bc35f8ae105da085459285c7164e19dc324889528ea15fc2be82fd265e08948e58d11260e16ac2ee97ec8d7f1afc10a973716491afe10a8b250d72192435f85c70cd91afe10a8b250d2b19ac3249475045d18861bb87d48c2b16f4034960d1b4d18261988244842b28bc2ec82148bff16d42fac6510fda1fcc39586cf052b43ec441967e842b085459185b5052a18d432986790cf62c6c03596c10016085459186350b6a19443f782950c5622543298e750cf62c6c03585072c5e061428b83652f5a45aca459764852b08545918635145e2c9c2ef85b52f5d085655d82150bea17045938633145e17642c1822d220a0ba49da87ed0bba1cac14a85ce842b170401a8abb1de209bc51785d90bfe583c116867900164eac58d40358bd2192c01a82148bff2aec31c8ae121f64cfc32845f587de2c9c0668655162517862078b128b434a3c0664591a5de01aa292c6b927d9087e33c867f0ea65adcb0593a90a4a087c393452f8c5e17643ff44bfa7925fec2bd924f1b1512ce50292231425128eb5e9804870f498c97342e385d208c491093f083eb433430c90d080d70e1c0358be5159e4d0c2eb85d91786006452b406b80d6171c0fa85c709460e1c5db89d900d20b8c2c094931b2d0b8e5db89d900d2171c32484a3019a48349ea8d5d02222b3a035c4b3174e01ac56782e317c512f62eb982489670bc45f184a3070e2b3c59d91a32189128e2e18bb6870f2edc2e18acf045a0e1c5f1823114ae0b4c00c800b17c90e1e567822d0462295c00c836b00162f941c38ba700d60b8e17189d8870f2f0c2eb80cd0c5a0bc41c39695297a1ac45f344999d6619ac76443899b5e19ac6db438797ba19e46df8bc286970bc413642e39676090c32188e317aa04841958743103e03320fac06b11822e9c59d8be7159e445cb5840af8662001a035c32d00d65cdc5f18b3b2d360912035c32d2e6e2cec1968be30486001c00281fd078d016e02d81f50a5e58ec2818f7900d602bc17186471ef21acc982834b25590b8e02d852f03ea58ec1c48503070e508c6f68f7900d6032406f81a880d707546a488a480b707d4b1d852f00b6551c452405ba8460b8c0fa963b00b60e1c057806b0c46209499d849880d7508c0fa963b00b6140c1c38389015e14bc35986ab00d60324072838f1fde04d47dd44998662059c07297aa80b707d426b805a871314bc28184850916357a171c52f015e)) (q (ReplayFast.packedGroup 6 0xc242b780610ada0b8c07080e3098a2a822b7cc5d2e8e4c3a2b6d1ed0b0500e62b686b92272585c08f802f007219c43128b5f017a20bc1b6837b0ade2ee2417c84f188915b635c91390cea585c08f8157005e00e42d986710c4a15b45c18309105e5d1c2c1930f00c2351c8f6807105c641ec8ea92e9152920be1b6837b17ae15be1b096df07920f2c07393910b0515b689c9617023e24140178039253a09c41b685dd213e5a2caf7403998ca427c75a89532b024c3a017c02f120a055c35c86752c2e15ec01c856d154100e635c86750af600bc1f781570c5e585c89c856f007215b4554456f952a15b61188fd480734e4c77485d9151900be35c867506ce262cb0b893d120a047c89c857b005e15b4c0085391d1e00e22b6c49d1d9100be2b685391d1e00ba2b6c6b91b2100be0178fd704aa37120abc1572c2e2c2a0abd617162a585c89c8b2b02ae2af2104c2090d7215bc2b686852cda262c94f858282af12ac08f8369120a089428c91b9109e1e441b6879d0a4a45fc0e6411fac2e44e4086811f1216263c4cf8b2b120a055c11281cd0a3220bc6248afe933f267c0868156933f31244859617120a263c89c89a1143e267c50b49a18222329c066899f8a32427c6d690a69327280c50f8a170fb627c24c7c90b2c2e324c086961712162c5408881571415262e98c928307a126161b3893c92cf091449ed69b000a0f22485c11f11d71ae433a961711c7090c003859f0cc709442e74171887e093480f411f8cc605c4482811f11c62dca08fc905021a055c331811f02e204444e097e71389198e08f810d2c2e2de40888157138d047e086811e82e344e40868ac102ae53cc5be415786d21ae43388625227214940fe817107a205ac0ab82cf01c64cec0ec800f2db60bfca5893cd0cc5047eb0b9139156a2adc5608abd0956241411285190bbe56e408f8d9c91c75f9c06641578d72055c1e548cba42a01aa168c2d1302923161749574915f3b546e0413d9e0a3e0c09e8da6915b1764a9e43278612568c1bb94d504a60c9a44ac11119912106909806a905f0894a50860b0bae185c8f848278bae18b467891230d9e152a2cac36b251115e62d1887087ab5d646d490c31b4a173a004c3d500d615e44e885d7039a18bc00489df1dd227522bcc019131e274c316800913be19dc2ec93e9104d115642085c7154d0f560e6800913be19dc1ea83ef13a611544c7852f0f3245bc4ea445591120a2a1eac4550a120a2c35b8687008e261400489df0cee15e475f857d0b06276c90682a10bbe3974bf6898f28d60f544e689d505e2103c424445593a2261400489df0cee15e414585d70f965a543c686cf13b6115411ec3ef1d7d00264c2889500d60a2c00485d91112263a004c047112a01ac02d978713a61f243ca87a10f9a00244e8953f13a9002644a806b00b6275c256978705161ac43238579106620bc22689d522de42041f78ebf13b6103c8db8641099a143c07b86a70bba16642ca918b047a0022454c4ad2aca0fd428784bb2d321a9a44ac89513b60a2c358857913aa011c20788a92242274406089d291532754023889513b6103c14586b10c8e603c4c285450af2263c2ec88a9093a34a4a9e48a9931e176402385450af20a2c62489cd220643843ec89d70ef655248bd489591820a2a413cfb50af3170c023428b93ba1704023828b0af227444ea87ed0f2654fc4e9428b8af21fcc367828b13ae542c2ee801917e6263a145c9dd13aa15e43f591090fda1ea408a828b13bd15e608a89df24362772236c2f12fa504564ee89d5022a18dc99c805b0d665e1c315850b223e5a044c74339a30a418208ac9dd00d6275431b81cd09aa04542368019131e176419c8fc888db2744005822d104d045688385c1105e0e6c62794db13a1011e02385d70bb227b400c8992808f011c4f980591b9202f2023c9bb0af2073444a89f5118227c448d89930036273c023822d08da5142023c579039a22544fa8647118227c448d89930036273c7be83671dda090c00385b90b06224402382b305be0eb46a285dd022a11b62eb8c4f13d9011e023846c912b073402c88950202264a44ac89506f6006c4e748959ada1b644f8457993c207344dd83090af227d41bb82f1258a264c1bb863f00de0e7c2ee875d26d2173c3a59727139d15e64dd88c10af227c243fc62f2476514433f82df045a1d4cb0a82aa8db31b64169486786f65452424cdb1263a19acba044f18cee1f243a284f122ed2116285911e904f175c9a140f9837603e2412c59f2d1d1f6e1fa93928fab0d94b004709818a1c220c4c1892e7d1e161b594068eef36acbc941878042061a1a8c1d506a11dd62f5821a8ee719ec8d2476f9ce6432a3b6c62d11891d261b4974e8e4f378c63947158bae3ed22d8c5b11b111c4e2ec93708e13031c9534703899e21dc2b78e772252567400787d08def0cb42678904848f091c30f95ba8dd3171c2c046e58bb24302292c32d0a491b760ce946300e91b6e2e7826f21f517b62eb862b0bd91b662e387492d7a054a36bcbfb05da29e2360c5d928a118862ec85d714f2006461e46038bb229ea2e8c36506ad16465b185910b66180c5aa862116c2002c90d87ed0fde1cdc2e846218bae16cc31785c72d2a2d7a301c5b3003228ec2d0c2e900b202822c8cb6300b2164430185a10032) (q (ReplayFast.packedGroup 6 0x444a22ac6b70f5a04449c584c911c22374469805b095623b433b94fb08aa235a3d6c07900fa20dc41488330f2334ec275c74f09631cbc389447980f601f443294a911b1106e9189334847b25c403d807f0f2208f420d896912824cd43d591850f2a227446493cf10e611e408691b912b511e63c8823d083611e442981fd00fe01ec4b48941266a1eb43c6807912e6208c4984479847a1e4420d8969113a2504088938a8837106c25884eb107e13ac03f893708f222d2291c4d3005d13ae27581cd00fe223c23c887889d701fc03d93350f621d4c3d6878d0f561e5435c8079282e34ec4198da9104620ea258c4b1129513269cb8d3a8963106c42388931272526c3cd873f1e4622fa20dc077065a106c449894b122624e425887b711c234ec3a687952a7e313c49444b19272244c4a586b912de1f6c8b489290ea234ec6d488e088370cb435c807b00fe13243d8875309d634ec29184b1126e3a446d4841a896301dc19686b909921ec43a98d3b0a461edc1b087a90f7a01ec2588947125e56ba258c511096201dc19686b909921ec43a98d3b0a461edc1b087ab0f4201ec03f8e9107de3afc14b91b7124256c429244eb89921eac3d0888f110a13ac445452389921eac3d088d911ba234c275c51129ea1f4c14b44c980f601fc99a90ff126d08f63c8897712c6253c258807700f601fc27482250f621d4c69d806b047a230c32387b728f20cb428791af109508f64bd88c3129e18fc03d807f0962148c27587ab0f2a1e842648917019a103c8b7823d052d1e463c884748837106c49347918d7253c23abc07f00f2398470f4475913a01ec03e84750032006c498949711d111d644e847510e5168e3c793f888eb01e462588c8820b218c594885c8133143420a8475013204122c0c89727610efe465822487333d0474243218eae0aca0b8cd211be9047e012827b01810416043975e8183173cb5f85d280731a04341948a805f1ae4199802f065a00e4039920d111a0044126901f111a06747ef825320d100e64b88c49023e00bc19686b9073216cc330849d020a03040668171008e271401c8a1682e3526c08887910e8205c45ae8c5d0c8a0c24b2d417186423cacb2185a28183030435c802f065a047c6248971073216cc3308105093a05c40238039140627e44c997a72a7d00e6121840f203e00e486a41718612191424e81212af20efc121891b06561d0c40f817114dd0efe6228f3502224a5c76440c18d7200bc196811f189225c41cc85b30cc2041424e80c116be55e44e340c1989225c424e811f005e0cb41df8047081e03021dfc11f189255e45aa8b570b225e9ca4d4105893a073411281050b020efc55886cb15651606abc8af0877f073409081cd1bba5f9c79a8069113e2bd2082c1cd156a2c2c09082431e6a041480f439992e23124017832d093a0c14023839910e215f48b693d702620efa1ccc02f065a31244b8849d060a011c2c0916d2a524f5c098824d073120be6ef902104b241aa1dfc02f1b0e0efc48e45a386661084b9e4039807219242d1866c90232bc462288ef16bd03064de80c1137d202e1c0835881e70d9c0794807af22365236ec227000a0aaa33ac72922424cba262c0b324a50e666c383bf1b290c961bd8d6c864301a46ac42098cee040208fc11f005e0cb435c80bd041219b43248b1514162e0c19283090b8601a41718a94841331241b4931b023e0da4017832d0b8e12742d980bd162a282c5c1806906120b8c6ee80f31529047e017832d0d72161c05e811f064a198400c8d91041225c4034843f049a0c82192c369005e0cb435c8d5122420c9424e850b040a50746368398864b0c14a4993b721950c1619291cd2e95082608f8369005e0cb400c80f312e212746ee411f86d24c6c1b486b9005e161c88e80bd065a047c1048069093a13145208243060913162de8231098a090ca9693ce898b18bc5b382e905c618646df4321808e16cc24e901f048626fc4de89c3138a159c45489ca860b407c6ee969b0db908a633b97ea8413270448d899683935e8408884ad100d055e7f382551bd1047e08f8d5116321ae43368625156e090c2c385b90bbe35b41b6837b15965b7c6688e9b04a205f481892671e765364816411f956e090c2c385b3023e3bb412882292d362c64b6f83050391047e55b824306d21ae488e8369263616aa017c11f005e44e40ab8ab715822ac41048ea710221e84a7a8ab48413047c55b9139158200bc55897e7044a103cb0b83210412140cbfc81cd2ffe01a46eb4209823e143c28c82090449047e0ab89052c2e047c8e684c5005e202c89c86750b21202e35c802f1702226428a94f116fd19d62079090898b00bc35c86752c2e238c262456fa1aa43b42c9901e898b00bc89c84c5170d047e0ab9139023e2e1c01784c5ac2e164420797472121047e0ab862f005e047c2b797e706d2131208fc6b90cea00bc2ef8157023e16ccb0b913916e616444058b6707ea422c8428bdb2e35202e2c1822d101629049459801170250545bf480ba0722fca262c02f0bbe1ae433a85b30ce218c426285d92fae1a1c2848a448adf1ae4b0b913906ce160c2b7945f2c065d0a2b7c367196e3c049de83d123de0f22262c6772a021f14405415791d600ba01cc42108460094b5d402f8d7219d42d9961702ae241401780391722) (ReplayFast.packedGroup 6 0x1ec03c8e0f1c1a17f46ff417b80f601e49d98e0900f601e43358e00813f000403d80791c0e3dac5d88f570bfa3da403d8f650cd63d7202fc07b00f201f4480897b00d621b427593a88093012402f809f218e172c07dc89b00f601f410f409f80be012400086b1013e03ec03e807b1e9a226c0d08bb11e863d2c1ce8861119e050ea54888081f70124000809f0d4a173a04fd4df0c8e172c6a281dd0a7622e202fc04929a63de46f681d5071d012635880010092017c03f807b00fa3d3c000809f22fa088c7a28d431e9201245d880fa813f0004024807b00fe01f46a2809f1e9e350c16b8f4904462ec47a280fb84a63d5204fc00100921ac402fc19703321a1a024c6471c0a01247bc87112e1d0126358864700f201fc03e8e2d1c0a45f445c822b2a76397c73592d708d6395417e8df7098e5c9471b40018002017c00d82b10092381404f8f79218e57f41a881092819027e04f80010092381403c807f00fa38b400d80fb1c96578c1da40fb80fe012403c800101f6398c02f801b05620c8472f40fb800201e403f804900363814b108e4b013e017c0c68df70562397c10684c71caa4afc75f807900fe01f4b338e2c813f017c00d800100920ac40a1807900fe031c702818d1bee397c7b68e4b013e12540e58e54813f01fc03c8e5f0642398a024c2b10036017c00080790092031c06294df092212341ca817b013e06349aa855b0c5219242d1829704a2182c41440498562006c02f80010092226c0bd80fb0c8e5ff47bc8351302d03ee1b5889b298e01e403e96211c520abca2b923d01f50abe03e8079113606346f78e2f225a38ac0e5c4c7041903ee8e1802301f648ac4b9844a82f70ac400d90c7072201e4000807d1c620ac48638e2f0036017c1908e2880930ac400d805f000201e42e590c7009219241c882971cba094404f8829031a1322024c2b10036017c2e590c700924d9c04f93550ab618a204fc2b1218e006c02f800100f601e47058e0f0642380a024c2b10036172c863800106d601ec03c809f0a1a58940248e0b1c1e06c4701868b021a0aba024c36b04725ba40008077039605ec26c802700925202264c60b0b45027e15890c70036017c000912d0896008c264818d2bfa168c305871f013e240238fc71f0f76151a305c20d00f20c8472d84c71bf5168e03c8e4f1c9237cc263894f12be14544a544c98562431c00d805f000201ec03c8e0b1c1e0c841c88e0286431a2c106897b0a2225ba158c05f000201ec03c807d0562075c0ee8e051bfa172c6a285388563017c00d80012b1a4534702809ba6aa1c44314405f80be026a157c8ed0992228204dc01906d6026c13dc6b12979026e283800106d6026c0d78e0500f601e422391bd1c0d027e86d897a8137027caa080b50166141c0c1800100ee168c679844901360abc13d80270562012402585828563112403b8507223e494450642af86d60ac415787292e2d026e67984490a0e0dac9af811b2c9e0c8413d96e9225e026c15845a386d600040bf923f0a0e01dc03f807900fa188c31384f91c5a392c72f827b259e08342d1885102364d7a2d1c07f00f237dc263959f1ca9083647e895f06e6237204fc00102fe141c88f8077041a004404f84f91a6e17347e38297049a01e403f860b0ead027e03b80010a0e08340bf836b013e046c2d185cf0b9a09e4223935e8c17199c72045a39f8e39f422385cb225e0aba106c18302fe0dac1068027064209ecb7496031f8e3c02106c18302fe0094a5b97da813f060c0bf850700020dac10681b30e520accc0c8302813719248d94001813e000404d836b00f601fc21f88c12bbe168c15185832b924eb46bb8f4904aa3d122d1c07b00fa174c10fd3b31ea1029e2d193a4814b1e3468a40a3919e34ec440409f81360a1c04f80a3014a029c03d807f00fa20fc423801b0f0e2404496896300d6175c9d4821f0ea2182c9a8478780f601fc03c807d0e3e1e1c411884f11e5211e4bd8847126520fe000809b0a0e20fc1b5807b00fe01f47b18f51053e172ca5e8f571ed617f47ae86671ed120fe9d9957f2c1120ee03d807d11e6233c2eb8ddb1101000641f800102fe024404b85cd0ba609ec69c964e800320fc41d86b1031e064404d828700f601fc03c807d10960634000871f0f0e208c4798933109f235c494918d27511c7e03d807d24061c7c47f896f2752238238fd2030f4e01ec03f807d271a13a49c288ec8003027c00080a3014a029c03d807f120224b44bd896300d6175c10f862d19ee33a438f8ce4909720fca39484780f601fc03c896f12be208c9a79242907f20ec358883f0546074241fc09701364e9c2c1483b8332447a1c9c889072520a67118e6f0b2639621c9c23d07251ec6345887505da24321c9c3931102216498d836510fa1ec4445439390520e4c98d445580f201f438943938d6e0d9422a878b0a1e20ec41f8333072520fe3c5850f0d6e34ec3a687a1107e23f447888f729ea0ccc14b483f80f201f43c8483b80f601fc03e886110ca21a442e885b1a7619143a895d70f5e21d499a805b10d520ce42d863f2bad11e646788a72a8623b222ac3650a1611541b2847887270d9446988dd00f601e414b8393081e395c0cb8f609053142c267931b06ca115423c888a88ab1154440885910fa1ec633d862d00f201f43d6c7130bb2)))) (q (q (ReplayFast.packedGroup 6 0x1ec510805b143227ec03e8115039a0e6c317801b1336176c0518313066e141c1b2818509aa4c440ef8170814701ec510805b09aa01ec510807d022a016c0e6839b12ca272419b810d1a421da203ec07b144201f400c899b0cf60cec0e6862f0886542cb9985dd2836559a03ec9fb039a01f44cd85db28a249dc11687d70afe16cc881407d86765dfc03e407f821a066a03dc07b05161a241cd807f0d7a4d8a03fc2f100f60a2c0e688551392000c771929880fb0734283821306d6260c4fd407b86e6073418592c5133601ec10989fa80f7175c0e6862f08ed01e6316867e80ef0ba48a3405f881a104c05e40498a3a179c37a40018092000402f87ed0b82441490d88cc80930124000805f0fda3bac14b807700f201f448782f1220a465c43c885b0c26029203bc05f0fda000403b9105114d01de02f87ed0e860004024807d00ee18e4b2b894d04b6194203bc05f0fda000403b80a70ca101de2e0800080bf01dc03d874b0032221c69d805e80f703ec116807f014601ea03fc72b009201e403e886505ce0a4a03dc86310b201fc03d87a9266a21ac3a58d3b0312217207dc7a90e96000403d807f0016063c051c07901f6012203bc001089a01dc00587370e5608b4082816a80ef1134051822d00ed028e005800080ef11343a5873700ee431469d801b114d01de3d4874b009201dc03e88790146440415e887c820b01e403e919c809300040249197000218e4053c6371175028e03d807f014d01263f687a90f121d2c024807b00fe04140c686b50036028c6c88d3b014d063608287eb221206342ee819110f22284433801b10f9064608287ed0f121d2c69d801b0145063608287ed0e9606443f6874b1a761e240c6419180f601f443c88a126d20d1c43e418da6d2028a0b5c16b10b5041603d80010fda1ea43a5807f020a216c0c6800b031f21644328d3b266a21740c4886a831b1fb439b822d02d7431442c41058bb21fb4395937e814700649d288d680932204455800100ee01ec03f807900fa012443085d926ea1cb43a687ab0532028c116800b0b82160cabb88f702224cd441b834511fd0126000807b00fa006c00c88cf0092002a053c893266a222a052c23129a1017e00d88d6809308b4728400188ea08f403f839300020124053805f1652029443589290bb624e47e18912814b012402f8b29000201ec03f8679020a18bc052885b1162063445a41058cf201ec03f8859110e222c2ed841a814b012402f8001165219e405288651246176ca9b40a58c5e19e419d807b00fe4cd43d587af230a1ffc9e785d70209017e052800100be25ec43688c314e2089202fc001014a029c0b58cdd00bd06362ed8efa82d721ac45f889302d60c24962417b85da1fa202fc07900fa017c0bd8875114218bc3d6405f80f601fc466885b00be21e20bdc37700f601fc9c692192c6d05ae45f837712dd050e0888b58814f01241b2827b009200040c480a5028621d442c88630cee18bc053414380fe01e403e81430bb21c4c398878f104624cc443862f1a29050e03c807d09610296000804910c2050c47f818911e6176c440862f26c61ac448680a52749050e455800110c201ec03f888111ee4cd4ac587aa813f19e4297405f8a5e1ebc9c6404980be0124000807f00f201f41c8809f0286217447688a706ee40f472582ed20aa0b2c92441438002012404f807b00f201f40a18875119a0dbc275834082870004024809f00f601f49d48753102e050c46195e71175050e03d807d27521d4c40b874f0e5e1154436931f10d1027e03d88cf121a240445587e70ea6205c34888fc80bf01ec02f850f013e050c46788ab0fce48ccb5541438002017c287809f028601240bd8478828701ec03e883310b903ee03e872b0e25027e000804901f5017e024800101f601f404f805f0092050c4678391114e0ddc81f41438002012402f807d02d601ec0c6863d2bae050a0c6c8fd0092000402f816b02f70dcc0c6416b80f601f4430885d106621d202fc049000205ec0b5805f10da1464434405f800201240bd816b00be01ac28c88dc80bf0124000805f000201240bd816b0a2a01ec03e83430e9e1e340c688ff08864e94479418d80f601f41a1874f0e5e01e4389416b80f601e403e890d10ea05ac476417b80920004106817b0a32017a0bdc87511da01ec03e94a9114105ae275834281f701e403e890d10ea23b43c888a0813f012404f80010b96350c07d817b031a05ac95882971cba16ba0b5c19703321a1c2e58bb1031e3dbc33286590cce05ac95181910166030c13f93e10ab618a408380991f6220ea0c8cd43277625e20c6c0fb02f601e4733417b8b96027c242800113d612740bd84a481f7000404f804901f606440e589eb090a156c0c686492f12231a0c6cf6f0b961274a85818d064239742d141cb832203ec000809f05fa00040248f6f00f238e43d88e4c8323000404f819703324ecc0e5868682d7063c0c895f702d62ea4a85818c8397172c5d88d4303961994334865b275e453c1af829683975b64333909e81f703ec04f417b8166542c79340fb80f20004024805f0b9603ec6708cdf02f6146443493fd11f905ee48693fd10e903ee00085cb1a86065c0cc93b30d0e43b4332865b21e24ebc14b8e5d0059027e07d85cb01f6000404f817b059642720bdc17b2766) (q (ReplayFast.packedGroup 6 0xc6e88d8d6282e30c840b841c1888241920b8c16d0c8e5624913832f0b8e3bb40b889c3048a28420b8c16d1dda05c4031973b0d62191c44f81c106360d0a0e0c1c115710c860b6864700c6116c19081cd16221b6458e85c3081e2ae4776883d04890c86017806302da191c22d8321140e1b64508973b0b86103c50889c31dda0d061218340864305b4323845b02da00bc03186d92e760c841a1cb7517162dfc08885c300d2103c1a1866b1d6251a46de43439bb251a47634341800e19ac80e432180c605b4b9d86b10c8e227c776831b192205c465685c300d2044433582431d4651a46d3431b8612048418d8111103e1c14b9c431b9932090c2078efc857b16f41d2419b805e5622031c2bd0336018a16bd0c52e61066e57695b700362ed418585c1232e3efc3f6810d0e6e1d2c18b822d0336002a031c16d00c63162165c2ed303d0b1694690fa857b05b453985d900c6316402c96a1286e2d6a158d2131f022ce2157c5b917e50a660c8803507bd07061228b1c833f090c1788a4f19f233fc2ee8d6280c7018c5ad819f1182315a0cfcaed05e24bbc48d88d11769018e3238bf5033e116c36c806318ad067e0e08bf480c72fd401789ef053219ac5ad8aed188204442c385b91236090c7768ea314e651a494b915f1b4e3c140cf8063117a3e0a14ccb5b0d621f4c2988c56838300bc36c84d318ae0cb40e0969b048a2d6a14bc2e905e229920b6cc5b02da331c2e286570fda1cdc5c78297045a43145904297971e05b466385c50cae1fb439b800b16424f3c00c8a9e84af170c171416d82da2c8412b8a15193a044465884ab05a608b475f83ef0635095e0b6825704f70cb4b9b4257984e095c17884cf0b8605b42e386952ade414caee90a284af05b412b86b70665095e0178c2702da170c17882570b8e41c212bc16d0b8600bcb7a85c721d505b612b816d005e1ae4590866b198a2e3c48d8245130a2a7a0b6cb2102da33142de827a851b0e246da427b942a309c178827b198218bc14693b117c20a4e1b2931a851b17644448a9e84f754d440c876284af05b45c78a15198a090cb86861482db33142de816d19821adc267802f171e309c12182f12f2240a47f8800705fa498cb62882d2c061984898966926d2530411ecef7089505b60b68257198a16f454f82e90bb2181c3ec877b0a8a32c420790f708620fbc0309747047a5b4c424425782da15146628cb1081e5d1c11e8019093908f686a866b211d05b66588545198a16f420797e121ae15f424e845d08d2119c0b69668817f07942b08111017d087e71394b3051a3f12044c08904b209948144089af7a41c201ec03d01ca428a01ec0011a8e391c03a913323da04dc01e8fd91d6e08f4856821f212a11fc04486e30e3242a40a781611e363bcc7cd80f1098e033c1478d7b03d21bac829828707360ad417d421fa266004c10f915a847b01d46a393172266003c01e90a32152058416291ad035214346d481d7238613dc2394089826e1bfc854814f01123c6a10fc487214508361b386b9043e0f4417c820d23da15fa10fd44b0d720d9c11e893d23ca087c11ec02f02c24abc2bf420d841a087e17b82f906ce1ae4a25893d22e6095c9c88f00841b0d9c35c944b127a47920fbd7910489072e5c2891b152d06465c6891b1539063e33c862f0ffe1ebc921817306b2063652c891b167d05ae4208224822b17342768686814f186c35a80a707924fcc1e581f901ce374ca3585532f65029e32586b5127a029c28786ad07960f2407393f3022a07dcbd541158c96191c00381150b82191c32585c92ef904561ef97f10782144408a40a78d6a0f2c325893d014d04561228b84814f05ac05381df0c9618c408a92d91965045635a86470c9604520b8ccad048a2dfa053c16b03be192c05384a71712091465e40a783be05ac70982250d6a191c32585c90afe029c1168fa1172105ae35a86470c960f7c08ac5c9014f001c325857d022a3b641af869f014d04568a1841f014f42b42c6909280fb191c32596c880f7073405380090cf601ec4f4862f12e2286408a89fb0032313c4cd8a210bb214bc3d78a0502d615fc2d994030bba01f20b5c1cd014e002408a89fb0032266c2ec807b13d2313c3178a2127464614b674115839a029c0048105861619ec31785d70f92461480a80fb8bae160c2bf83ef0b662134a619402814f01ec4f481cd139203ec00d899b006a029a07dca2101f627ec2eb81cd139218bc9d19185279e006c4cd40fb939203ec51086770036266c2ec9537039903ee03d8c4f13d1029e48d83de81470e141b486b51f8209f466c936901220d6c0eb97aa80fb542c2e68a13086a3a5203dc07b142619e40e6839b0c5e01f44fd80a30516175caa6867f230a1ccc053857f045a0c5c183801b133650b487d836d04de1742053c5b300f601f40e6862f142619e44fd85d70f8a1f5c051828b05e2028430091671335029618385d0814701ec03e89fb14262814051822d0b060fbc27a40a380fa27ecb1881cc80fb00644cd85d900fa002403d81cd28a208b42c183ef096501f61b2807b14260734502807d014600644cd40a38cf218bc82f852f06da1ebc1ad81732f3a4cd203ec07b14260d9433c81cd0c5e2154137827d13361764176911520be08b41b685832ef60ffc85c407b80f6288403e81152d82) (ReplayFast.packedGroup 6 0x250cbc882450662028c5e896c9045a51442eb801918e10456bdd95f881530c846a6402d805a192c35a85e90d520ebc1d582010c961ad42f485d501525e6473840339c4e087c70b8e32805b1ad40168647006617346a290c729be0e141d58115047900ce0f7802d040e148a016c1ef093a01b41ef85c90afe15f443891cd005a07cc10097b8805b00b401941ef83f2082cbdc85cd27e6016c35a81ef22be0bd435486ad30361c2c9e386a483df154ca3090c70b9101b635a864f0716457c053928b00da154c0fc820b2f7202a448885cc80db0e2c8af80a700da08cc94586b506ce105c2318e9f0b6102ae05581ee88c70e2c053864f0b924a2c37a8463273211d2231c6b50716029c32785c922be01b49458367082e0f3417c9391299215f2053c0a7045a118a053c0a70b821bd420b86570fda1cdc909806b1f422cdc6918b38814f170411280a729ba465c3f986cf0fea1f0c7f28417189e2be4a62968c88c7105cbcd838287675b6c9aa903a814f193c32595230c960e0c2bd80a70c9e170426883b31f2e43aa1d9c6b50c960e0c05380710b821b0c1d986ad2bba43aa1d9c3ad0765029e32793c70716192c1c18367014e17342be915f08c608cc8b687708deb006c1c5c38b0dea00d41c146f58dea105c388d32f26e62824a1e438b8d6a1bd44b8838b0c9e0e14a3c84171e16458417f46f592e21bd2053c6a10c9e1ad405383cd040e0cd237ac6f5189e002c20b918f23965ae237ac6250c9e354c6f893c72bc11bb60d7947703651bae35584970d511b8e90297828dbb00f4b7846db8c9e134223ac57d08ea5034a3085cc8d87193ca7f46bfa83e3e74be6463da18a484c5994275ae020e1c31e82748d4b472c2bf4695a8a22e8a32cc519064d00b6016858b0b12405a0e3c1c708a917b61218abe8b23164455845978b2e1fb48644597803218ac57f85d700364fec568456780322db21c3c597162a0e1c1ef800b045a3e845c143878b2e31dc2b38387045a2c542eb945100362f5a1c3c57f0bda095c60d8b150c5e165c63b85b305e236fc68383871a3d17b62bf856706d6095c60d8b150c5e165c63b85b30cce52f41788cad0cf236fa2cbc0190acd16061bb83090eca1cfc369839f27c643122b3ca951706095c60d82e70bb22c5431793cf04620c248c2870121f20b1473a836d17ae09bc2cb8cac85c716046fa42578cb22c542f6802f05c6133c50580bd00d2159c12b8a948acf22242f642e38bda0b8c65c8659162a18bc33b8567152a52b49f845678bda1ae48ae850719261a5463b85ed05c632e46598cad0ace02f234acc490bd9196658a8309170517b61ef8b150cb22a541b386951966574465686790b824a2c005822d0bda31da34acb1507be324c1cd89510cb22a543bb91970fe61fd436787c3003231dc005822d1f3a04442e0847285c700bc58a80bd0d2a32cc02d84cf195a282c649811100d22e0c2e194bb06120b8c5eb801b15291a562a28647005e2c5431786b512ae02242d9866b0f6e2f5c33d8411300e2a54b208c768d232c5431780bd0b860bc49d886790a0e32b232cc64f17060f7cadf8b148c7b401c80646158cce19a46f345d1845a0b4a2ccc36526090eee30a8c11168e090c31e8bff0c2a30445f883bb182a5fd43ec87cd168e190c2ef85b70b32302a1ddcbf10c7a16f46098615182216dc5a3864715b63bb4121891b048a298432c866b0d221a541c388a518165cec20785d10a664e7c1dd857b2025174632386b1218e4ab42e897b88d2b16f4609861518222fc4605973b123d1a4630a8c1115b62d1c12185bd18263bb4b59863d17fe175c24e8cff06711966913849d204518f630a8c11003229845a3891b15b516f65a38adb06121854608864f0b79187e1b290b88c2b1b646098b4717e216fc30a8adb0c373e04abb822d021a5c8c005461595b6298436c8c13168e18e45f885bf2e5d182e31390408c03171c32492268bcf50042d445db8d2a1f4a2e8c0df25d116f62c38c130b923bac3f68737222e0c5a2d1d36928be2e5a2c6d1530c3e4e1a2b0d71f155d0226323955f22e5007e044801e8aa306ec15d80f901571c6c055453b87f64932298c5d9146d14bebbd800a89ef0d940c2966f0a0e522a27ad2852a5d13ae268973c89b3544c154930e8993151c11244b3945211b451244b1958e11b456144a78bb2320a23cc2351c7a002a23ad16d2a520c521bdcaf506f62b12000c001258d11ce00091d687bb00041ee446b80021ed2234c00123b50bae00082ea88cf00042a8445580021baa055c0010155110600086ec883f00043c0441b80021b0a209cd832109103617482f114d90cf67a99033067a411a1e4cf5b1eb210a46ba43b597b6602c24589252ddd068e29981a2874b21c436e4395952e1764176862f0f961b3c30385c301790e4e2ec93fd0f9603ec2ee872f045a1b6a19cc7c9067203ea1c4c6cf2fa50d7e1a9949486a30bc43eb9824868b18bc2e18344868f03948e4856c868b0ba447d434394ca55f454c41d783aa075c7bc43218cd6544a0b8c32102da1ac43238171099e1a34199973b1dda0d0c1a28347052e0d44031918915362c742d9830904620b8c98e857b1f950d461908347052e05b435884cf0666018c5c5840f0d7d0d1e0b686b110890d1660b8b7f195a0bc4ac3434382da1ac4190884505f9))) (q (ReplayFast.packedGroup 6 0x27c31f87af0daa311a11ecaf3047a0ac413f9212856318bc02c822d003203ec61e427f8c422bcc31780590e7108f62088a78843f04842f0421b8bae4fe43e587c30d9e5bca105c643242e469c8c841f984361b64196820b0c8e1b6435c80890b66033410f81f9160a313c317980718d1087e5858c4f0c5e601c63741f9819a1ae432386d9301e02242d9832d081e3464a9e88ad03f1086e323832d241e1ae433d805917961b64c078d1b179d082e6228eed048a2d5a0fcc6b90c8e1b64c0793f3065a423c4f5831b20963bb42fd8245212e28fc2f783cf1ef906fe1218a228323193c1c185c90a750606286809329fa06ba08fc3112e25029e286817d01060d94026967d29fa5eacaac40a38a1a0604041836507aa0a0c1aa86e3004d01f604183650016160c1ea83ff05060d4c7f04045808a006c03b806d0ff60d942be857f07f65814af0924d0b9e0d744c485ef07aa5222022c07d0c9e028c03b811f008a110c9d597332d91011603e80770146047c0059733088e08b403693f30a0e4cbc022801122a2088c11084f309f2173c77885f11b56064408687291e1206fc0d7868300da07d48cb86bf0b82403c05341bf821a36ac3278331000e0bf404e897f259207d435f85612be633d20c8d52b0d064ab435580b12edd011699787e3046e0c54022862909e613e401c9380823f4fcc283836b1b22006423c800b0466593c99b8699062a173c2e694d301fa2eca03ec64f00da082c03e80190016047c19891e1045a001c2d88191037e1fcc3f586cf0e8207e42e084b10ac2175c559895915fd07e63f687370fde18ac31e954d05ad064603e8019023e082c8f085b100da002c11681f90b7a54649a191970b82064457b41f9801608b40fc8fa10b8252ba0fcca51283e184431a9491031e2cf203ec5c10cae01f43f687930e6e028c34480cd00d605ac33d822d0b060fbc29580630dca2a6203ec6570fee1d943f986cf0fde01b4315807d0b7a086c73a81f90bb25ca451f421ba2062a2203ec6570fda1e4c39b806d04161a2410d806300fa160c1f786d114fa12ec26086110bb21d1c5218a551c7e299203ec06d045a4eec1588ef1292201f210dc7ed0f2614ac1f7858300ee1c42105c0770be2517c2e7827f24b9081e11292cb00d507e68818a52815f17bc10d40a38146016c036807703f256dc1038651043e082c359805b015d087e359805b169639e4521420b80b63ab403695b70ca21fdc3b2972d14aa5ca4532420780b61a242df806283f3082c0368ead0cf207e42de941f0bb228fc52993750ebe5ca20fcc20b0cf2507c75685d903f216cc2df85b51b8e29da0fcc20b00da3ab402d80770ca21fb43c9852b07de160c1169373304e081c0fc420b9d5a01b431586370c72529c6d58a41166e3dd42ec82ed1d1102be9e28ade814f01dc51583ba80fb029c56f407780ee01f410586470c9625c41ef97910bda02ba105c6310c8e192c036807d0d6601dc02d96c9108a07e60fc8ae315be28942da86792a3d07e611680a70cf2507c2ec8a311446090c91c40a7963a17fc516407780fa1acc02d864b0c8e18c403b81f9014e36a40f185c1040f3e8452896a5285614c20fcc07700fa1acc422800b045a07d67d097d7268501de323807d00b601dc32586b30b9215f42bf83fb2992211492641cb8b921daa053c07d01471acc422407d80fa028c0fa8631232e1fb439b80a7001608b486297952685029e03e80a7014618c42de80cd0c96072c0fc85b50b7e31120fcd1970fe61b3ca97910303f2144400c8a8883f3006454341f580fa029c0518631232e16f4066864b160a2c2c2da819115ee072c58385110e8e2ba20c8c7f30d9e11b2051c6310c8e01f405391970fe61b3c3f681911c6a07d405185d70f8a19ec2e097d305d212c400d84b28147002c11686310c96465c3f587410fe61b3c3f6872b15fe2acc56c85b5052a28a40518959158d07d60c8807d0c62465c3f6879303f207d425d41f9801608b478e87ec83ef1cdc3c984bb1dbe43120c8c6310c9601f405391970fe61b3c3f68793039606441f7852b22de32b460b85b52206006454941f587de06420f7c02d093d072e311950b0d3e4db203ec64700fa192c1ef85b90bda13442e4970d20510646323864b2a45028e31293530d424da203ec6470c960f7c051807d1726246c55180190322006c03541918c8e32d42558c870bae063e33d94511dbe434a03ec0a30c8e192c1ef807703de01f40e5978d0956063c0c690d307de5e347719450831f191cbc6864b07be072c312833b0a2e0d940c8851103ea0cc4bd182fd031e1a8c82841f58676191cbc6864b07be072c3128385031d01f60f780770146191c71a801b050e191c32583df0c4601f46c886970d6a33cc19884350b7207d40fb8b6e83eb175c0fc8df51a824fe49d886c903ea146c3c782f107f2137c41142018bae0ce203ec64704022dbc63c8c81178e0c2403e822d062e1cd439e91850f4e1f0c16182c921fd0806323864b07be16e434481f92fe61b2c03141f98bae0ce45c241ef8cf219ec0f7801b0cf6191c32583df2ec62cfcbc88d912a0a09120f7c6470c960f7c0c88517031901de32380770032313c19897a3107101de323864b07be38d4bc896c9045a006403b8c4f0c1101de52485b90bb201da051c6470c960f7c5bd891b151e) (q (ReplayFast.packedGroup 6 0x40458f409f813e15f42d98019153a17645c68b1f05d250cc9e7409f808e006454e809f07de07dc5ef85c304f625c458f8231017d09ee64d862d0bb219dc65f87ff2fba15648699403276247c43bf81bd0bca0bbc1ee842e817f02fc58f41f7808e170c200896b07fe187c1b6827b03ee0f7a13dc40112d60ffc30f836d00322a742ec809f0a1a1dd413d838105ea46045c6969f0c7e533cb31427b80322a74a998b1f00322a7461282ed013e4a645c641f7993618b400c8a9d0bb209ec04f40bf984a0bb44c0409f82da027c19386b322422a7458f8bdf189e30941718b8c813f05b404f807b19362c7c6d486b50d66309405f8cbe813f006418783271b5205b44b581f70d361a6404f41f78b9a5b1c2e7409f864e05b403196a1197e36a435a8c25153a0ce430b82ed0bb2326c58f93eb013e181c3eb81f717190ce617685d920be47c49d8836d0a1e4fac04f4327997e05b403b96a12ec600646278a9d184a176482f93fd1a0647c2187cb8d02da1acc6d48bdf22422a7458f82e3184a0da4b4342e38bb20bb41b7894d21f20e7c137822d0ec2173ca0d935c83db07b45b442c9808a32fc178820b0e02174465e427b8c765d820fcc1f9019908e68448dc50852424a117c077241d07e61968c912e6e32640fc97e702d907b65e092ef18fd04f633b81ec817b1dd411c86fb0b9d027e2db85bf07bd0226072967680df5944994856280b341dc023857b20ea10a483c929f1b71011e0378971008e01bc300809e808f04f45af813d17f2022409e8c4500b2011c088911101790166044805900de027c3c5850f064d0166044806f027a027c1d48c650c8e08bc5fc92270b66027c09e806f0c5e01640e4888914ed08be037813d0752319404f864708b60b22044c09f00de04f4578808915ea17cc2e3822e811302f4574809f027a2bc403780890a12054a044c089095618b4558863f0d1201bc04f8e9d15ae1664562827b008e5a5c3a186d30e961f9440b860e84f7027c037878b0a1e139a044cab10d1204f4578809f0c9201bc35b90b308b60dec5628047061e1534a788aec80df027c171806f04f6027c291806f80de2b5c3178b4305c6027c02c82d3045a426c2ec85d714ba00645f7406f811201bc57a8339011201bc5b1830905c6027c02c944d05a50ce62eb83ab0c0501be19c82e30c7e027c32482f100de17742e385e6867302242c8427784ee17ec94c42e3827a2d7c04482e3067204f404f802f18ca18fc269809f027a317463294f106d2149462b836d2d250ce609e8af1011204f463280bd16be317432c8bf885c7022409e8c6518ba02f428c809f16be1ae45fc832715e1022604f88c1027a02245fc8b5f05e204f462e813d15e218bc04f80590202086c53b97fd1875022604f86b1027a01641d48af118ba18bc1d78047065a022419c85b306ce313c61d85d705c50ebe04f94ed005d0ea636c809e8673027c09e80590db22bc45af810114ed063e2c38966827b063c19c813d00362ef41d483ab803230fa1d4caf500b203ea0c7c339031e006c1d4418f8672006c04f86b90672063c2eb85df29e221146248c39079e30d419283fc831f027c0c783af0d720eaca7897e915d90f3ebf48bb4875f59ec1d5c62f031e5f3c05e418f8672027c444818e875304f45ce8d6d027a16420c7c18f027a2fdc41883770b21063e19c83a9019a089404f86b929e2006c62a806b095a063a1d4c09f11120ce604f833907360ea417683ab05fa16e41148d051a2219ac68643ab86720ea4176813d00b216e40508af487530ce409e8a7b1f5220c21c5c5df2a890ce6bf18339144e04f41148af486730ce42dc85a10716027c017897109a50e2e04f813d14f600bc26780bd2fce29d219ccad714ba04f45fe813f8c5e08a209ec13d013e0164bf1813f06722d0c51d85d920be1f141b687d71a8a17741574339827a04fc04f85871dda231417e85b904863fcc003866b1fe107262ec9598827f006c04f86b1108a0064bf1813d0c8e016409f8b4316ae2d545ae82f1104d04fe02c81c905e24bbc09f8201175d072609e805915ae08045f7413f85e24bbc00d8ac4827b25c404f836908ae1a2435894f100c6313c01697e30b0e0164776813d065a001c9f2824305be2d7410d8b54827b161c04f8eed005a16e401780470392090c122813d0cd658347c1813f1b4d072604f864715622d745ab81c916a904f62c38eed0486091419c866b28d24a5c09e4339848609143358ea286430ba4050431b860e4fc2164c0bd1022011a139d1ff04e50ac67ce811129b509fe5f988832a1d027e158809f04fe0c6a158c09f05620c6c31c80450b8219443f687eb0fee1d2c88482c90642160453d4321813e0ac418d80450b8218e432887f70eca0e6c00d8b9d242d0c6e02285908563027c15885c1220a09fc18d8ad70c36297218dc7eb22121fb43a5809f00da0b247c0822d0016160c1f7801914f629bc32a80bc8593289c57a801b158a0ea443342b18b2201b45a1427f8bb20164a12409f813e2bca11ec62f09e1027e310809f17f6016411e836b04fe2eeca37887e84ff006c11ec09f0dae29e41188621013e2fec31780590cfe514482f91150e7e2eec1b6826f014a0c5a07dc62f0bae608407d409f847a2eec4b88c5f0c422bcc317805900362d8453c8201187a06246278c5918ce) (ReplayFast.packedGroup 6 0x5b432386b116524ab2085c04700c600dc04f8b4b182e042c61197e7081e05b432386b1301e0454a5a410b813e171c0318037008e2d2c2e18d3115be0404532801902a5018e0858063026e148c04f40638216027c03181f913fe018e0a0810b00c6027c35c8369008e2e244e181fd065a2dfc1e8953f0fb60b7c3cb879302da1b3c3de96f28283018c085844d013e00bc1b48047028212740b881cd0b8605dc3358d31068a26640a983a52b2e28420bbc09f0d720da40c787d3142105c604f86b906d20cb40c787d304ad050603180470216027c35c802f06d254fc269879703fa0cb436783d105be018c093c4bd008d042e031809f008e1bdc08589c3039a27fc503953f0f361cfc9e795d91331042e04f86f70a160da4017810b040a0b84023812716ea0504648412780c6011c1fa8171013e1bdc08894eb0f36049c38395d9008e0bbcb9c4171813e1bdc2858369005e042c10282e1008e2ae4588814180d204846b3866b0b8635c2093c11104623842031c09f024e1bdc0b88b6915f631ac63a89f706120444090881f0e0a018c0a041719892027a093c09f1892049a0a1d513008d049e0938bc10cf6011c04f802f15f612745b485c3068a29fc21f8153049a31fc12282430cd6408a093c09f0d7236a463e892b005e0da42698c75065a14943db836d253a05b2031d75b008d00de0a1812700c600dc023809f0c92171c3468d510a7253642e190f2828700dc04f8b1d02e205b4358814282e300dcb0e8ab8828700dc5888047163a103c093809f1572191cc078eed2cc9049e03180371622011c04f8ab9099e0894166816d0c8e1ac42e18127163a0454c07840f0681049e01b809f00c6133c1128b1115720b34460816c80c700dc04f839b00c60894300803716222c1c2558047073605dc55c81210c8a027c58e8127081e05b426687a51bd5018e01b8b1115720e6c0bb8121013e15149ca81e500c62b3432386b11652227c57d849d19da175c67586cc80c705b41bb8037162253641234037806e018c1bb86770c5e027c11e905f04ee175c11682d3028600641058c7e82870e6c54d82970fd1018e01b829900c6027c0b6839b02860dacbfe93ff02a60e940b880cd195631f465e819f0ff105c6031809f02da5ff43588153223e0bc431781710bae609410d87d7033e1e4c348953f193105c600d81ec8287018c14c82f102da18bc1cd809f05fa050c0b8834504362a4c53f88c12f2214342379189153505c62e181708287018c0b6809f05922a641b682bd1a8a17a465e40378c5e0e6c01b816d00c60bc42e1814314860bf404f81c902e3344c683866b1a1d050e5ba809f2ffa2da42eb83f5304a1db43eb403796ea00dc04f8171148600645b485d71112050a0b8c09f0bb205c435b84cf0f160ccc2878b8b0b7225b20b8c5d916ea050e5c4832916fd00de0b88689037a0a1c01b8545028503de2db8046806f03dc01b817b813e1adc2ed833281ef06f40b880f7193205ec5ba40f7837a08c407b8111037a05c418e873b0d9e011c20c8b8b0bb216dc1c541bd837a078401bc171006e2e220f0c1bd02e203dc01b8b7515d62dfa0dec1bd152605c40de8a4306ee0c2407b91930e86207c54441bd9112027a0b8c17101ee027c0b6839b2b1206f404f806302da230426988891526049c54d41bd813e1ac45218845061d05c6143809f02e20bd2093c6470d62603c2db840f08a2087a07bc09f01ee2664093816d1386230448d8a10824f03dc4cc8a71138503de04f888901ee027c0b680632ffa27dc16b89fe81ef270c01bc30906ee049c0de89ff006e1d0c3ae880f273a45c41cf83a11ac24c7c15c851d08ce03dc0788e44806f0ddc33b862f0e6e1d2c3e290c5286200dc116810f03c20e7c16f829113320dac1558ee704fa00220f0c1e703c20c243af875b0ec61d1488487c3273a45c4788931f10560b1c22a4037a862043c8628037045a210c1bb863f0612027c49a962d11ce0e8428f82110ebe1d149ce8001095e50d42bb82d3142106f61bb804e824f0ddc4b080cd141e23bc79181110e6a1cdc09391090eba3c446b0839f07420b1c0de848301ae11aa17ac16d013e0e6c17a95aa861f027c358864716ea270c0918b88828718bc0b686770286176482f823d1f7a3b844e1414394862a244cc814315310bd6317839b0b660a5c17e832f209a341c76d93b11f0a17641a142ef948626640908a9285c70dcc43f42d78bae0fd43b68350853305c404f41f784620b9c3178986813f027c0fb82d7169644143f6873703ee027c56f93cf14ca006400d800b045a0a6216bc09f05ae01140b642d785e2027c2e0921b0fda1fcc3fb872b0d9e1d9491a82d71672006c521829504622ae216bc2f12d06027a14cc1f715be484c5d241f792e207dc04f806d02da18cc14c84f515310a6604f806d008e05b42df968483ef027c00c800b045a0a1c036816d0c66006c4b881f724361fb43f987eb0fea1e2436791090f860a641f588df178201ac2eb96892fa65f042f185dd0bca0bcc2e68435008e11642a383f70116147c370844085331fd43e1827ba9b213220fbc5c1013d02fe11682d6813f02fc00d8b1f17be5d8c04f80fb190102fe05f8b1f0d12018c54e81f72ec60d120fbc0bf163e0a6454e8c25017e027c64096a11d5a12741c983311a3d02febbb8a9d171a))))) (q (q (q (ReplayFast.packedGroup 6 0x175c060817b80361a52060c13d0c8e05043bc87bd0fae05c40bd8c1900b60a4c9b9925d239603020bdcc0102821f5c3de813d2e4a5bca0b8c5830afe0fbc2d9804702e22794034843282e304dc09e8c0102e2307c2bf85b30b0623e4a94817708e630620bbc6471112016c149925d299105c616983872fea011a0a0cadd0c5e04f460085d724ee1f145d186770cf2307c4a48036827b307431581410fde04f40b88c1f0cee0064b408a6282e3011460e413d980230740228c1f206e04f20a0cc1d008a4dda03fd213242a08b403f412580b600da02cc34b15b5000e03e80032356000c02c807d012a193c036d69d029e056c036929f1d6501b6086957080b301f40308045008e5aa4036929f00b101b632887f30efa0fbc2194059812a018c0ad814f00fa00fc89f854524f201c409b8045008e0504759876f23da032c03695cf00b241347ca8f152eae0e74092414182be00f2036d3e500d9018eb4e807c8007000c854804700fa15ec0af930e800701f4116804700c605dc3f68737000605c4066921302823e849a18b350bae1764aa78b65147e521401b4171845a01140bb87ed0e6e484cb54816d0d0a3e8459a959106c616f42fa8a3e82db0aa426c857b2de1000e03e822d00c605dc3f6873724261fac3ce84050db63e040228b7d116e2cd45b9897106ca5a441548037000605b2031c06302be01f4031857b045a195c3f6817b021e044c0868737012a011ca8986db0a8a15542b2819f0472059c1f9933b02e2420c1e4847f081214a20cfd8132a260434909856502ce3e4418b933b061a0f2420d870d2521018e03e80470afa0fec1f78171006e018c0cf96f1037a45b4a94849d284e140c39341bda7e646549e4978f069a088c96784ee833f496468b8505232a110c9e481d32f1d02563278047012a17140de819f0d8506f6327807d008e0cd490680950af625c426d909f261e31842bc8cd6833f25c426d418787ea4434a9f81870f065a9a0c7d66f006d061e1fa90fc82f7532c7ce4095808e01f40bd85bf27e6193c0228337045a195c3f687f30e6e1b3c0c38069039a484c145809526d21774b448460830f483426b8dc282f7011c2df804500fa08b40bd83bb206e061c0c7968515cd063e7ce8fa1022226e20c3d715144905ee02286570fe61b3c3f687370e5601f4116829502f62a444ce8a351e46292a0bdc6570fda1cac3f986cf00fa08b414a87f70eca526451f8a231d3204444c6406d80da1aec1e3935723a905b63278047066215f4a89815fa8a65d1a03ec16d006e002c2c183ef00321704315817102ee1fbc0af807d147e17649d1407d82be17042c183ef02da00dc0b881770fd644243f6874b0e6e01f4aa780cc80fb18cc005852f0b0614342e089710b7a3c441bb8d610bba489428785cf0b9a077c137845d08ca15c419f91ad0d0604340d7943100fa2b220afc5c10b060fbc0b6803702e2002c00c815f008a5c0ca128b7c82ef011490d90bb0ca105c6741852a82db0114b5485c10ca2002c9e480190312542c2ee826f0b82160c1f7815f008e1fb43a5816d02e225c406680450c56500c372970304e22a1a0b8c04523ce1f749c1416d8fda1e4c022800b0afe4f24221801903125da4115816d09523b720b6d50b25e25f1a0afc0450cf219f430680370ca206243f6876d17a5054e32b87ed0f2600dc29587f30d9e1df439b80452a9e1814219825f2a4d051e28280368283011458790c516f9048602280370a5603346998121152208c45874121808a14ac0668d332d9504663298e1d0c722df46808b70822f351c318839b008e045c2df803c822f193c19a814d02b2057c09b85bf1dca3b4c7d98f3d1cda1fb401880cf037203c43c984df03d21c6438b86f90dc2045cb56856280c700dc03181471dea173c2bf81212732050408c857d239a011c1da8bdb23da5bc20a3c1212732050408c868107f615f47438e7c82331a041fd81192f521ee208cc57f1dea04648a84141824245b42be412187f615fc9f984432a164f2411192cf26da125c34c966880c71a041fd857f27e600dc0a09623259e018c3ba844327924eac251936d2572061c9279785028d018e0a093f307f6588c2be8063003645b496786812f16009c74387b91b960f8402386830d0222440a981470242574436e90790b8a49b20a0d7fb0281054e34096270d7648220a0c3fb0afa15fca3084032c5e3e4a090c53d1b59042e4129400817f16147c7409fa12a09746de40638d063354340917300c6027ca30864922e6027c9cc9475028e13ea04fc64928ea15f42bf93f3088612fca8592b90946209448a84b71a2e4db2031d1730afa027c03184432a3a5782031d39900c5027e24e83b52a15018ea308e7c806f018c01b809f0242308a04fc047006e018c08589e7013e02fc199867305a648342e180690c2902fe05f810b09a504860238b4b0216279c60b81210c8a30341dd840f099a1e7c39b8f2315bd02fe0238063006e027c0bd8c230b6e2d2c32186b70216279c60b83bb181a048420784cd0f3e1e8c39b87930efa54fc87b8c0307de36a42c180bf15bd042e0318037013e2d2c023810b18421adc267878b05320ccc287863f1846222437885d914c9042e04f8063006e0eec0238545021612744f58c17028252942a38c230f7a3afc3c98eaa8283018c04f850f0a32) (ReplayFast.packedGroup 6 0x1fcc36787ed0e6e1704036897107360064005822d002a000c0f681530bae49dc10f806a8243000c02294f9232e1fcc36787ed0e6e170403680d712e20e6c00c800b045a005402a812103da175c0a99277056201aa0a9c06d0006165a090c243022e484c56096b51565045e5a096b51665035e03680030032002c022864f03a20cc414e81cb00da000c00c800b10e2193c198800701ae090c2dd822d008a00542b08b5307d62cba06bc06d0006006400588710c9e0cc4003804503a20a7400a839112ba411c12d85c920fd01b602280d712e2000c03685c116d61fb43d487370706005436380370a1a205421a822d06d253e408b933502e6522c92685cf0bba49cc0909213042a3a5451a412180d63a5452d4117808a035c4b8800300da17045b587eb22121fb439b8383002a1b1c01b822d019a549cb7f83d880db011400185c116d61fcc36787ed0e560e0c116801504fe5f546e684a700da2a0206bc5c1008a193c0018b6b0fe61b3c3f687370e560e0c1169791002a0cc4003827f00fa06fc5184015808a005205ec227049a5a6c6b4401586ca000c327801b002a06442e48f010b9e0fec16e90c28157035c2a8409580062ad4564881d161501f68629213146d01b6beb881d2f7d018e17482f114d101661788a38807b4fcc05980c305025f0a00ad1cb1c75000e327810b00fa011c04a85c5008a00f432b87f50f8601641988007000608942a7801503be02ac2bd806300da02f4b62849d094a45ecae780370762553c5738a350036581a05ec57b2a264b7c2ce904d2696173a055c047007a17143278059066202ac24e90a280b3011c01e810b0c9e01642be83fb0156127492c85ad09a2045cba840ab8afa0fbc01e80470b8a195c3f591090fda1e4c03e80bd0bba02ac25f8120815702f42ee857d07de00f402385c50cae1fd43e187ed0e6e01f4116810b003605ac2a381530a1e55a49b640638af6011c05a87750bd647b42e6848d09d5016602c836700fa08d4119803d008a0254327801b003207f424e8063249e0a7405580c51b96482cb2794590d021bb2055c0590c9e01f401e8019093a018c13c829d249e02540fe801b06ce15ec02385c5008a195c3fa87c30156586c0b6859b04f613ac2e6800308960564011874882db016400c961b00fa193c01e849d00c60a74927801b0af602540fe80470b8a011432b87f50f86193c13d84eb000647b40ac80b107661d22055c235046615ec9f985072f2e514c1f640638af6173caea859d00c5016603e809500b212fcad3924d046e173c2cd937280c747b408c405980fa472c997857b007a011c2e2805900c6173c2ce859b0ba6127402286570fda193c11693f301560d844c486272b6a04662688188815708ac0fa819e80c701f4926803f007a15eca2980470c9e13aa02cc07d045a0114023822b0b8a00dc33c8118807b25c43278331021600f4031909f2d8a335a01ec07d0216025402385c50c9e0cc401e857b0cae1fcc3be87230fda1e4c3c48003000e04dc022822d0b0e057cb54816d0156018401f8d4722520164136913b030e0bc456c40ab80aa1514a8997410aaa159417882f305ca09642188dc51afe0304573840b0a4e02aa0b6c2fd054a580c3ac84d8807b011c2be803d2152479417e82a524c64afc0b6422b83ea5f3210fc4731789086e6cf8046842313540c441f986ca522c95b41ed978a484c57f41bda9e200da0d5c4fb006d067e31587c51c3a58620bbcb9f2df905062e18046823b0fd4023411597a23bfc58640a98d02152c43f409b8eca01e2041d4f7006d01763ae875b0f5244247c384e480b7029c1ea4013822a017402d819f0106011c44480a925aa4b440128013046e1ba202ec19f099e06ac02dc05b2a5205da02dc97100b617c402e405b833e020ca2081150aae14cc29a84cf00b6191c0648093056e0a4c08e809b0351047607e93d6822b020c631805b0d6e067c32386d9022a047426794931112489c19782fd1a7d04760cf84cf0106011c32386b7035602a436c980e81070a4c02d8083033e133c79591490c8e03f4314811d00220c52041c0830c8e067c2aa90c7091606f42af8565028207b40d94083833e191c2aa881b1bda15944448083248e22cc15482930542160a041c1a928aa020c7ee41ed86ca4e3a0ded41d127e037cb15419f833633bc0f681bd1aa222248e4859f005e0bf40cf41ed805e01720f4d2db242d067e0cf8d9483c30bc448141d38c5e4d920dec19f0b05068e0ac9468833f354489c88890c8e4cbc8e5857b0346067c0c49141120e5c2443b41a3a636354494f8889005e0bf4023857b23961adc19992fb2da24cbca02805b0c8e1a148fe8535228a04d40d191492365068e0b48d871321067e35b83332e75062695d804682f7016c29a81a282e34dac09a41418aaa037cc0684a0827b33bc197405da18e14cc6a281dd00b6191c2e685cf1e2e4b241a4805d0602605a060c13d0182011c00c8a630282062459497e5068a2b720a0cadd0182006453182311746030400c86c114c5030609e8c010bae05043bc87bd0fae2b740b8822d018230641498694818330040a087d715ba1de43de8171045a030460f817b0cee18bc2eb80fb27f24e8c75e8ba30f5e461408683170c2613dc01b86d5077505ee2eb817a818305043bc87bd0fae05c41168add1802)) (q (ReplayFast.packedGroup 6 0xd4402d8087015a02dc05c80bb001a0e844b8902e80b70d941a886870072028c4b880c9023e016c077862706c20d641ae802705aa130a077c36506a2016c08f801b006e0e542ae838b035e010c04e95cf1fc103264b8836506a200e4062837b0c1600da051c36506a21a1c01c80a701460e0c1d084970b99029e1b282811f3e0d6a051c35100b60d9408f80a300863f847bd802706ba002caa08c3681471af4042c1f31d0100e61b28039030a0d4408f868700b60214043842f085502161a8818506ca0e841ca869d047d016e1b18381072900e603b801b00724fcc16e8da900b61a6c34e85cf0b9a0a0c72981b080b7313c1b2805b2b8a0d641ab828105060214ae085830192029c04980a280b70c4402d808587fe10047f0405b86220c4c62783650b060264042835500b502161b290e32b82060425240398072006c29b8084807303bc01c86b51b5207ba01cc01b06ca00e421a86790a6e0bcc71a87cb0d9e05d41ac85cd0bba1a6c6d481c3055e109c036417582ea006c1b290e300ee0a0c72982bd0cf238d43ff87af02e6139428786af0bba09bc158821f05960a62158c01b1c6a14dc15e817500ee0a0c72986790ffe1ebc0b984e50a1e1abc2ee87cb0d9e0bcc92182b1055e0852158c01b0619070e20d80d482eb5e7401c40ef80360bf4ae2836500ee438c35a8385083251e2042c5c92c0900e601c801b057a19e41b28e3500ee005c33f87ff0a1e1cfc3d7947909d205cc1ad835d060e174c2e785ef0d3636a448c808500da09a41c9828a810b0f8c9ec403980360af433c8e35002e1ffc28787af09d205cc0d880390b9a17748e58d350afd00e671a82bd06ca005c28786790ffe1ebc274817300ee0214077834f1ef61aac01c8681081d03be1b290e300360af433c8e350ffe1ebc274817306b2571400b850f0362070c03b947905060214137833b071a1a0435385dd085a009c07781750e1e10c418685110a420ac410f82eb303d0c3618682a488630a6487f80c0885b19e471a8d3507f50e3634392010b9906c603b801b06ca0a0c14080850b961abc353838d069e1a0431490b503622464216842fa916103a0d8c43d0192060404981af03623c24972442da2aa03f4a95442b8c3e009c34e800a88531e9c87f8094884f0804148441b84720e4c14a44198dd64c32040c0812b79105e178827a87db0fb484c440faaaa160a1d0c18506a20e82205c0c5016a02ecbef4409a4a25b22203c0770d510ff616b81cb0592417a1fcc5d902410fde2ec81f487eb01c436243f39f463ebc1e78d8487e33c5409c8f9487db42842708f5c87d706141b29556856f573c7c484a4832312249864187856e061c288819087c3051c1c583a0808f102402343df8816011a1eec407008d0f661f8804687ab10a4023406580ca011a033c067008d0f3e215804680d301a402343c9884e011a1e0c42d008d0ece2078046875f13742a143ab89ba12e21d4c4dd0a7d00de27e8036874313fc01b43958a0200da1c5c443006d0e0e223803682ff05fc01b4381889200da1bdc52d006d0dd62768036830b061401b4363896a00da1b0c4b7006d0d462838036869b140c01b405386c2202a000c05300010d2e32595f086934fccad643458cf64b021a1c2a5048e0d06a9f8046867f006c19f825b01ae0b9471a83430a0651ac1a0434381ae38d417282251dd20a9219fce35006e035c33b82e50ffe1ebc19f85dd0b9a10d47c682a4868311dc134433f806e0b9471a974d05490b9617285d700320a2a19cc28705ca096c33d8e350ffe0ce43cc8037054a091c8b783ef28110ce614382e5044a4384152433786720cdc2c492b486733cfc86f4337a032162c86e4305860a011a195d65f08490c9e1858309022d0c5631e828a8307060c01b41158eba17ec91a4003800604520c6c00303190c3e00195e8861b000c1ca407b800601ea180c00307810bd6001837485e7000c1ef42ef8006114a172c0032ac10b8600197a485bb000cbc642d780065baa166c0032f450b26001926c857b000c94942b780064c22158c00312e90aae0018c948553000c5ec42a580062c5a14ec00317550a660018c2a852f000c638429580062dba148c00315050a2e0018b0084ff000c63c427b8006301a136c003190d09a60018ae484b7000c569425780062afa123c003161908e60018b508467000c5bd422b80062a3a10fc003154508560018a6a83eb000c55541ed80062e4a0e5c003186506fe0018c8e833f000c5f64191800632ea0c3c003199905b60018b9a82b3000c654415380062f1a090c00314b1045e0018b3e821f000c5e840d780062cb206ac003149102560018a9680db000c519404982223bfa022c54b242d00561a98f6e8017443c01b4003800601140248b0f002a0252001c0d5008a000c2e08b6b0fe61b3c024801500da0064005822d07d62efcb5a8bce81ab01240368019001608b402296ca809301b406b89710736000c02294f90032002c438822d002a193c2e091970242001c134833500a204dc0a98049044a536c5598b03103a2b1a024c0d700060114a7c919700da0064005822d024209a4028864f10e2001c19a813702a617043f9872304ce0b9406a87eb0e82442436787ed0e6e25c41cd8015242601ac08b950906123c9419594db021e07145e480492aba11520a9c7f50f86) (q (ReplayFast.packedGroup 6 0x48c01c80a3082e05ac03d80ff021a0dac04b81fb03e25ee42e6945f07063c2204bd53125da06cc0c1817f2f72025c2e696e90702009a07fc29701fe0b920b5c11103ca3a32091c11505ba04661a8915e822b175c14b811501460b74172801b01320c2ca0c807700f604640ef81fb03e25ee42e685cf28be09bc8da8d930d5d046608a803905ba0b9400d80990616175c08c9185058605cca98810d01fd046608a82dd06d60b9400d8099061612b401c92152426043411681ad0b0605cc1f7939b0585045616e836b21c603bc172801b01320c2c2eb86b5005a01dc14b941900f6042c08a810d02320c5411685832b9209fc26885112bb636540b48de5075a076c06e4119a7e60b9416e85d7003602641b590e301de00b403b8297022a02442568f288123043435a830b07de160c11683170e7a46143e182c30a8e05cc28781a90d561a9c04891ea822b175c14b82dd05ca006c04c80ff843a09fa077c5d704d9002617e8991067a002206ed30d0dd63c0a064d0a3079e370205dcbe92ed902e60c28036816f355c76683cf1d8102a611880d4810b42f42b7895c808725c42ee833b0b9e1acc2038077259205ec353401780da0cec19c86b30cf6005c2878e3500ee1a9c2ee897127fa09a200bc06d06760ce409282bd00ee38d419d9379002e10d4bb4970f00420eaa00bc12505ca005a01ec2e51c6a1f243ca834280730d44286800d007a00e402182e50132028c04285cf0ba617bc21a84390b0608b490982bd24f9028e2eb827a810b010c01c850d0d0201dc28582e505ba09bc0068099010a0db4375827927e60d442eb829704da048c03d8f09008a08b41518e5102e606a408694ba808b01dc34086eb1e121aa42f4800d06a21a142bf858307de502c08680450566525498c8167101a05a2022c0770d021bac784850b0d0a02040ed84d1008902662eb8152810b0d4433c850d25961d348c28795242608b41b8805b81f60a5a022d5c902d1010e01c85d70a1a00e401e800d02a60b9418581bf04f60dcc16e81d104de4b2c9a6874b022900e6021850b06a219e471a803d008a016c01c844f053100e61a8850b0cf238d401e8043008a016c0068039010a113c03540858cf20dcc07d80d6807319e433f87650d0a00e41cf819f01ae0b9c43f81f480b738d401e800d06a2043c1dd815906e600e2022c50b06a219e471a867f0eca1f2c367868100ee016c1dd80450199016e28583510cf2010c71a87fd0f4e00f497c84352ce6016c14c82e11c29016e33c844e8087142c1a886791c6a19fc3b287cb0d9e1ff4901800d0a1a1a14145815304f609b402181bf00ee02a4286828b001a054c1779450808751441858685288a48d41718289052100e633c87fd221220243088038807b00f428583510a1a010c136851104fd010e2eb804280a7047491140438d02143c03b86ab06da38d428583510cf20034342804300a6144414c806b10fe0892029c3510cf2003434282a5055221fc06040438cf219fc39f87fd2406010c2888299040e05ac10f82892245010e15280c1012a0bb491d403d8a16061c1a84039802e530c349400d807a1764042897100b614340218039001a014c0b981872231016e0068679007a016c04c829502020a2a02dc01b27e600342d9857f07f6016c11b409980360b7400680530c5a19e49f487150079021e0a08606810b003433c803d010a176411c953704d1021601e85d9001a014c3168679007a0d9433f873f010a095c18d81f6810b006c16680530c5a45dc01c803d02da006c1fb800d0cf254dc06b405b8042009401382830b9e174c2488918807b006c02d8365010a026417e850b014600f4058817d03f210bc198810b226625e201ec01b010e0a4402d8365010a5a1c01e83968147006c043829106ca016c042968703ea0bf4166821501aa0cc41bb9046813b472ca9040998036021c148836500b60214b4381f5042a0b3417987e901a9021e00d8085042a016c2eb80d500da08f475681f4810b25c402dc01b043e003401c81f50a2a016c115808505221434021817310de4ee2042c01b007207d4006822b043e145408e956280b700e435e801b0072087c0fa805b0bba09c404a405b9b52016c00d82dc80b7003402984ad0c5a006c01c81f51276087c28a801680a7050400d822b05d2003433c80a1048d00360c2800c8087006c1b2811f001a014c05a805b008651940428359074e1dd401c93f31e06061c32680870faa13548534087804e18a41f295c0810b4fcc7bd83ff2b81016e01c93f306ca1a1c02d80c50736029c08f800d06760edc0fe83bd07860f142e685eb092e092c0c38f1920a241f47af96e301ea0aec1be405b816a006c1b2843d088a12142469465076e07f430f955523ee0842029c365003600e49f980a7010a06bc021805b2766014c06c800d0126246406e8435035a0434043836d030e46c40ac80cd253a0aaa043c365035e4ecc1f183e703125be41e3405386ca047c9f0809d00a60c4c04c405b8072003478180a706ca4fcc04281ad008606bc006805b01be037406c8087074e028c07f83ab07ca0fa408c40a38072174c1a786292cd217342cd85a523c9021e1b293f3014e02140d7804300b60d641899311007200340c38365035e03741e380df26c243a202dc01b27e602740298f7b094a0ffc20a400d8072) (ReplayFast.packedGroup 6 0xc1b486b924e2191c44840af80065cdc00183690d720f449358111262602ba08cc003001e1ae41b483cb02364e240b3411780061ae40de41139a8e55b2088cc490005043e36c8002820b144432083b3294659aa07dc1411bc103be001832d0a450376a3d849c819f033c06a90ce819f033c06bc3c10792375206ad0d707aa3782067cdd104ba098c13290111fb6487482d40af8846050a054d1c127cd028e064908e813f000c32485c72c9a3afa04cc24f049a030c8fc40918006474c1694087991a090c5b8407ba16242dc1ea8dce80db032484a405b800e027c8f296f5019100f60018293087500e695680dd25564c32016c0030cda192418240179b86421c1ea9090801b0ecc847400b8186467a001c00d0006005c06b86771c6a002c3e287d700da0ba40434017801a000c0168017012100360018099067d000e01c803d001a006c16b80392bb2002c001801900b601ec13681bf065209fa03dc1050007000c0868039001a576400d806b033e043c154830f022201ec0fe897302a6151c3de87930681000e006801b0005025636787bd08e5000e005800305ae1632006c00d012a07d4208819e812b00e44b882d7012a04840808116812b002c208822b043e0ca404a4097a46e08c403fc62f0cfe1cfc90992a903761f2c3978ebd222a0a6c08982c1019e02341bf87550dbd01e61d5838a808b0e2c2384039801a0114005807f007205641dd823d046501261c5976b07c100e60058045064e025c03f82c90072012403c92c501a901e616480490c5e08f41fe81f4809318bc11c8049039500e603f82c9012e19ec022862f001600e411c81cb0c7e01e4a8087530bba5334965403980fe0b2404b80450072028c0548213052902a61b580391305028e1b5800b0cba08f44c181be80ff011401680970cf618bc00587fd0cfe480c39f80a3015201fc10a40a9812e104402240a3812e0114317800b0cf61f2c39787c50fae028c054826f015e152406a40af801618bc33d867f0e7e1ff4901807f005902a60169451045a200405440a38c5e1dca04bc0450016025c04c8121005a045c0519673071619e408040a3831a0bca04cc0190059025e14e8117047a067a022c0450123003412d40498c7e19ec50e404584d2095c1b78e350cf6002c3fe8345240605cc880826f008a0cfc01694b128ae077c1d1404584d2095c71a867b06de417c036403583ba0ea2005c035008a175c0248097052e06fc005851501220fbcab140918bae025c0df85150b0608b417280910036054a048d21323a21cf2005c5d7009209fc04885d70092025c0df8297008a12ac28c800b07de468425d400b808a00d42eb829701320e049f985830016494204cc5d7012e06fc9f985cd0bba4dbc1f783510016160c0d5836324a102462eb8049012e06fc14b8035008a09fc04885cd0bba09c2048c5d704fe025c0df854506ea0e0ca6992870122533c138409184fa02641b581ad021a08741724049803200d600682dd006a0bcc0248045189e176404883f6806b01242ec822b05ba011401a83f701460e2c40a85cd0b0617741f7936f0129028e28a84ad0e4a558c21a83ef102a160a048d7e7012901261728049001a0fe2024c33b00920244179834b229e59ca048c2dd067601142ec8091045a5ccc9098435071610a439a40918b0e5b22022c5d9001a011416e821f26f225c410a82e5009202bc8ad834b05e2078c006897105ca176410a812121f20352024c5d9042a04841fb80490e961d7416692348093176417a812125960fdc13794cf0bb20bd410a82cd0ad2504a022c00d0bae006404b80ef037e0264aec827b03a20dcc137804525960b92022c27b0e961d7420b9234807b313c016c0a3005a00f40228124805b00b407d8e3502321ad40518097012201ec024828b2fe606f2024c049052e5fcc091c351223d024608c86b503fa447c1a8816d012e00b408c86b5223e0d4471a80a30cf61f243ca93f300ee05ac77f805b0122048a0b6c02d01f638d4bf9828a81f7028c33d82a501f609fa0b5c10501450496208829082470a5c8b7827e8233011404b80a30cf638d433f876504f6028cb948294808b028c082803d814619ec01e828a8087080c976402d805a010c0228039223d0116021802d008a028c33d8299044a18bc13696cd2406025ca28822d24ee1d743418ee703d901163598845008500b602195d900863c1c021802d01460bcc2dc82f302321ad48ae93f306ce07b40858301048a0cd409183cd05be0bdc092873b0e4601141334125a426011611680450199048e1b3833b06da0eb46b787430e6e1d2c9099655040d0466aec82248087010c09189710231048e4b882248087028c04b804300da09a417682fd0662095c6828ed08087010c08cc21f0462028c04b94508087028c20880a30cf6025c10a804328a208b42bf85b303a5028e00680a2822b1b3c04340a38146025c0a9825b02420ba4118811505e616e408c85b90641046630c831707121cea08ac25b024208c4174862f0bd2173c01a826f053a0b1430c91148147006c05140ff823a14aa051c25b0c5e028c0a986790402045a051c0a304b618bc0928153022e046414e833104020bc468f97b71a0d028e9f980a2812f4fcc16e8115012e0264051d473121e062c1c08408812f175c08a812501de0b7417293f3052e)))) (q (q (ReplayFast.packedGroup 6 0xd9405d814d002a0d740d6862706a2014405340158a8a1a24068400f80ca023c0078015005e05cc1b6868907220614ad78b04802b00bc0ea8689002a05cc1b68545253a032409b83911f120e5c19d8185056a0b6428a80352b6601747658f372042411455781292a0e086413986fc819300bc2a28689039a03248cd961301ea0612064c02f039a0db494e80f3005e0e641b6929d02e61a242a787bd0f524fbc0c295e32482477c7c593232e49013e01780c8801f0db4032800f253a00bc0e6804f018103d62a286890a2a00d40178ecb1e6e04e409d8fad039e377a007c02f06da023c03285450d1204dc1c88f890676003c28a80351e6e3d9c94e8d7c801f00bc344839106ca15141a893492082189c00740d1830a1454053c3a9105d023e017808f0d12003406881cd07220cec0aa815d025a0db40868065253a029c79a8fab037203d40c28f6481eb239407a817881a300bc06840f383ca0302047c02f011e034609b80c9865e0032053d415156a00a431f9692811f00bc0868065001a07340ae814502aa023c05380291e6a50540648aaf0646407c11380d081df3f7c12f906881a30d940c2835a819300bc7d5839d20d20d940c2835106b606bc140829f2491029e0e6800d02ba42f2047c00d02ba00dc85e4079805e4d2a032c22500ab000c0178047827a003201bc02f155a2012014c02f07760ddc55a400f806e0e542479486801b000c0178079000e0154006800f018e02d48f68dc10052423c8a78493092a426485290c7058e3e2483c80ef25be019c032825d209a4ccc851922905f61b7c2bd8e4327ba023a014c00d001e02d48f68dc1045a03241ea8412801f01e4006809f0846423c00781430af60322007c029213e01e404f8423211e001c02a800f029e056c6a38161014e3c547598e4301a23e5482680f1006206e415c80fb01e60f74023846681f7427c014814f1e2a05847ca815b1d66351c721800d007e01e4003820f046e0a1c11d932a81e711a41ef800081df427c01481c503763c540a58f9480f349e4006c00d209a029c4578079000d029e01782fd050e351c0538e4280f3000c169800d000a4132006c003005e01e41698fd304c2094c12f80ef2146001c6e08063268a0032077c00305a63f4c16f825304be001c6e082512c8901e6001802f213e0b4c1c380f72146197c06082f1209a000c16985832c064c64457800704a2092ca1f85d30042009403c9528814f00bc84f8029029e056c0b0875910ae3c547598f95059e5d5c9954029a13e134c0078028812b4f5c001865f01f9003e04a8137014e51a403980751d66003c058812f07e1029e09b83b8812b01a46e0402980061adc04a86710c92029c014904c814f000c0178013247a20b400281332b9a4294bab89cb0bbe271a04ac029012a4132014c54505d200a46e092df014e099412f80c701de428a014cd47077201cc03a8e431f2a003c01480b11b7604bc0dc8f14814f370496f826504be428c7e9857b24ca050a04ac02f09a60bf403fc8890005002e01784d3026e002c24e807f0282029c1dd80c11212302408e916f0f2e1e4c04a40a7800600bc0a082f101e619a43358d3120da34bc05390ee81e7000c01782f10282347c68e90a12146413433280a785fa0bc46df8c7b0a22048a005c02f093a550400584d30606029c0b291ed226641347e9801104a6478400340a7800600bcaa0800b060612740538dc10cd603ea053c003014e4134335814120d9029e001826504b2097c053866b25be03be7e9948f0af6050a053d02323a63f8a04bc0030d6e0ccc2e692b92ed6602c7d2407f8006089406680ef012e0fbca92811d00322a9475f807f0cf219ec0358185009101fe0178c2d05da18bc33f905f0eca48dc771807e812f00bc07780cd185a08943178cc9112a043404b849d191202e433c867b1a4e0d44035801b07d5025e50d897d0a1a025c33c867b00d60d940c281ad014e01243ba8f08812f00bc6168019154a0bb422680ef0c5e19fc82f8765012d03be2ec85d7154a006464440b9828202be2eb8e14805f25c4077802e811b000c32387092b1d00be001802f040a07f429140518a1e14541a880b8805f000c1b486b907a2044405782a700a2127400180af06d21ae41e88111054e00bc028c00306d21bdc626402f800600bc269800306d21ae41e880af00e23704032806700a204441538e431f2a0f2c1678113028642148a780f327ba4264a47954b011a0f5c00390a50dbe0b1c23e8767083e4f4c21b81b52142124c986411380060da435c83d1015e01c42bd820d023503ce001944b041a5fba057c003005e02bcaec84d3000603cc08880af2bb212741b486b907a20be43c283cb059e044c14f86870332069c0b381d925e65abc8b181170e3a191c0f58142822f45b49c44113800603cc08880af2bb212741b486b907a20be43c283cb0232044c7be8117032a04849d385cd1dae0fb2090c003015e03cc08895d9093a050c0af820c822706cc0d4816706be1652079c00306d21ae41e880af05f20f2c01780f323f6351c899811303664c8c1a98594815f000c35c836907960f4416791c500061ae41b483cb07a2044437982cf2e6e02bca94916d023659240d496d51ca608bc780411b80060da435c83d102220f2c16782ff2e6e046420193a7023608bc5ed85cc8237) (q (ReplayFast.packedGroup 6 0x12407280451f56016c02480e500ae007401a806f006200440398137016602c402291f90676032c1078001217a5b0c79a86e72086088c0c08fdf1eca496c147406f8092039406c8e64803b012405481b3004a0074008861e80af02dc02480b3004a004406a81b90152080c2b98073029a036c02480e5008a3eac02480d901ca3994000c04901ca00d40088073026e011400090d52d860f7c02b80aa800300c40dd804901c60394107806f089a54a479a8f2f01e2000437f83d90e3203e482d406f80de3cd206dc049016602c409780e52179035605b81250092039405a8025084a004e059824f016a17dc058812f002502de0c180b5016602dc2fb857f0446173a05bc0b5004a456c0ea40a9834606e2049c275039e07ac19b85ae80f7417405b8216809302a4024807b016a00942128189007a004401080b5016605840b5849d0bee0d2203dc0a9016a54a403d845d012605acb344093809236a4a94407baa5201140494049815201240c180b5016617dc18280eb23aa009421280b1004204d4127807b0a8209d41158d72816f0f540e04049816202cc09780a9008a093c024807702d6000c0cd818d0a1e02dc075849d23f205a4086911d1b2a454415084a9086a0e2c27187ab0f5246143de8547077d02de05a80250152109402480450022024c0c480772dc1012605880b3025e0114010807b009204d405b8169021a00a2049c0190126045c076404980f6127401080b1016604bc0548045026a02dc0b7816902be05b488e819300920084059802507564f7c780407b82c202d401280a9084a011406a80b1016604bc05a802501521094075849b087e54a403d81c30396035c08e82e920b9035e0bb81e316e10356a609529031102de032907b11ea0732054c12502aa0094054862702aa05cc3418183008a02c40598025016e4f9c11385d303ca156a05bc62702e61a0c34080b5035a06bc06f80932c96456c0c44045804a02d48ad80b701d2038402280b5016603540ea85f681ab067c18240b781d203840c480e7016604942bd824f1b2901160c181250089016e05a92fe808b03a407080b5004a10940c480b12a52016c07480db028e011202dc00302d601dc012802100720eaca38404f81ae0352016c04f03b600a600680350346057402d802d005200340d18ddd0056062409281dc805715ec7ef825f04aa41a480f8125000900a60068035034600a40c4805b042600b40af802b08160caa015c00d0346062405e842303fa5382014c05b042600d402583ef001a068c016815f239a02dc343911d032a0d44a9492fd274e09341838233005200ac80f4233ac521e6c39f823321ca3d94270956284670c6411240b786ca04ec86a822b2179016e00680b702da0504875402f805e016a01cc02f0071021601782b6801300bc0044013805e0212001c013000508be168800280b300bc02c4063805e018a0bbc02f02ed08ae01797c883930724001421f8526000a10ec02f0b46000a10cc02f0ac1075e0eb8002842f0a340014215805e5c920e0c1c10005084e1998002842300bc206420d8d1a000a103c703000508165948002840700bc5cb8002840300bc93d41fd805e498a0fdd7fd000507e6017922c83ef00bc91e41f58ce6000a0f9c02f2de907c63e9800283df00bc52f41ed805e2e520f5c02f16910796017975c83c700bc5cf41ddae76000a0edccef0005076601796c483ab570c00141d1805e4ab20e7c02f12b9073601789b6839700bc52641c5805e1d620e1c02f23cd06fe017882c837b0b4c00141b9a272000a0dac02f03a106ce01795ce836300bc5d0419b8336000a0d5d0c70005069e7628002833f3a9400141999d7e000a0c6cf790005062e017922a830f45cc00141839aa2000a0c0c02f20cd05fe3c5800282fb00bc97a417b9a8a000a0bcd165000505d6267800282e719b4001416d8cce000a0b5c6b10005058635b800282bf1984001415b8cbe000a0acc65b00050556324800282a700bc614414f805e2eb20a5c02f16890526017885e828b00bc1dd413d805e301209dc02f072104e60178302825f00bc1c7412d805e0e5a095c02f15c504a60178ae6824b171c0014121805e2d3a08dc02f147104660178aae822f00bc17e41138cd6000a088c66f000503f60178a2481f700bc53640f5805e29a2079c02f14cd03460178b4c819300bc61840c1805e30b205dc665000502de3348002814f00bc597408f805e2b0a032c02f065d017601792e080a33bb40014035800600d424c8ecc808f4fd498b4035801a011c01a8ea900a23aec1e08d5722ea3b22028c047006a3aa40179263257d011e2d9800d1d8202dc1e48ec91f4e3aea01ac00d006a3aec1e08d571d9205940954035a7b617f47674029805e000c0148047019900a6017800f077618bc0148ee9047a2dca014c5d70bb20054001802f02160eec0078689001a0ddc13b822d0afe160c33590bd0722573c00d931705fa538200acb65003228fa007c02f0006019400780290c5a19dcad08015155e030428c82710956151c2ee87bf0f4259ac2658405063e1f3c2c78ec515c5005600195a100ca003c0148377156e146413885470bba1efc3d0966b080a0ecc7628abc801f003c001800d217a19ac0a090be801f00bc006800f0d12573c0a4821705b23e240ec8f172b9a0e4404780650a8a) (ReplayFast.packedGroup 6 0x4e01f804d002500960058025001d00ce11a819924b20752010cabd06ee04aa005c007004204a41788b0f0c5a228c005857d0afe013401991cb146a176401b8ad522460db430f4037961e18b40948ed1158100ce09482f11582006c56a894d04de06d2005c021000e19ec56a8ac1001615f42bf810b009a235400d8b2b2c0a08dc926821311b61a0c0f24021806600dc010867b0022001c01c81172c46092408788d517d606fc9b4403985e2344c2bf810b045a33e4380825d0646334c01d8ce68067008433d867d0cf2001c0a2814f0afa15fc1f7804d1992006c0868049031d0086010807f000e043c02380330b720322019c0070042043c0238043006e006401c862f0b72175c17883870ed23b449e597f3021a00cc5f540478042588c087824d006e002c00c80370c5e001c8148243010e02bc0644043821e00dc00380c11996082c00d81ec8043050401040398b723232010c117000e084401b907100170044003802102ea002c00481410086045c1088f0d20da02142629059049e0c8c7f94037806e001c33d8b410cf215f42bf804d003608dc1b28185023d00de00380370bb2175c525801916e100de003862f0ffe1e645be87b3170d00ce0ef808280530ddc33b87e9073e026c5854025800e15f400483b52c21001e0238183002200dc00180070282009424e8029044a169c0ee8051001a0fbc295879b0e7e378486b90232dce095486240298282060c0198037004204dc00180291e7237847d780f101a600240ee8051009e408cab185130a22071c1208386804b011c0c18011006600dc012816b000601dc6d49121001200e40ee89eb03ae00340d493ad2bc1001e0a2804702d6000c03b814105e200240ee800713d600f401c4007828a000c0668183008e19e40088033006e0094010813707e63ce4766906d1a5e079c078822f040207240038e68808f011c0a3816b00964df4024404b82d6011c0a3838b0d0e0a842bf404987165782023c183002200dc001849d008e0034a9480770afe013411b801b2dc1011e2d381dc806315ec022400780624b4c04540018002001a022c07b000d010eb76800680833594003403b829a001a01bc165000d00ce0b18006805f05b4003402782be001a012c15d000d008e089800680430544003401f81a203cc10480c0803b08bc0e240178cee02e2009c175043500460328006801b001c0c48113019d001e00b8007001a007c010801d004600440098d3f0285004e009800d0046056c003817513d605c2011c00700260034010801d003e05d400b802e8043027c00fc007003e0554010947d01860242010d4830c52030c240401f8132001a006c0070262007c00980072af6040c006401f800e04c408180132af6007c0ac8628803f001c09981310222055406180210496005c0fb91e4803b10842118023018a04d2008c01302ea001c0fb81fd03e604d4a3e84230206028c006c15b0c51001e08780068013002404f857d018e0b6c95f81a6801306f48e9809e800f0044003849d0019001e00e80170022004c0038da9017a02ec01791e52d7a07f421240078a1a004400b80130276001c1288005049e21c412694570166031c7e78025094a10940e781cb01ee00cc03680bb03421a1c0d2819702ce353c00440078a1a0064003813b022e0ec465791e512f2072c8e5857b2c6a0ba410b904b07aa412200ec50d0022005c0c3805103f6045c04e89790af60074b1a8142803b08140b580770a1a27ac04681d101ba06441c54017802e03940064017a62e15b2008c50b002605d40018161002e22346bc8d47033a01d4a49920d00e65654a34946703525b9405981b3008600441b291dd050a4f7401980d7017e265200bc21f002605d4001800d0aaa159400b801d03d607340348d4f106a359c79584c7224a36f200ec0030276004c6dc907507aa0f0483b907f224a056cb2f4017802615942aa8003027605d42a2841d002e353c0e68db91e1e41f475790771f1e019c07884c707b61fc200bc01302ea4b340b09649012a012c33a81f1049a2512009c013022e07d400b904f004e0ecc0314017801a07d44a99090802706e400b8d4707ea004c0b081b7003e081c1a697c523da4a7c05880b5075e007200bc1f5006e00344a98017007615ecaed403b83ea093441096e8806f05e4009c1f5002607cc00640138082004c43897ca8027004c0208251209e018c93c82ad007600da020ccd72d3a4aca01bd129213d004e00980372786424201bc013037206fc82783b3004f085400d81b9027607ac83d40138026198c7b940138846121c84f4001808a15fc02285831e62000401b821302be011c98b80410026351c02281a3004e008c90281a906aa52e2013c0ad004e01240d440138162074400940498212041c3144045806e084c0008d4723da00fc93c920d00e202c411b814d008a057c02492e903a1012605a842317b64da40094045800208dc05a80b10166084c0c18bdb025a108c00d8092806f351c79881a32359007e07092830ad900760b0856a8003009400e8421000200448998125003d007601b801d02aa04942d64037ae16049400ec001002244cc00e801fac465c2c08b801e803b0004008801d226615ec01b800501de377201bc57b2a52000400891331b2a006408b4035806e581c094401d8002004489981888003))) (q (ReplayFast.packedGroup 6 0x18c17881fb0279004e1b6800d8012009c007800d0a1e05ec2ee8011024a014401185b3000a151c3de87c10e6e1b3c862860504a6097c80f80891b4500460078009024a16cc0058b9100220db400985d70bb22db40fd8a4680230484acd81e1148e175c2b3400f80120494011800b001e073c09d8011003a0052008c00f0012049400581cf002219dc002862f0612007c0a9806b258a02e4550865d1909007e004812500164a741c3400f80120494005800f0036018a00ec2f10241003e0088009024a008c00784c503e627ac042980b20ae41cc345930b20dd003e0048125004641a408b81bf00ba07f40fb90ed217a003c34590e907520d42008c009024a008c002862f0016032400e8011191a127469680b8803b0024092800b01920bc401181cf0276005682b81f32179001e003911e8023001c6d4400f800e4df2006c0070d55002e003800d223e002c0068019001e052c0a285d700a60d42007c009004600641b5858704860e9403f85aa801700342c3836b00320e94005807f093a090c0048023203d002e002800d0022003c3178007003200545b8800b01710056178801906d600240118003093a087400d802d20d217c42f78041021a07dc00e80812e21003e31780190d1219dc41880b90036035a006c00d000a002408b82e9004616cc68780a0801b0034001858700a2002401185b3022e0014317800f0236016468780b920d228f44a9850d10f600c46ca400f8486161c0068051022e00240078149000e161c02880030012009c0118011026e3fc480f84c5093a254c4f58da920320744097805f226e40240558f7e801f090c01194e8801b001c08b800d0b0e00143178211001e292c07d824325de296c6d480bd150a33e405c400f800e00340028211001216cc08b823112361764a288b41014200f4685400d801e003400a82e700b1005600385df000a003c1e980090b6600343448677027e49d40e98da92fad003e00685df0cee001431780090b665fb408d400d800a246c00380090b6600146b685df0612090cb2e8689039636a40f7847a800f00bc0044005802a001c0028009024a0bc4011800f20d22cac00e81dd001900560028009024a2c2c316800705e2008c2d98015093a07cc687801911f628c200ac005001204940018b2b000e0bc40118021003e28c400d8014801b00240118ddd0056003200ac1d90276415a002c587000e0bc40048023004a0054002882120e500560048023000e0bc400a8225000600a47f8824315820024011800705e200948398587002a089400193c320c6017c04b8f9920ae172c81a8d0d0b7208a41bc82bf00ce085c1a38054805300940048023002a08940018587037e40ac2e781f703fa002401186ef00f2038c0ab40258012008c00382f1002a089400181610b0e177404b85cf1cba09440129603038a04e40be818b001a200c8858574804b3fc42c99062802b161c003854501ee002401180150bba0bc42e785cd04a239742b7849d03e6117c22e887b0089005601480f7001200bc01380230a8a001c17886050fbe1f0c2a3850f002a06340e881f913d641a200ac029004a001c00a8ac0805303dc0128009005e008c2a280070b0e0bc430287e10fbe1d943e1854700522b041218da9017a16aa014c50f0012008c003858700a206341b695070036045cac38a22804b001c3448009005e1514418800f087600d200fc0070bb20b9c0148abc802b4bbc56a4007800e03f40048125022e008c174801500a208647f84015800e03f42ec82e9001204940958141025225543ec8721002a08641354015800e03f42ec8009024a04ac174812912aa1f643908015045a008c08b8061100d005600380fd05d2002409281410432099a003c01f000e008c0b582130029007e0948009024a04ac00d808f064a046200ac00300a2086480f81fb0939004e01780270b6605ec35585dd0a1e5392005c679024500260048033004a002c2bf822d0cee004c00a81012d6235b401b401580260094317800b0cee0054090905f0072291a00ac0130066002c2dc85df1c4a20c440986cf17e6006c08d4013804a18bc005801f0076004c01c82290235004e01d801f0066006c00585df002616e433b80250c5e559c0e985d7002a2914beb8049020a290201dc01f06da00cc012862f001615fc116867702420bc401c8a470bb24454a21826f014900e600d8032803f00cc012800b0cee0ddc080801f006f006c07a401f828a15fc43880330026009400580070b72177c1219031037e006c2be8ff3003e0fbc9b7821480670094317800b0afe08b433b8039006619fca2887650e7e431490b80a6806700ec2eb8039004a15fc1168019006600dc31e4033803200ca01dc039004a002c2bf822d0cee00ec2ec807d0e6a00dc884815507f608dc11085a90bba5694347403b8c5e19fca28873f218a01f482f80a68073004c012800b0cee001c0f681b10072072c08085d908220ca459b4039800e002c012862f0afe006406b85d70066073c2dc9694806f1cd4884800b1c4a001c09d80250afe08b401b868f0c7e2cf430e8120806f002c33b80250c5e1cfc33f857f0bba17e42fd905900f2173a009c07f002200942bf820d02aa472c009924d265e18c4005817f0fa2143c1168037021a0c7439a91092742173a01bc1ff0a1605d40b096790af9) (q (ReplayFast.packedGroup 3 0x2c00c8117043e073c09d80090046415a000c00f001204942d9800500160044184800102a6001c1b6836f02f601ac2ee80130fae59fc00640138016002409280050e6e4f3c006c01b1541001e0058009024a00140a982f1001e4b1490b8aa10ec21b3c09381fb19090006008800f00120494002800b0026003400a93cf0002143c2a387bd0f8e1e4c3b2801d242e05140fd8007027a03fc1a8401d8016485c07a4001800a00449e7800f001204942d9800b03561774000806303d203d2000c00f00120494028802303f6127400094e1003607e200ac009024a16cc005873b0e7a1b3c3e185470a1e06ac2ee86052d12) (ReplayFast.packedGroup 2 0x24092800b0002000c00380c90cee0484002810100fe03d2003c00100fe0044003800100060024092800b150200341bb800f1551004600380050002000c00481250c5e002c5cc801716d9003e00282f1279e045439d400d801204940058007150216cc0f0400785e200040018009024a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37475 : (runProg 6 (evenMask 217) (s37475,get4 s37475 0) p37475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h56 h64 h78 h84 h90 h91 h100 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37475 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R Z7594 u28 28),(R u1 Z4 1)⟩,⟨(R u78 Z798 78),(R Z4861 u106 106),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u114 Z1757 114),(R Z5599 u107 107),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6922 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4263 u90 90),(R Z7740 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1064 117),Z5263,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1996 7),Z5730,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3202 126),(R Z7072 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4443,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u120 120),(R Z5371 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2346 u125 125),(R Z6435 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3427,(R Z7223 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z631 78),Z4703,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1581,(R (R Z5474 u91 91) u107 107),Z1581,Z1581⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z6785,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3661,Z7420,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3939 u107 107),(R Z7624 u40 40),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z4903,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5625,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2948 57),(R Z6966 u40 40),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4311 u90 90),(R (R Z7760 u28 28) u40 40),(R u7 Z305 7)⟩,⟨Z1107,Z5293,Z1107,Z1107⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5772 u106 106),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3255,Z7104,Z3255,Z3255⟩⟩,⟨⟨Z503,(R Z4511 u100 100),Z503,Z503⟩,⟨Z1355,(R Z5396 u90 90),Z1355,Z1355⟩,⟨Z2412,(R (R Z6555 u28 28) u44 44),Z2412,Z2412⟩,⟨Z3510,Z7262,Z3510,Z3510⟩⟩,⟨⟨(R u78 Z692 78),(R Z4785 u90 90),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5511 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2647,(R Z6813 u40 40),Z2647,Z2647⟩,⟨Z3719,(R Z7463 u40 40),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4014 u107 107),(R Z7674 u44 44),(R u65 Z65 65)⟩,⟨(R u20 Z924 20),(R (R Z5213 u91 91) u107 107),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u117 Z1903 117),(R (R Z5664 u100 100) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3032 57),(R Z6995 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4342 u91 91),(R Z7791 u44 44),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R (R Z5326 u90 90) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5822,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3319,(R Z7153 u40 40),Z3319,Z3319⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4583 u106 106),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1470 u30 30),(R Z5430 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2452 u107 107),(R Z6726 u40 40),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3572,Z7290,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4804 u91 91) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1650,Z5534,Z1650,Z1650⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R Z6843 u28 28) u40 40),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3761,Z7499,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z141,Z4203,(R Z7713 u40 40),Z141⟩,⟨(R u20 Z983 20),(R Z5237 u106 106),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1954,(R Z5692 u100 100),Z1954,Z1954⟩,⟨Z3106,Z7025,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z365 71),Z4391,Z7830,(R u71 Z365 71)⟩,⟨Z1184,(R Z5345 u90 90),Z1184,Z1184⟩,⟨Z2310,Z6099,Z2310,Z2310⟩,⟨Z3373,Z7185,Z3373,Z3373⟩⟩,⟨⟨Z590,Z4621,Z590,Z590⟩,⟨(R u126 Z1530 126),(R (R Z5452 u91 91) u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2495,Z6750,Z2495,Z2495⟩,⟨Z3617,(R Z7379 u44 44),Z3617,Z3617⟩⟩,⟨⟨Z768,(R Z4826 u100 100),Z768,Z768⟩,⟨(R u65 Z1689 65),Z5565,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2832 56),(R Z6876 u40 40),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3832,(R Z7558 u40 40),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R Z7601 u44 44),(R u1 Z18 1)⟩,⟨Z803,(R Z4869 u107 107),Z803,Z803⟩,⟨Z1767,Z5607,Z1767,Z1767⟩,⟨(R u57 Z2935 57),(R Z6928 u44 44),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z247,(R (R Z4274 u90 90) u106 106),(R Z7745 u28 28),Z247⟩,⟨Z1077,(R Z5269 u106 106),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z5737,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3211,Z7079,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z431 65),Z4465,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R (R Z5375 u90 90) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2388 126),Z6507,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,(R Z7243 u40 40),Z3441,Z3441⟩⟩,⟨⟨Z641,Z4730,Z641,Z641⟩,⟨Z1589,(R Z5481 u91 91),Z1589,Z1589⟩,⟨Z2619,Z6790,Z2619,Z2619⟩,⟨Z3672,Z7437,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z35,Z3983,(R Z7628 u44 44),Z35⟩,⟨(R u65 Z851 65),(R Z5197 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,Z5633,Z1822,Z1822⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z6973,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4318 u91 91),(R (R Z7764 u28 28) u44 44),(R u7 Z316 7)⟩,⟨Z1119,Z5306,Z1119,Z1119⟩,⟨Z2083,(R Z5788 u106 106),Z2083,Z2083⟩,⟨(R Z3259 u125 125),(R Z7123 u40 40),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z517,Z4523,Z517,Z517⟩,⟨(R Z1364 u28 28),(R Z5410 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2423,(R Z6635 u40 40),Z2423,Z2423⟩,⟨Z3524,Z7270,Z3524,Z3524⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4789 u90 90) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1634,Z5516,Z1634,Z1634⟩,⟨(R Z2661 u113 113),(R Z6824 u40 40),(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3735,Z7472,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4022,(R Z7689 u28 28),(R u65 Z69 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5220 u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u117 Z1914 117),(R (R Z5671 u100 100) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z3046 121),Z7002,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4363 u91 91),(R Z7804 u44 44),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R (R Z5330 u90 90) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2210 u44 44),Z5845,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3326,(R (R Z7163 u40 40) u44 44),Z3326,Z3326⟩⟩,⟨⟨Z578,(R Z4590 u107 107),Z578,Z578⟩,⟨Z1475,(R (R Z5434 u91 91) u107 107),Z1475,Z1475⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6731,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3589,Z7326,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z725 7),(R Z4811 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1654,Z5541,Z1654,Z1654⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6847 u28 28),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3767,(R Z7517 u40 40),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4219 u107 107),(R (R Z7723 u40 40) u44 44),(R u20 Z161 20)⟩,⟨(R (R u20 Z994 20) u28 28),Z5242,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1963,(R (R Z5708 u106 106) u107 107),Z1963,Z1963⟩,⟨Z3116,(R Z7029 u40 40),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z369 71),Z4415,(R (R Z7843 u40 40) u44 44),(R u71 Z369 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R (R Z5353 u90 90) u100 100) u106 106),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2320 u46 46),Z6209,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3380,Z7193,Z3380,Z3380⟩⟩,⟨⟨Z594,Z4643,Z594,Z594⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5456 u91 91),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2500,Z6757,Z2500,Z2500⟩,⟨Z3632,(R Z7390 u40 40),Z3632,Z3632⟩⟩,⟨⟨(R Z779 u14 14),Z4836,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1700 65),Z5579,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2862 117),(R Z6880 u44 44),(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3854,(R Z7568 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R Z7607 u40 40),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4878,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,(R Z5612 u106 106),Z1779,Z1779⟩,⟨(R u57 Z2940 57),Z6939,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4282 u90 90),(R (R Z7750 u28 28) u44 44),(R u78 Z287 78)⟩,⟨Z1089,(R Z5276 u106 106),Z1089,Z1089⟩,⟨(R u71 Z2019 71),(R (R Z5753 u106 106) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3234 u64 64),(R Z7091 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z456,(R (R Z4478 u100 100) u107 107),Z456,Z456⟩,⟨(R u121 Z1279 121),(R (R Z5382 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2402,Z6525,Z2402,Z2402⟩,⟨Z3447,(R Z7249 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u78 Z683 78),Z4771,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1601 u91 91),(R Z5489 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2629,(R Z6796 u28 28),Z2629,Z2629⟩,⟨Z3707,(R Z7445 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3994,Z7632,(R u1 Z40 1)⟩,⟨(R u20 Z875 20),(R Z5203 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5646,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z3018,Z6981,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z320 71),(R Z4327 u91 91),(R Z7772 u44 44),(R u71 Z320 71)⟩,⟨(R Z1127 u118 118),(R (R (R Z5315 u90 90) u91 91) u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2095 57),(R Z5795 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3291 126),(R Z7130 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4547,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5419 u91 91) u100 100),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2431,(R Z6683 u40 40),Z2431,Z2431⟩,⟨Z3533,Z7276,Z3533,Z3533⟩⟩,⟨⟨(R u78 Z703 78),(R Z4794 u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1639,(R (R Z5522 u100 100) u106 106),Z1639,Z1639⟩,⟨(R Z2665 u113 113),Z6832,(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3741,(R Z7483 u44 44),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4042,(R Z7694 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u91 91),Z5224,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1931,(R (R Z5678 u100 100) u107 107),Z1931,Z1931⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7011 u40 40),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4374 u100 100),(R Z7812 u44 44),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R Z5335 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z5963,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3337,(R Z7167 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z582,(R Z4601 u107 107),Z582,Z582⟩,⟨Z1485,(R Z5441 u91 91),Z1485,Z1485⟩,⟨Z2482,Z6740,Z2482,Z2482⟩,⟨Z3595,(R Z7338 u40 40),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z740 71),Z4815,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1658,(R Z5549 u106 106),Z1658,Z1658⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6858 u40 40),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3789,(R Z7524 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4246,(R Z7728 u44 44),(R (R Z190 u84 84) u100 100)⟩,⟨Z1024,(R (R Z5249 u100 100) u107 107),Z1024,Z1024⟩,⟨(R Z1974 u118 118),(R Z5715 u106 106),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z3120 u122 122),Z7040,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4423 u100 100),(R Z7848 u40 40),(R u1 Z389 1)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5358 u90 90) u100 100),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2330,Z6269,Z2330,Z2330⟩,⟨Z3386,Z7199,Z3386,Z3386⟩⟩,⟨⟨Z598,Z4654,Z598,Z598⟩,⟨Z1555,(R Z5463 u91 91),Z1555,Z1555⟩,⟨Z2504,Z6762,Z2504,Z2504⟩,⟨Z3644,Z7404,Z3644,Z3644⟩⟩,⟨⟨(R u78 Z785 78),(R Z4844 u100 100),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1713,(R (R Z5588 u100 100) u106 106),Z1713,Z1713⟩,⟨(R u117 Z2866 117),Z6906,(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨Z3861,(R Z7584 u44 44),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3895,(R Z7614 u44 44),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z4887,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,(R Z5618 u107 107),Z1790,Z1790⟩,⟨(R u57 Z2944 57),(R Z6954 u40 40),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4295 u90 90),(R (R Z7754 u28 28) u40 40),(R u78 Z291 78)⟩,⟨(R Z1101 u30 30),Z5285,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2058,(R Z5763 u106 106),Z2058,Z2058⟩,⟨Z3245,Z7099,Z3245,Z3245⟩⟩,⟨⟨(R u78 Z467 78),(R Z4494 u100 100),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5389 u90 90) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2407,(R Z6541 u28 28),Z2407,Z2407⟩,⟨Z3471,(R Z7254 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z687 78),Z4776,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1605 u91 91),(R Z5502 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2638,Z6807,Z2638,Z2638⟩,⟨Z3713,(R Z7450 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4002 u100 100),(R (R Z7648 u28 28) u44 44),(R u1 Z44 1)⟩,⟨(R u20 Z918 20),(R Z5209 u91 91),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R Z1894 u53 53),(R Z5656 u100 100),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3022 57),(R Z6987 u40 40),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4334 u91 91) u107 107),Z7780,(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R (R Z5319 u90 90) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5810 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3303 126),(R Z7141 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z547,(R Z4559 u106 106),Z547,Z547⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5423 u91 91),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2448 u107 107),Z6718,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3566,(R Z7285 u40 40),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z710 7),(R Z4800 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1643,(R Z5527 u100 100),Z1643,Z1643⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6839 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3757,(R Z7491 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4191 u90 90),Z7703,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z976 20),Z5233,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5685 u100 100),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z3102,Z7019,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z361 71),(R Z4383 u106 106),(R Z7826 u40 40),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R Z5341 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z6015 u44 44),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3352,(R Z7178 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z586,(R Z4614 u107 107),Z586,Z586⟩,⟨(R Z1496 u125 125),(R (R (R Z5445 u91 91) u100 100) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2488,(R Z6744 u44 44),Z2488,Z2488⟩,⟨Z3613,(R Z7354 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),Z4819,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1669 1),(R Z5557 u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6867,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3828,(R Z7529 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4255 u90 90) u91 91),(R (R Z7736 u28 28) u40 40),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1053 117),(R Z5256 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1990 7),(R Z5723 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7046,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4433 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,(R (R Z5364 u90 90) u107 107),Z1222,Z1222⟩,⟨Z2339,Z6407,Z2339,Z2339⟩,⟨Z3415,(R Z7217 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z625,Z4670,Z625,Z625⟩,⟨Z1563,(R (R Z5468 u91 91) u106 106),Z1563,Z1563⟩,⟨(R (R Z2530 u50 50) u53 53),(R Z6774 u40 40),(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,⟨Z3653,Z7415,Z3653,Z3653⟩⟩,⟨⟨Z794,Z4854,Z794,Z794⟩,⟨Z1730,(R Z5593 u100 100),Z1730,Z1730⟩,⟨(R u56 Z2879 56),(R Z6912 u40 40),(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3866,(R Z7590 u28 28),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R Z7595 u28 28),(R u1 Z7 1)⟩,⟨(R u78 Z799 78),(R Z4863 u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5600,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z6923,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4266 u90 90) u100 100),(R Z7741 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1067 117),Z5266,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1997 7),Z5731,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3203 126),Z7075,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4450,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5372 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u126 Z2377 126),Z6443,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3430,Z7224,Z3430,Z3430⟩⟩,⟨⟨(R u78 Z632 78),Z4704,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1582,(R (R Z5476 u91 91) u107 107),Z1582,Z1582⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z6786,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨Z3663,Z7421,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3955,(R Z7625 u40 40),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R Z5193 u90 90) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5627,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2956 121),Z6968,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4312 u90 90),(R (R Z7761 u28 28) u40 40),(R u7 Z307 7)⟩,⟨Z1108,Z5296,Z1108,Z1108⟩,⟨(R Z2080 u120 120),(R Z5773 u106 106),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3256,Z7105,Z3256,Z3256⟩⟩,⟨⟨Z512,(R Z4515 u106 106),Z512,Z512⟩,⟨Z1358,(R Z5398 u90 90),Z1358,Z1358⟩,⟨Z2413,(R Z6559 u28 28),Z2413,Z2413⟩,⟨Z3512,Z7266,Z3512,Z3512⟩⟩,⟨⟨(R u78 Z693 78),(R Z4786 u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5512 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2649,(R Z6814 u44 44),Z2649,Z2649⟩,⟨Z3721,(R Z7469 u40 40),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4017,(R (R Z7678 u40 40) u44 44),(R u65 Z66 65)⟩,⟨(R u20 Z926 20),(R Z5214 u91 91),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u117 Z1905 117),(R (R Z5665 u100 100) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z3033 57),(R (R Z6996 u28 28) u40 40),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4343 u91 91),Z7796,(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z5327 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2200,Z5830,Z2200,Z2200⟩,⟨Z3321,(R Z7154 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z574,(R Z4584 u106 106),Z574,Z574⟩,⟨(R Z1471 u30 30),(R (R Z5431 u91 91) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2453 u107 107),(R Z6727 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3574,Z7295,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z720 7),(R Z4805 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1651,Z5535,Z1651,Z1651⟩,⟨(R u56 (R u20 Z2685 20) 56),(R (R Z6844 u28 28) u44 44),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3762,(R Z7502 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4211,(R Z7714 u44 44),(R u20 Z155 20)⟩,⟨(R u20 Z986 20),(R Z5238 u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1955,(R Z5700 u100 100),Z1955,Z1955⟩,⟨Z3107,Z7026,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z366 71),Z4394,Z7831,(R u71 Z366 71)⟩,⟨(R u20 Z1187 20),(R Z5347 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2316 u46 46),Z6103,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3375,Z7189,Z3375,Z3375⟩⟩,⟨⟨Z591,Z4623,Z591,Z591⟩,⟨(R u126 Z1535 126),(R (R Z5453 u91 91) u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2497,Z6751,Z2497,Z2497⟩,⟨Z3618,(R Z7383 u40 40),Z3618,Z3618⟩⟩,⟨⟨Z775,Z4827,Z775,Z775⟩,⟨(R u65 Z1692 65),Z5567,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2833 56),(R Z6877 u40 40),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3833,(R Z7559 u40 40),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,Z7602,(R u65 Z19 65)⟩,⟨Z804,(R Z4871 u107 107),Z804,Z804⟩,⟨Z1770,(R (R Z5608 u106 106) u107 107),Z1770,Z1770⟩,⟨(R u57 Z2936 57),Z6929,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4275 u90 90) u106 106),(R Z7747 u28 28),(R Z268 u14 14)⟩,⟨Z1079,(R Z5270 u106 106),Z1079,Z1079⟩,⟨(R u71 Z2013 71),Z5745,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3231,Z7082,Z3231,Z3231⟩⟩,⟨⟨Z436,Z4466,Z436,Z436⟩,⟨(R u57 Z1242 57),(R (R Z5377 u90 90) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6515 u40 40),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3443,(R Z7244 u44 44),Z3443,Z3443⟩⟩,⟨⟨Z644,(R Z4768 u90 90),Z644,Z644⟩,⟨Z1594,(R Z5483 u91 91),Z1594,Z1594⟩,⟨Z2620,Z6791,Z2620,Z2620⟩,⟨Z3674,(R Z7439 u40 40),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3986 u90 90),(R Z7629 u44 44),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R (R Z5198 u90 90) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,Z5636,Z1828,Z1828⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6975,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4319 u91 91),(R (R Z7765 u28 28) u44 44),(R u7 Z317 7)⟩,⟨(R Z1124 u118 118),Z5312,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2086 57),(R Z5789 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3260 u125 125),(R Z7124 u44 44),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z519,Z4524,Z519,Z519⟩,⟨(R Z1365 u28 28),(R Z5411 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2426,(R Z6639 u44 44),Z2426,Z2426⟩,⟨Z3528,(R Z7273 u40 40),Z3528,Z3528⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4790 u90 90) u107 107),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1635,Z5519,Z1635,Z1635⟩,⟨(R Z2662 u113 113),(R Z6825 u44 44),(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3737,(R (R Z7479 u40 40) u44 44),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4023,(R Z7690 u28 28),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R Z5221 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,(R (R Z5672 u100 100) u107 107),Z1919,Z1919⟩,⟨(R u121 Z3055 121),Z7003,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z334,(R Z4366 u91 91),(R (R Z7808 u40 40) u44 44),Z334⟩,⟨(R u71 Z1158 71),(R (R Z5331 u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2212 u44 44),Z5846,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3328,(R Z7164 u40 40),Z3328,Z3328⟩⟩,⟨⟨Z579,(R Z4591 u107 107),Z579,Z579⟩,⟨Z1476,(R Z5435 u91 91),Z1476,Z1476⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6733,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3591,Z7332,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z733 71),(R Z4812 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1655,(R (R Z5542 u106 106) u107 107),Z1655,Z1655⟩,⟨(R u117 Z2761 117),Z6849,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3773,(R Z7518 u44 44),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z163,Z4223,(R Z7724 u40 40),Z163⟩,⟨(R (R u20 Z995 20) u28 28),Z5245,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1965,(R Z5709 u106 106),Z1965,Z1965⟩,⟨Z3117,(R Z7031 u44 44),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z370 71),Z4418,(R (R Z7844 u40 40) u44 44),(R u71 Z370 71)⟩,⟨Z1196,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1196,Z1196⟩,⟨Z2321,(R Z6213 u40 40),Z2321,Z2321⟩,⟨Z3382,Z7195,Z3382,Z3382⟩⟩,⟨⟨Z595,Z4644,Z595,Z595⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5457 u91 91),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2501,(R Z6759 u40 40),Z2501,Z2501⟩,⟨Z3633,(R Z7391 u40 40),Z3633,Z3633⟩⟩,⟨⟨(R Z780 u14 14),Z4837,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1703 65),Z5580,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2863 117),Z6894,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3858,(R Z7578 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R Z7608 u44 44),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z4881,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1782,(R Z5615 u106 106),Z1782,Z1782⟩,⟨(R u57 Z2941 57),Z6946,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4283 u90 90),(R Z7751 u28 28),(R u78 Z288 78)⟩,⟨(R Z1097 u30 30),(R Z5277 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2021 71),(R (R Z5756 u106 106) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3235 u64 64),Z7092,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z460,(R Z4483 u100 100),Z460,Z460⟩,⟨(R u121 Z1280 121),(R (R Z5383 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2403,Z6527,Z2403,Z2403⟩,⟨Z3449,(R Z7250 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u78 Z684 78),(R Z4772 u100 100),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1602 u91 91),(R Z5492 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2632,Z6799,Z2632,Z2632⟩,⟨Z3708,(R Z7446 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3995,(R Z7633 u28 28),(R u1 Z41 1)⟩,⟨(R u114 Z897 114),(R Z5206 u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5652,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u57 Z3019 57),(R Z6982 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4330 u91 91) u106 106),Z7773,(R u71 Z321 71)⟩,⟨(R Z1128 u118 118),(R (R Z5316 u90 90) u91 91),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2099 57),(R Z5797 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3293 126),(R (R Z7132 u28 28) u40 40),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4551,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5420 u91 91),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2435,(R Z6689 u44 44),Z2435,Z2435⟩,⟨Z3534,(R Z7278 u40 40),Z3534,Z3534⟩⟩,⟨⟨(R u78 Z704 78),(R Z4797 u90 90),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1640,(R (R Z5523 u100 100) u107 107),Z1640,Z1640⟩,⟨Z2666,(R Z6834 u40 40),Z2666,Z2666⟩,⟨Z3752,(R Z7484 u44 44),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4043,(R Z7695 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z971 20),(R Z5225 u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1934,(R (R Z5679 u100 100) u107 107),Z1934,Z1934⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7012 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4375 u100 100),(R Z7813 u44 44),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z5338 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),Z5987,(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨Z3339,(R Z7168 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z583,(R Z4602 u107 107),Z583,Z583⟩,⟨Z1487,(R Z5442 u91 91),Z1487,Z1487⟩,⟨Z2484,Z6741,Z2484,Z2484⟩,⟨Z3596,(R Z7343 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z742 71),(R Z4816 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,(R Z5550 u106 106),Z1659,Z1659⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z6859 u44 44),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,⟨Z3823,(R (R Z7526 u28 28) u40 40),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4247,(R Z7729 u44 44),(R (R Z191 u84 84) u100 100)⟩,⟨Z1044,(R Z5250 u100 100),Z1044,Z1044⟩,⟨(R Z1975 u118 118),(R Z5716 u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3121 u122 122),Z7042,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z4427,(R Z7849 u44 44),(R u1 Z392 1)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z5361 u90 90) u100 100),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2332,(R Z6273 u40 40),Z2332,Z2332⟩,⟨Z3388,Z7200,Z3388,Z3388⟩⟩,⟨⟨Z599,Z4655,Z599,Z599⟩,⟨Z1557,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1557,Z1557⟩,⟨Z2505,Z6768,Z2505,Z2505⟩,⟨Z3645,(R Z7406 u40 40),Z3645,Z3645⟩⟩,⟨⟨(R u78 Z787 78),(R Z4847 u100 100),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1714,(R (R Z5589 u100 100) u107 107),Z1714,Z1714⟩,⟨Z2868,Z6908,Z2868,Z2868⟩,⟨Z3862,Z7586,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3911 u90 90),Z7615,(R u65 Z27 65)⟩,⟨(R u1 Z825 1),Z4888,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1791,(R Z5620 u107 107),Z1791,Z1791⟩,⟨(R u57 Z2945 57),(R Z6961 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4306 u90 90),(R Z7756 u28 28),(R u78 Z293 78)⟩,⟨(R Z1102 u30 30),Z5287,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2071,(R Z5766 u106 106),Z2071,Z2071⟩,⟨Z3246,Z7100,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z477 78),(R Z4495 u100 100),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1312 u28 28),(R Z5390 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2408,(R Z6543 u28 28),Z2408,Z2408⟩,⟨Z3472,(R Z7255 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z689 78),Z4782,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1606,(R Z5508 u91 91),Z1606,Z1606⟩,⟨Z2644,(R Z6808 u28 28),Z2644,Z2644⟩,⟨Z3715,(R Z7451 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4007,(R Z7650 u28 28),(R u65 Z62 65)⟩,⟨(R u20 Z919 20),(R (R Z5210 u91 91) u100 100),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1897 u53 53),(R Z5658 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3029 57),Z6989,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4335 u91 91) u107 107),Z7781,(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R (R Z5320 u90 90) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5816 u107 107),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3306 126),(R Z7147 u40 40),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z548,(R Z4570 u106 106),Z548,Z548⟩,⟨Z1447,(R Z5424 u91 91),Z1447,Z1447⟩,⟨(R Z2449 u107 107),Z6720,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3568,(R Z7287 u44 44),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4801 u91 91) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1644,(R Z5530 u100 100),Z1644,Z1644⟩,⟨(R u20 Z2675 20),(R Z6840 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3758,Z7494,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4195 u91 91),(R Z7707 u40 40),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z977 20),Z5234,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1949 u46 46),(R Z5686 u100 100),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3103,Z7021,Z3103,Z3103⟩⟩,⟨⟨(R u71 Z362 71),(R Z4386 u107 107),(R Z7827 u44 44),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R (R Z5342 u90 90) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2294 u100 100) u106 106),Z6049,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3353,Z7180,Z3353,Z3353⟩⟩,⟨⟨Z587,(R Z4615 u107 107),Z587,Z587⟩,⟨(R Z1497 u125 125),(R (R Z5446 u91 91) u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2489,Z6745,Z2489,Z2489⟩,⟨Z3614,(R Z7355 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z749 71),Z4821,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R Z5558 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2792 62),(R Z6869 u40 40),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3829,(R Z7541 u40 40),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4258 u90 90),(R (R Z7737 u28 28) u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5257 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1992 7),(R Z5724 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7048 u40 40),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4434 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),(R Z5365 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2342 u125 125),(R Z6409 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3422,Z7219,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z626 78),Z4671,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1566,(R (R Z5471 u91 91) u106 106),Z1566,Z1566⟩,⟨(R u114 Z2602 114),Z6780,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3654,Z7416,Z3654,Z3654⟩⟩,⟨⟨(R u78 Z795 78),Z4857,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1734,(R Z5596 u100 100),Z1734,Z1734⟩,⟨(R u56 Z2882 56),Z6916,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3868,(R Z7591 u28 28),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R Z7596 u28 28),(R u1 Z14 1)⟩,⟨(R u78 Z800 78),(R Z4866 u106 106),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1765,Z5603,Z1765,Z1765⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z6926,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4267 u90 90) u100 100),(R (R Z7743 u28 28) u40 40),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,Z5267,Z1070,Z1070⟩,⟨(R u71 Z2007 71),Z5733,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3209 126),(R Z7077 u40 40),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4451,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 Z2382 126),(R Z6493 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3433,Z7225,Z3433,Z3433⟩⟩,⟨⟨(R u78 Z635 78),Z4706,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1583,(R (R Z5479 u91 91) u107 107),Z1583,Z1583⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z6788 u40 40),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3670,(R Z7434 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3967,(R Z7626 u40 40),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R Z5195 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u107 107),Z5630,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2957 121),Z6969,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4314 u91 91),(R (R Z7762 u28 28) u40 40),(R u7 Z308 7)⟩,⟨Z1113,Z5297,Z1113,Z1113⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5781 u106 106),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3257,Z7120,Z3257,Z3257⟩⟩,⟨⟨Z514,(R Z4518 u107 107),Z514,Z514⟩,⟨Z1361,(R Z5401 u90 90),Z1361,Z1361⟩,⟨Z2415,(R Z6587 u44 44),Z2415,Z2415⟩,⟨Z3517,(R Z7267 u40 40),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4787 u90 90) u100 100),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5513,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2657,Z6815,Z2657,Z2657⟩,⟨Z3722,(R Z7470 u44 44),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4018,(R Z7679 u40 40),(R u65 Z67 65)⟩,⟨Z928,(R Z5215 u91 91),Z928,Z928⟩,⟨(R u117 Z1909 117),(R (R Z5667 u100 100) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3034 57),(R Z6998 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4350 u91 91),(R Z7798 u40 40),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R (R Z5328 u90 90) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2204,Z5831,Z2204,Z2204⟩,⟨Z3323,Z7155,Z3323,Z3323⟩⟩,⟨⟨Z575,(R Z4586 u106 106),Z575,Z575⟩,⟨(R Z1472 u30 30),(R Z5432 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2454,Z6728,Z2454,Z2454⟩,⟨Z3575,Z7314,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z722 7),(R Z4806 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1652,Z5537,Z1652,Z1652⟩,⟨(R u20 Z2686 20),(R Z6845 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3763,(R Z7512 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4215 u106 106),Z7716,(R u20 Z157 20)⟩,⟨(R u20 Z989 20),Z5239,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1957,(R Z5701 u100 100),Z1957,Z1957⟩,⟨Z3114,(R (R Z7027 u40 40) u44 44),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z367 71),Z4402,(R (R Z7833 u40 40) u44 44),(R u71 Z367 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5350 u90 90),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R Z2318 u46 46),Z6145,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3376,Z7191,Z3376,Z3376⟩⟩,⟨⟨Z592,Z4630,Z592,Z592⟩,⟨(R u126 (R u78 Z1536 78) 126),(R (R Z5454 u91 91) u106 106),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2498,Z6753,Z2498,Z2498⟩,⟨Z3619,(R (R Z7388 u40 40) u44 44),Z3619,Z3619⟩⟩,⟨⟨Z777,(R Z4829 u107 107),Z777,Z777⟩,⟨(R u65 Z1694 65),Z5570,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2834 56),(R Z6878 u44 44),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3835,(R Z7561 u44 44),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,Z7603,(R u65 Z20 65)⟩,⟨Z809,(R Z4875 u107 107),Z809,Z809⟩,⟨Z1771,(R Z5609 u106 106),Z1771,Z1771⟩,⟨(R u57 Z2938 57),Z6930,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4278 u90 90) u107 107),(R Z7748 u28 28),(R Z269 u14 14)⟩,⟨Z1082,(R Z5272 u106 106),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z5746,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3232 u64 64),Z7084,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z440,Z4467,Z440,Z440⟩,⟨(R u57 Z1244 57),(R (R Z5380 u90 90) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6517 u44 44),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3445,Z7246,Z3445,Z3445⟩⟩,⟨⟨Z651,(R Z4769 u91 91),Z651,Z651⟩,⟨Z1595,(R Z5486 u91 91),Z1595,Z1595⟩,⟨Z2623,Z6793,Z2623,Z2623⟩,⟨Z3675,Z7442,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3990 u91 91),Z7630,(R u1 Z37 1)⟩,⟨Z864,(R Z5200 u90 90),Z864,Z864⟩,⟨Z1834,Z5637,Z1834,Z1834⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6976,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4322 u91 91) u100 100),(R Z7766 u28 28),(R u71 Z318 71)⟩,⟨(R Z1125 u118 118),(R (R Z5313 u90 90) u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2089 57),(R Z5791 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3261 u125 125),Z7126,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z540 u91 91),Z4527,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1439,(R Z5417 u90 90),Z1439,Z1439⟩,⟨Z2429,(R (R Z6675 u40 40) u44 44),Z2429,Z2429⟩,⟨Z3530,(R Z7274 u44 44),Z3530,Z3530⟩⟩,⟨⟨(R u78 Z701 78),(R Z4791 u90 90),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1637,Z5520,Z1637,Z1637⟩,⟨(R Z2663 u113 113),Z6827,(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3738,(R Z7480 u40 40),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4030,(R (R Z7692 u28 28) u40 40),(R u65 Z71 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z5222,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1924,(R (R Z5673 u100 100) u107 107),Z1924,Z1924⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7004 u40 40),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4367 u91 91),(R Z7809 u40 40),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R Z5332 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2213 u44 44),Z5852,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3333,(R Z7165 u40 40),Z3333,Z3333⟩⟩,⟨⟨Z580,(R Z4594 u107 107),Z580,Z580⟩,⟨Z1481,(R Z5436 u91 91),Z1481,Z1481⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z6735,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3593,Z7334,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z736 71),Z4813,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1656,(R Z5544 u106 106),Z1656,Z1656⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z6851 u40 40),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,⟨Z3784,Z7520,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4227,(R Z7725 u40 40),(R Z188 u84 84)⟩,⟨(R (R u20 Z996 20) u28 28),Z5246,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1968,(R Z5710 u106 106),Z1968,Z1968⟩,⟨(R Z3118 u122 122),(R Z7032 u44 44),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z386,Z4419,(R (R Z7845 u40 40) u44 44),Z386⟩,⟨(R u56 Z1197 56),(R (R Z5355 u90 90) u100 100),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2323,(R Z6215 u40 40),Z2323,Z2323⟩,⟨Z3384,(R Z7197 u40 40),Z3384,Z3384⟩⟩,⟨⟨Z596,Z4646,Z596,Z596⟩,⟨Z1553,(R Z5459 u91 91),Z1553,Z1553⟩,⟨Z2502,(R Z6760 u44 44),Z2502,Z2502⟩,⟨Z3635,Z7398,Z3635,Z3635⟩⟩,⟨⟨(R Z782 u14 14),(R Z4838 u100 100),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1706 u113 113),Z5586,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u117 Z2864 117),Z6904,(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3859,Z7581,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,Z7609,(R u65 Z24 65)⟩,⟨(R u1 Z819 1),Z4882,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1787,(R Z5616 u106 106),Z1787,Z1787⟩,⟨(R u57 Z2942 57),Z6948,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z289,(R Z4288 u90 90),(R Z7752 u28 28),Z289⟩,⟨(R Z1098 u30 30),(R Z5280 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2022 71),(R (R Z5759 u106 106) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3242,Z7096,Z3242,Z3242⟩⟩,⟨⟨(R Z461 u14 14),(R Z4486 u100 100),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5385 u90 90) u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2404,(R Z6537 u28 28),Z2404,Z2404⟩,⟨Z3469,(R (R Z7252 u28 28) u40 40),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z685 78),Z4773,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1603,(R Z5493 u91 91),Z1603,Z1603⟩,⟨Z2634,(R Z6802 u44 44),Z2634,Z2634⟩,⟨Z3710,(R (R Z7448 u28 28) u40 40),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3998,(R Z7639 u44 44),(R u1 Z42 1)⟩,⟨(R u114 Z909 114),(R Z5207 u90 90),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1871,(R (R Z5653 u100 100) u106 106),Z1871,Z1871⟩,⟨(R u57 Z3020 57),Z6985,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4331 u91 91) u106 106),(R Z7777 u40 40),(R u71 Z322 71)⟩,⟨Z1129,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R Z5800 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3294 126),(R (R Z7133 u28 28) u44 44),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4554 u106 106) u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5421 u91 91) u106 106),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2437,(R Z6691 u44 44),Z2437,Z2437⟩,⟨Z3563,(R (R Z7283 u40 40) u44 44),Z3563,Z3563⟩⟩,⟨⟨Z705,(R Z4798 u90 90),Z705,Z705⟩,⟨Z1641,(R Z5524 u100 100),Z1641,Z1641⟩,⟨(R u56 Z2671 56),(R Z6835 u44 44),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3754,Z7486,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4044,Z7699,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z973 20),Z5227,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5680 u100 100),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7016,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4376 u100 100),(R (R Z7823 u40 40) u44 44),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R Z5339 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z6011 u40 40),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3341,Z7170,Z3341,Z3341⟩⟩,⟨⟨Z584,(R Z4603 u107 107),Z584,Z584⟩,⟨Z1490,(R (R Z5443 u91 91) u100 100),Z1490,Z1490⟩,⟨Z2485,Z6742,Z2485,Z2485⟩,⟨Z3606,Z7347,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z745 71),(R Z4817 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R Z5552 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z6864 u40 40),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,⟨Z3826,(R (R Z7527 u28 28) u44 44),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4251,(R Z7733 u28 28),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1046 u53 53),(R Z5251 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1976 u118 118),(R Z5717 u107 107),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z3123 u122 122),(R Z7043 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4430 u106 106),Z7852,(R u1 Z398 1)⟩,⟨(R u56 Z1202 56),(R (R Z5362 u90 90) u100 100),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2334,(R Z6311 u28 28),Z2334,Z2334⟩,⟨Z3390,(R Z7205 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z620 u14 14),Z4665,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1558,(R (R Z5465 u91 91) u106 106),Z1558,Z1558⟩,⟨Z2506,(R Z6769 u28 28),Z2506,Z2506⟩,⟨Z3647,Z7412,Z3647,Z3647⟩⟩,⟨⟨(R u78 Z788 78),(R Z4848 u100 100),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1723,(R Z5590 u100 100),Z1723,Z1723⟩,⟨Z2869,Z6909,Z2869,Z2869⟩,⟨Z3863,(R Z7588 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3915 u91 91),Z7616,(R u65 Z29 65)⟩,⟨(R u1 Z827 1),Z4896,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5623 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2946 57),Z6964,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z296,(R Z4307 u90 90),(R Z7757 u28 28),Z296⟩,⟨Z1103,Z5290,Z1103,Z1103⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5767 u106 106),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3247,(R Z7102 u40 40),Z3247,Z3247⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4506 u100 100),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5392 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2409,(R (R Z6549 u28 28) u40 40),Z2409,Z2409⟩,⟨Z3503,Z7258,Z3503,Z3503⟩⟩,⟨⟨(R u78 Z690 78),Z4783,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1614,(R Z5509 u100 100),Z1614,Z1614⟩,⟨Z2645,Z6811,Z2645,Z2645⟩,⟨Z3716,Z7454,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4010 u106 106),Z7654,(R u65 Z63 65)⟩,⟨(R u20 Z921 20),(R Z5211 u91 91),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u117 Z1900 117),(R Z5661 u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z3030 57),Z6990,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4338 u91 91),(R (R Z7787 u40 40) u44 44),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R (R Z5322 u90 90) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5818,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z3315 u120 120),(R Z7148 u44 44),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z551,(R Z4571 u106 106),Z551,Z551⟩,⟨Z1461,(R Z5426 u91 91),Z1461,Z1461⟩,⟨(R Z2450 u107 107),(R Z6721 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3569,(R Z7288 u44 44),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z714 7),(R Z4802 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1646,(R Z5531 u100 100),Z1646,Z1646⟩,⟨(R u20 Z2676 20),(R Z6841 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3759,(R Z7496 u40 40),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4199,(R Z7708 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z980 20),(R Z5235 u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1951,(R Z5688 u100 100),Z1951,Z1951⟩,⟨Z3104,(R Z7023 u44 44),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z363 71),(R Z4387 u107 107),(R Z7828 u44 44),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R (R Z5343 u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,Z6051,Z2295,Z2295⟩,⟨Z3355,Z7181,Z3355,Z3355⟩⟩,⟨⟨Z588,(R Z4618 u107 107),Z588,Z588⟩,⟨(R Z1498 u125 125),(R (R Z5447 u91 91) u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2490,Z6746,Z2490,Z2490⟩,⟨Z3615,(R (R Z7357 u28 28) u40 40),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z751 71),Z4824,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1674 1),Z5559,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2825,(R (R Z6874 u40 40) u44 44),Z2825,Z2825⟩,⟨Z3830,(R Z7548 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4259 u90 90),(R Z7738 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1058 117),(R Z5258 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1993 7),Z5725,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3181 62),(R Z7049 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4435 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5366 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2344 u125 125),(R Z6411 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3424,Z7220,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z628 78),Z4672,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1574,(R (R Z5472 u91 91) u106 106),Z1574,Z1574⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z6782,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨Z3656,(R Z7418 u40 40),Z3656,Z3656⟩⟩,⟨⟨(R u78 Z796 78),Z4858,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R Z1735 u50 50),(R Z5597 u100 100),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u56 Z2885 56),Z6920,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3873,(R (R Z7592 u28 28) u40 40),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3878,Z7598,(R u1 Z16 1)⟩,⟨Z801,(R Z4868 u107 107),Z801,Z801⟩,⟨Z1766,Z5606,Z1766,Z1766⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z6927 u40 40),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4271 u90 90),(R (R Z7744 u28 28) u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R (R Z5268 u106 106) u107 107),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z5736,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7078 u44 44),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4462,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R (R Z5374 u90 90) u106 106),Z1235,Z1235⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6495 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3439,Z7240,Z3439,Z3439⟩⟩,⟨⟨Z638,Z4707,Z638,Z638⟩,⟨Z1588,(R (R Z5480 u91 91) u107 107),Z1588,Z1588⟩,⟨Z2613,(R Z6789 u44 44),Z2613,Z2613⟩,⟨Z3671,Z7436,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3982,(R Z7627 u44 44),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R (R Z5196 u90 90) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,Z5631,Z1821,Z1821⟩,⟨(R u121 Z2963 121),(R Z6972 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4315 u91 91),(R (R Z7763 u28 28) u44 44),(R u7 Z309 7)⟩,⟨Z1114,Z5305,Z1114,Z1114⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5782 u106 106),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R Z3258 u125 125),Z7121,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z515,(R Z4519 u107 107),Z515,Z515⟩,⟨(R Z1363 u28 28),(R Z5402 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2420,(R Z6611 u40 40),Z2420,Z2420⟩,⟨Z3519,(R Z7268 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z696 78),(R Z4788 u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1633,Z5514,Z1633,Z1633⟩,⟨(R Z2660 u113 113),Z6816,(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3733,Z7471,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4019,(R Z7688 u28 28),(R u65 Z68 65)⟩,⟨Z943,(R Z5217 u91 91),Z943,Z943⟩,⟨(R u117 Z1911 117),(R (R Z5670 u100 100) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z3045 121),(R Z6999 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4362 u91 91),(R Z7799 u44 44),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z5329 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z5837,Z2207,Z2207⟩,⟨Z3325,Z7156,Z3325,Z3325⟩⟩,⟨⟨Z576,(R Z4587 u106 106),Z576,Z576⟩,⟨Z1473,(R (R Z5433 u91 91) u106 106),Z1473,Z1473⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6729,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3579,(R Z7322 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z723 7),(R Z4808 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1653,Z5540,Z1653,Z1653⟩,⟨(R u114 Z2694 114),(R Z6846 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3764,Z7515,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4218 u107 107),(R Z7719 u44 44),(R u20 Z160 20)⟩,⟨(R (R u20 Z992 20) u28 28),Z5240,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1961,(R Z5707 u100 100),Z1961,Z1961⟩,⟨Z3115,(R Z7028 u40 40),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z368 71),Z4403,(R Z7834 u40 40),(R u71 Z368 71)⟩,⟨(R u20 Z1193 20),(R Z5351 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2319 u46 46),Z6191,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3378,(R Z7192 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z593,Z4631,Z593,Z593⟩,⟨(R u126 Z1541 126),(R (R Z5455 u91 91) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2499,(R Z6754 u28 28),Z2499,Z2499⟩,⟨Z3620,(R Z7389 u40 40),Z3620,Z3620⟩⟩,⟨⟨Z778,Z4830,Z778,Z778⟩,⟨(R u65 Z1698 65),Z5571,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2842,(R Z6879 u44 44),Z2842,Z2842⟩,⟨Z3837,(R Z7563 u44 44),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,Z7604,(R u65 Z21 65)⟩,⟨Z811,Z4876,Z811,Z811⟩,⟨Z1773,(R Z5610 u106 106),Z1773,Z1773⟩,⟨(R u57 Z2939 57),Z6931,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z270,(R (R Z4279 u90 90) u107 107),(R (R Z7749 u28 28) u40 40),Z270⟩,⟨Z1088,(R Z5275 u106 106),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z5752,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3233 u64 64),(R Z7090 u40 40),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z450,(R (R Z4474 u100 100) u106 106),Z450,Z450⟩,⟨(R u57 Z1248 57),(R (R Z5381 u90 90) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,(R Z6519 u44 44),Z2401,Z2401⟩,⟨Z3446,(R Z7248 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z680 78),Z4770,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1600 u91 91),(R Z5487 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2625,Z6795,Z2625,Z2625⟩,⟨Z3677,(R Z7444 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3993,Z7631,(R u1 Z39 1)⟩,⟨Z869,(R Z5201 u90 90),Z869,Z869⟩,⟨(R (R Z1839 u40 40) u44 44),Z5645,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6979,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4324 u91 91) u100 100),(R Z7768 u28 28),(R u71 Z319 71)⟩,⟨(R Z1126 u118 118),(R (R Z5314 u90 90) u91 91),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2091 57),(R Z5794 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3263 u125 125),(R Z7128 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z541 u107 107),Z4535,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5418 u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2430,(R Z6681 u40 40),Z2430,Z2430⟩,⟨Z3531,Z7275,Z3531,Z3531⟩⟩,⟨⟨(R u78 Z702 78),(R Z4792 u90 90),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1638,(R Z5521 u100 100),Z1638,Z1638⟩,⟨Z2664,(R Z6829 u28 28),Z2664,Z2664⟩,⟨Z3739,(R Z7481 u40 40),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,Z4031,(R (R Z7693 u28 28) u44 44),Z88⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5223 u100 100),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1930,(R (R Z5675 u100 100) u107 107),Z1930,Z1930⟩,⟨Z3071,Z7006,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z336 7),Z4371,(R Z7810 u40 40),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R Z5333 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2287,Z5868,Z2287,Z2287⟩,⟨Z3335,(R Z7166 u40 40),Z3335,Z3335⟩⟩,⟨⟨Z581,(R Z4595 u107 107),Z581,Z581⟩,⟨Z1484,(R Z5438 u91 91),Z1484,Z1484⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z6738 u28 28),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3594,Z7337,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z739 71),(R Z4814 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1657,(R Z5546 u106 106),Z1657,Z1657⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z6852 u44 44),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,⟨Z3787,(R Z7522 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4235,(R Z7727 u44 44),(R Z189 u100 100)⟩,⟨Z1023,(R (R Z5248 u100 100) u106 106),Z1023,Z1023⟩,⟨(R Z1971 u118 118),(R Z5712 u106 106),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z3119 u122 122),Z7035,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z387,(R Z4422 u100 100),(R Z7846 u40 40),Z387⟩,⟨(R u56 Z1198 56),(R (R Z5356 u90 90) u100 100),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2325,(R Z6219 u44 44),Z2325,Z2325⟩,⟨Z3385,(R Z7198 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z597,Z4647,Z597,Z597⟩,⟨Z1554,(R Z5462 u91 91),Z1554,Z1554⟩,⟨Z2503,Z6761,Z2503,Z2503⟩,⟨Z3642,Z7400,Z3642,Z3642⟩⟩,⟨⟨Z783,(R Z4841 u100 100),Z783,Z783⟩,⟨Z1712,(R Z5587 u100 100),Z1712,Z1712⟩,⟨(R u117 Z2865 117),Z6905,(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z3860,(R Z7583 u40 40),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R Z7613 u40 40),(R u65 Z25 65)⟩,⟨(R u1 Z821 1),Z4884,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1788,(R Z5617 u107 107),Z1788,Z1788⟩,⟨(R u57 Z2943 57),(R Z6949 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4294 u90 90),(R Z7753 u28 28),(R u78 Z290 78)⟩,⟨(R Z1100 u30 30),(R Z5283 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5761 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3243,(R Z7097 u28 28),Z3243,Z3243⟩⟩,⟨⟨(R Z462 u14 14),(R Z4487 u100 100),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5388 u90 90) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2406,(R Z6539 u28 28),Z2406,Z2406⟩,⟨Z3470,(R (R Z7253 u28 28) u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z686 78),(R Z4775 u107 107),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1604 u91 91),(R Z5501 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2635,Z6804,Z2635,Z2635⟩,⟨Z3712,(R (R Z7449 u28 28) u44 44),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3999,(R (R Z7647 u28 28) u40 40),(R u1 Z43 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5208 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,(R (R Z5654 u100 100) u107 107),Z1893,Z1893⟩,⟨(R u57 Z3021 57),Z6986,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4332 u91 91) u106 106),(R Z7778 u44 44),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R Z5809 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3302 126),(R Z7135 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z546,(R (R Z4555 u106 106) u107 107),Z546,Z546⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5422 u91 91) u107 107),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2443,Z6716,Z2443,Z2443⟩,⟨Z3564,(R Z7284 u40 40),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z707 7),(R Z4799 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1642,(R Z5525 u100 100),Z1642,Z1642⟩,⟨(R u56 Z2672 56),Z6837,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3756,Z7490,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4046,(R Z7701 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z974 20),Z5228,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5682 u100 100),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7018 u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4379,(R Z7825 u40 40),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R (R Z5340 u90 90) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R Z6013 u44 44),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨Z3351,Z7173,Z3351,Z3351⟩⟩,⟨⟨Z585,(R Z4604 u107 107),Z585,Z585⟩,⟨(R Z1495 u125 125),(R (R (R Z5444 u91 91) u100 100) u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2487,(R Z6743 u40 40),Z2487,Z2487⟩,⟨Z3611,(R Z7348 u40 40),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),Z4818,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),(R Z5554 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6865 u44 44),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3827,(R Z7528 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4254 u90 90) u91 91),(R Z7734 u28 28),Z194⟩,⟨(R Z1047 u53 53),(R Z5253 u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1977,(R Z5720 u107 107),Z1977,Z1977⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7045,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4431 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1210,(R (R Z5363 u90 90) u106 106),Z1210,Z1210⟩,⟨Z2336,Z6325,Z2336,Z2336⟩,⟨Z3413,(R Z7210 u40 40),Z3413,Z3413⟩⟩,⟨⟨(R Z621 u14 14),Z4667,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1560,(R (R Z5466 u91 91) u106 106),Z1560,Z1560⟩,⟨(R u57 Z2521 57),Z6773,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3651,(R Z7413 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z790,Z4851,Z790,Z790⟩,⟨Z1725,(R Z5591 u100 100),Z1725,Z1725⟩,⟨(R Z2876 u120 120),Z6911,(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨Z3864,(R Z7589 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3919,(R (R Z7623 u40 40) u44 44),(R u65 Z30 65)⟩,⟨(R u1 Z828 1),Z4897,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1814 u100 100),(R Z5624 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2947 57),Z6965,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4310 u90 90),(R (R (R Z7759 u28 28) u40 40) u44 44),(R u7 Z302 7)⟩,⟨Z1105,Z5291,Z1105,Z1105⟩,⟨(R Z2078 u100 100),(R Z5769 u106 106),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3254,(R Z7103 u44 44),Z3254,Z3254⟩⟩,⟨⟨Z493,(R Z4510 u100 100),Z493,Z493⟩,⟨Z1353,(R Z5395 u90 90),Z1353,Z1353⟩,⟨Z2411,(R (R Z6551 u28 28) u40 40),Z2411,Z2411⟩,⟨Z3505,(R Z7261 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4784 u90 90) u91 91),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5510,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2646,Z6812,Z2646,Z2646⟩,⟨Z3718,(R Z7457 u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4011 u106 106),Z7657,(R u65 Z64 65)⟩,⟨(R u20 Z922 20),(R (R Z5212 u91 91) u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1902,(R Z5662 u100 100),Z1902,Z1902⟩,⟨(R u57 Z3031 57),(R Z6994 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4339 u91 91),(R Z7789 u40 40),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R (R Z5325 u90 90) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2161 u46 46),Z5821,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3317,Z7149,Z3317,Z3317⟩⟩,⟨⟨Z557,(R Z4582 u106 106),Z557,Z557⟩,⟨(R Z1469 u30 30),(R Z5429 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2451,Z6725,Z2451,Z2451⟩,⟨Z3570,(R Z7289 u44 44),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4803 u91 91) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,(R Z5532 u106 106),Z1649,Z1649⟩,⟨(R u56 Z2683 56),(R Z6842 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3760,(R Z7497 u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4201,Z7709,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z982 20),Z5236,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1952,(R Z5691 u100 100),Z1952,Z1952⟩,⟨Z3105,Z7024,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z364 71),Z4389,(R Z7829 u44 44),(R u71 Z364 71)⟩,⟨Z1182,(R Z5344 u90 90),Z1182,Z1182⟩,⟨Z2306,Z6097,Z2306,Z2306⟩,⟨Z3372,(R Z7183 u40 40),Z3372,Z3372⟩⟩,⟨⟨Z589,(R Z4619 u107 107),Z589,Z589⟩,⟨(R Z1499 u125 125),(R (R Z5449 u91 91) u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2491,Z6749,Z2491,Z2491⟩,⟨Z3616,(R Z7359 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z758,Z4825,Z758,Z758⟩,⟨(R u1 Z1675 1),Z5564,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u56 Z2830 56),(R Z6875 u40 40),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3831,(R (R Z7557 u40 40) u44 44),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4262 u90 90),(R Z7739 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1062 117),Z5260,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1995 7),Z5727,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7051,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4439,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5368 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2345 u125 125),(R Z6431 u40 40),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3425,(R Z7222 u40 40),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z629 78),Z4702,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1579,(R (R Z5473 u91 91) u107 107),Z1579,Z1579⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z6783 u28 28),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3658,(R Z7419 u44 44),Z3658,Z3658⟩⟩,⟨⟨(R u78 Z797 78),(R Z4860 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u114 Z1744 114),(R Z5598 u106 106),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6921,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3874,(R (R Z7593 u28 28) u44 44),Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37475 ok37475)
