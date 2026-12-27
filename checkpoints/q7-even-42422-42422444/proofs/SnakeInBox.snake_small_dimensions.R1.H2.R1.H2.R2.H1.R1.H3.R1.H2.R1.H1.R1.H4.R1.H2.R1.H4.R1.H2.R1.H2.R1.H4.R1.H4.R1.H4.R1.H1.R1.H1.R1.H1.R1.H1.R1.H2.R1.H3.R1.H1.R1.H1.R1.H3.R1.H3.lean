import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s13955 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 974947) (lf 125351037075480) (lf 864793389076840506)) (node (lf 1333091880732508196) (lf 3309867) (lf 85767947468828) (lf 136347495645256)) (node (lf 4362592287) (lf 3441003) (lf 1026943867054456872) (lf 12348686358)) (node (lf 1843297) (lf 102260353220619) (lf 102260621656116) (lf 1843297))) (node (node (lf 18143619768341) (lf 2039929) (lf 85767007567900) (lf 1008908577555562554)) (node (lf 3288719403) (lf 3391803) (lf 94563771711528) (lf 1117015860944044108)) (node (lf 47833655337027) (lf 3424633) (lf 8264961094718503436332) (lf 12348932176)) (node (lf 13134604257418382426148) (lf 7114276875) (lf 7114129460) (lf 13134604257418382426148))) (node (node (lf 51129237020685) (lf 210014640652350) (lf 85767947190300) (lf 1008911876090331200)) (node (lf 1387172460461588500) (lf 3244363) (lf 864791188308672552) (lf 125351439925338)) (node (lf 5436465227) (lf 3408255) (lf 94563100852268) (lf 5436465227)) (node (lf 13355938164705535475754) (lf 123151745089560) (lf 123152416636980) (lf 13355938164705535475754))) (node (node (lf 53330676293661) (lf 3293455) (lf 864776896133988380) (lf 5771984968)) (node (lf 1414162721943142426) (lf 3375457) (lf 5100863528) (lf 101165404733452)) (node (lf 1558296054712582170) (lf 85767946993675) (lf 1116987273641672748) (lf 1558296054712582170)) (node (lf 7449960551) (lf 102259682131992) (lf 1116992771199664182) (lf 7449960551)))) (node (node (node (lf 106507) (lf 991349) (lf 123151745466392) (lf 102260353335354)) (node (lf 58827831877675) (lf 3522861) (lf 1026906483659063324) (lf 1117015860944044104)) (node (lf 1581121) (lf 3285391) (lf 864785690750517292) (lf 15569911830)) (node (lf 1585320401457348640) (lf 6040420359) (lf 105558217064500) (lf 1585320401457348640))) (node (node (lf 153933775577108) (lf 17249018041) (lf 85769020833820) (lf 8486511182484352008250)) (node (lf 7449468967) (lf 3375425) (lf 1035922479140667432) (lf 136347495776332)) (node (lf 1477224663142154308) (lf 3539321) (lf 837764094462738476) (lf 15570026576)) (node (lf 15839592677) (lf 1117015860944044043) (lf 123151745384500) (lf 15839592677))) (node (node (lf 1286298) (lf 17249018049) (lf 819740898920677404) (lf 105559156768832)) (node (lf 11437512780695877238806) (lf 3178833) (lf 1116992771199516712) (lf 1117018059967381604)) (node (lf 53331750395977) (lf 3539327) (lf 94565114118188) (lf 53331750395977)) (node (lf 893035) (lf 94564040146968) (lf 136347495776308) (lf 893035))) (node (node (lf 2885984291) (lf 3490073) (lf 85767007830044) (lf 126450682921032)) (node (lf 12953559227) (lf 3514795) (lf 136347495497768) (lf 15569518604)) (node (lf 6241869853) (lf 5100601351) (lf 1026915280154820652) (lf 6241869853)) (node (lf 909391) (lf 105557948629016) (lf 100062672289846) (lf 909391)))) (node (node (node (lf 42334217805837) (lf 8121147479) (lf 126450683035672) (lf 102261695512634)) (node (lf 26941055131685) (lf 3424565) (lf 9150593952646429409308) (lf 136347495776328)) (node (lf 1153027620231151800) (lf 3457393) (lf 1008900880973856812) (lf 12348424228)) (node (lf 6913040483) (lf 136347495530503) (lf 105560230330420) (lf 6913040483))) (node (node (lf 1523867) (lf 893021) (lf 774704902915325980) (lf 105558217130048)) (node (lf 4362477613) (lf 3506497) (lf 4832264232) (lf 136347495645270)) (node (lf 99739700883462732043010058) (lf 3391869) (lf 9150422824656682041388) (lf 99739700883462732043010058)) (node (lf 13208400242012120989734) (lf 1026906483658555416) (lf 6040502324) (lf 13208400242012120989734))) (node (node (lf 1540253) (lf 3449251) (lf 8412535038512355262492) (lf 1116998268757917760)) (node (lf 12752183462) (lf 3391835) (lf 102261695397928) (lf 12348989520)) (node (lf 12396644407632502292552) (lf 5100470279) (lf 1026915279751970860) (lf 12396644407632502292552)) (node (lf 893029) (lf 5100699672) (lf 864791188845625398) (lf 893029))) (node (node (lf 55528894308389) (lf 3490077) (lf 85769021095964) (lf 123151745466440)) (node (lf 12953559197) (lf 3457381) (lf 7114162216) (lf 7382581260)) (node (lf 12839366271999406604316) (lf 5100699659) (lf 100060390408244) (lf 12839366271999406604316)) (node (lf 7449747505) (lf 1026926274868150296) (lf 1008906378532306998) (lf 7449747505)))) (node (node (node (lf 29139004497941) (lf 974903) (lf 136347495776280) (lf 1116994970222952506)) (node (lf 11068532859376786243596) (lf 3359031) (lf 837764092583575592) (lf 125351037190220)) (node (lf 5033730115) (lf 3391859) (lf 7084369473998944649260) (lf 15570763824)) (node (lf 7181459491) (lf 7114244107) (lf 6040387636) (lf 7181459491))) (node (node (lf 15944730714125) (lf 1941693) (lf 9150359765465805717532) (lf 1035933474257174592)) (node (lf 3959857203) (lf 3408201) (lf 123151745187880) (lf 1026943867054456922)) (node (lf 51132727140421) (lf 3506557) (lf 864785692495446060) (lf 51132727140421)) (node (lf 136904835916005) (lf 4832165912) (lf 123151745499188) (lf 136904835916005))) (node (node (lf 6375858207) (lf 3162383) (lf 837755298638151708) (lf 105560230543424)) (node (lf 16644571321) (lf 3539291) (lf 105559156588584) (lf 7852638288)) (node (lf 52233044189259) (lf 819740897712504843) (lf 1116987273641639980) (lf 52233044189259)) (node (lf 7315693613) (lf 136347495333912) (lf 100061330079798) (lf 7315693613))) (node (node (lf 88859811084653856798556166) (lf 3309863) (lf 1026906483658948636) (lf 136347495612488)) (node (lf 4362592315) (lf 3424615) (lf 123151745499176) (lf 15569518612)) (node (lf 6510338127) (lf 7113965579) (lf 100062672109620) (lf 6510338127)) (node (lf 202317387923504) (lf 126450682888216) (lf 9150593966940080570422) (lf 202317387923504))))) (node (node (node (node (lf 188423) (lf 974899) (lf 7114162200) (lf 8265006138411358617658)) (node (lf 162730942472230) (lf 3375405) (lf 1008892084881113116) (lf 1026943867054456904)) (node (lf 4228341815) (lf 3457387) (lf 1117015860944044072) (lf 12348801046)) (node (lf 53332690051153) (lf 102260621656075) (lf 1008908577555300404) (lf 53332690051153))) (node (node (lf 1261025489527685140) (lf 206716307161204) (lf 85767947091996) (lf 102261695660090)) (node (lf 3288719399) (lf 3473723) (lf 94564040146984) (lf 125351439925324)) (node (lf 47834058006599) (lf 3449251) (lf 8412535047308448284716) (lf 15570026564)) (node (lf 13134604257418382180388) (lf 136347495645191) (lf 136347495497780) (lf 13134604257418382180388))) (node (node (lf 10478164982626875818004) (lf 210014640521278) (lf 1008892084880834588) (lf 1026926274868248640)) (node (lf 1499191) (lf 3375437) (lf 100060390408232) (lf 1117018059967332442)) (node (lf 6376005711) (lf 3441023) (lf 94563771940908) (lf 6376005711)) (node (lf 13355938164705535279146) (lf 7113867288) (lf 1117015860944044084) (lf 13355938164705535279146))) (node (node (lf 53330676293657) (lf 3227927) (lf 864776896402423836) (lf 6040420424)) (node (lf 105015911211163) (lf 3408225) (lf 5771952168) (lf 84667361607692)) (node (lf 1558297154224209946) (lf 1008892084880637963) (lf 8412724198492798189612) (lf 1558297154224209946)) (node (lf 909419) (lf 102260621656088) (lf 100061598548022) (lf 909419)))) (node (node (node (lf 221195) (lf 958565) (lf 136347495612440) (lf 102260621770810)) (node (lf 90067113590792198824411146) (lf 3178801) (lf 85769021243420) (lf 125351439925320)) (node (lf 175926223028272) (lf 3375473) (lf 94562832252972) (lf 101165404782618)) (node (lf 1585320401457250336) (lf 6040420363) (lf 105558888153140) (lf 1585320401457250336))) (node (node (lf 1269787) (lf 16712016057) (lf 1116978477548240924) (lf 1008908578226700346)) (node (lf 4362477615) (lf 3408193) (lf 94565113888808) (lf 123151745499222)) (node (lf 180325276262470) (lf 3187075) (lf 837764094731173932) (lf 180325276262470)) (node (lf 1892455) (lf 136347495776267) (lf 125351037075508) (lf 1892455))) (node (node (lf 12617752730) (lf 17248821441) (lf 819740899189112860) (lf 1008911876090413120)) (node (lf 105015777091751) (lf 3359063) (lf 102259413696552) (lf 7852507168)) (node (lf 5436448841) (lf 102258473893899) (lf 94563771973676) (lf 5436448841)) (node (lf 7315742821) (lf 1026915279751708696) (lf 837769591081353270) (lf 7315742821))) (node (node (lf 55528894275619) (lf 3375389) (lf 85767947354140) (lf 7114162248)) (node (lf 12685107373) (lf 3375461) (lf 6040420392) (lf 93463454760972)) (node (lf 6510321741) (lf 5100601355) (lf 9150611975841031946284) (lf 6510321741)) (node (lf 909359) (lf 105558217064472) (lf 1116992771199696950) (lf 909359)))) (node (node (node (lf 9961593105864873558022) (lf 8121147447) (lf 7114276888) (lf 102260621803578)) (node (lf 59926403915789) (lf 3473717) (lf 1116978477548781596) (lf 7114244172)) (node (lf 1153027620231151800) (lf 3482023) (lf 1026915279751774252) (lf 15569649700)) (node (lf 7181475939) (lf 136347495530507) (lf 1116998268757737524) (lf 7181475939))) (node (node (lf 1286173) (lf 208914994790492) (lf 774704903854850076) (lf 105558888218688)) (node (lf 4362477609) (lf 3522881) (lf 5100699688) (lf 1117015860944044118)) (node (lf 44535388921925) (lf 3416479) (lf 864785691287486508) (lf 44535388921925)) (node (lf 1900775) (lf 85769020735512) (lf 123151745466420) (lf 1900775))) (node (node (lf 2214846491) (lf 3482023) (lf 9150404801462079504412) (lf 1008911876090445888)) (node (lf 136902151184567) (lf 3440987) (lf 1116994970222805032) (lf 12348989550)) (node (lf 52232641372183) (lf 5771558923) (lf 94565114150956) (lf 52232641372183)) (node (lf 893005) (lf 5771788312) (lf 864791190053584950) (lf 893005))) (node (node (lf 55528894341157) (lf 3522845) (lf 85767678951452) (lf 125351037157448)) (node (lf 12684992669) (lf 3539301) (lf 136347495530536) (lf 101165404733460)) (node (lf 53332690034775) (lf 5771788299) (lf 100060658843700) (lf 53332690034775)) (node (lf 202317522370640) (lf 105560230330392) (lf 100062672404534) (lf 202317522370640)))) (node (node (node (lf 47832447000599) (lf 7986798679) (lf 774704900767809564) (lf 102260621885498)) (node (lf 129754989961386) (lf 3408183) (lf 864785690750451752) (lf 7114276940)) (node (lf 55530236715075) (lf 3252619) (lf 819749695013699628) (lf 127556100014128)) (node (lf 1876069) (lf 136347495612423) (lf 123151745351732) (lf 1876069))) (node (node (lf 18143888187405) (lf 17181802684) (lf 864776894657495068) (lf 105560230395968)) (node (lf 3959873587) (lf 3424585) (lf 126450682724392) (lf 1035951066443415642)) (node (lf 59928820162629) (lf 3539325) (lf 8412580083304722071596) (lf 59928820162629)) (node (lf 16644907236) (lf 5100601368) (lf 7114276916) (lf 16644907236))) (node (node (lf 35736342749213) (lf 3211535) (lf 9150422815860589019164) (lf 1116998268757950528)) (node (lf 1531963) (lf 3178845) (lf 1026926274868150312) (lf 7852638302)) (node (lf 1558297154291458122) (lf 837755296490422283) (lf 1008900880974168108) (lf 1558297154291458122)) (node (lf 7315497005) (lf 100060390408216) (lf 1008906378532159542) (lf 7315497005))) (node (node (lf 1491111) (lf 3408169) (lf 1035913683047907356) (lf 123151745499208)) (node (lf 35738356211743) (lf 3457383) (lf 125351037190184) (lf 12348588052)) (node (lf 6376087639) (lf 837769590141796363) (lf 1116992771199516724) (lf 6376087639)) (node (lf 974965) (lf 7114129432) (lf 1116992771199942710) (lf 974965))))) (node (node (node (node (lf 319495) (lf 811059) (lf 136347495530520) (lf 9150449853951027707962)) (node (lf 162730942472228) (lf 3391789) (lf 1116978477548617756) (lf 1035951066443415624)) (node (lf 106115691405495) (lf 3506539) (lf 1117018059967332392) (lf 15570763798)) (node (lf 53332555735073) (lf 123151745351687) (lf 1116994970222805044) (lf 53332555735073))) (node (node (lf 153933305790484) (lf 206716307161204) (lf 1008892084880736284) (lf 1116994970223067194)) (node (lf 4228259887) (lf 3506491) (lf 1008900880973791272) (lf 1117018059967332428)) (node (lf 56630687899719) (lf 3473785) (lf 837764093523214380) (lf 7382630470)) (node (lf 15839592677) (lf 136347495645195) (lf 5771984948) (lf 15839592677))) (node (node (lf 10478164980977407000588) (lf 210014103650366) (lf 1026906483658752028) (lf 105560230428736)) (node (lf 11437512784544503578662) (lf 3440973) (lf 100060658843688) (lf 136347495776346)) (node (lf 6375989323) (lf 3473791) (lf 94564040376364) (lf 6375989323)) (node (lf 13355929156955920744490) (lf 136347495235608) (lf 125351439925300) (lf 13355929156955920744490))) (node (node (lf 10625756950164884652056) (lf 3408153) (lf 8265006121918684200988) (lf 123151745384520)) (node (lf 104466222637226) (lf 3440993) (lf 123151745351720) (lf 127553683800076)) (node (lf 6510321755) (lf 3489988619) (lf 1008900881645305900) (lf 6510321755)) (node (lf 7449960527) (lf 1008908577555300376) (lf 1008906378532192310) (lf 7449960527)))) (node (node (node (lf 352267) (lf 958517) (lf 123151745499160) (lf 1008908577555415098)) (node (lf 1409195) (lf 3375413) (lf 1116978477548650524) (lf 1117018059967332424)) (node (lf 175926223028256) (lf 3408241) (lf 94563100688428) (lf 127553683849242)) (node (lf 1585320401323032608) (lf 123151745384459) (lf 105559156588596) (lf 1585320401323032608))) (node (node (lf 50031738724379) (lf 140754200363192) (lf 774704901304713244) (lf 9150593969139103825978)) (node (lf 35737416605737) (lf 3440961) (lf 1116987273641295912) (lf 125351037190230)) (node (lf 180325276262468) (lf 3219847) (lf 8264979109117012951084) (lf 180325276262468)) (node (lf 13208400242012121219142) (lf 85766739034136) (lf 7114162228) (lf 13208400242012121219142))) (node (node (lf 12617752730) (lf 3195139) (lf 819740900128636956) (lf 1026926274868330560)) (node (lf 104465954168998) (lf 3424599) (lf 102260621656104) (lf 91267317743654)) (node (lf 6510223437) (lf 4832034823) (lf 94564040409132) (lf 6510223437)) (node (lf 7315742797) (lf 105557411659800) (lf 837769592289312822) (lf 7315742797))) (node (node (lf 29140078370853) (lf 3391773) (lf 1008892084880998428) (lf 136347495530568)) (node (lf 12685107357) (lf 3391845) (lf 123151745384488) (lf 104458571202572)) (node (lf 6510321693) (lf 94561490010123) (lf 1116987273641803820) (lf 6510321693)) (node (lf 7449960551) (lf 105558888153112) (lf 100061598629942) (lf 7449960551)))) (node (node (node (lf 29138736029715) (lf 974951) (lf 136347495645208) (lf 1008908577555447866)) (node (lf 11068532859376786292772) (lf 3506485) (lf 94561490010152) (lf 136347495612492)) (node (lf 140750441922748) (lf 3539313) (lf 94565113954348) (lf 15570763812)) (node (lf 7181492323) (lf 6040502283) (lf 5100863540) (lf 7181492323))) (node (node (lf 18143888236565) (lf 2105581) (lf 8264916049926136627228) (lf 105559156654144)) (node (lf 11215908654132681343016) (lf 3547567) (lf 5771788328) (lf 1117018059967332438)) (node (lf 51132727140427) (lf 3441021) (lf 864785691555921964) (lf 51132727140427)) (node (lf 15571148966) (lf 94560953106456) (lf 7114244148) (lf 15571148966))) (node (node (lf 6375612447) (lf 3514795) (lf 837755297430192156) (lf 1026926274868363328)) (node (lf 16644513974) (lf 3473755) (lf 105557948629032) (lf 7852507216)) (node (lf 1540295950055694358) (lf 6039994379) (lf 1116987273641558060) (lf 1540295950055694358)) (node (lf 892973) (lf 123151745187864) (lf 8412580088802280210486) (lf 892973))) (node (node (lf 1368103) (lf 3178785) (lf 85767947386908) (lf 126450683002952)) (node (lf 1564735) (lf 3359079) (lf 6040502312) (lf 127553683800084)) (node (lf 6510338139) (lf 6040223755) (lf 100061598367796) (lf 6510338139)) (node (lf 202317522370608) (lf 5100863512) (lf 1116992771199811638) (lf 202317522370608)))) (node (node (node (lf 47832447049751) (lf 7986798647) (lf 85765396955164) (lf 1008908577555529786)) (node (lf 129754989961386) (lf 3424567) (lf 94562832187432) (lf 136347495645260)) (node (lf 55530505183301) (lf 3375481) (lf 819749695282135084) (lf 15570763844)) (node (lf 55531981545509) (lf 123151745499143) (lf 125351037042740) (lf 55531981545509))) (node (node (lf 51129505521685) (lf 7449862207) (lf 85766739230748) (lf 105558888251456)) (node (lf 1387172460461703204) (lf 3457353) (lf 7113965608) (lf 123152416637018)) (node (lf 100344827939109294114947084) (lf 3359103) (lf 864785693569187884) (lf 100344827939109294114947084)) (node (lf 61030076801067) (lf 5771690008) (lf 136347495645236) (lf 61030076801067))) (node (node (lf 35736342732825) (lf 3244303) (lf 864776895194464284) (lf 1026926275271098432)) (node (lf 1414164371814629418) (lf 3277151) (lf 105560230330408) (lf 12348194828)) (node (lf 1558297154291458074) (lf 85767007469575) (lf 1026915279752085548) (lf 1558297154291458074)) (node (lf 15906676909) (lf 100061598367768) (lf 1035927976699035702) (lf 15906676909))) (node (node (lf 1884327) (lf 3424553) (lf 85769021128732) (lf 125351037190216)) (node (lf 4362592311) (lf 3359083) (lf 7114276904) (lf 12348604436)) (node (lf 6376054863) (lf 100061598367755) (lf 102259413696564) (lf 6376054863)) (node (lf 958563) (lf 136347495497752) (lf 864793387868880954) (lf 958563))))) (node (node (node (node (lf 581639) (lf 1666396741098553394) (lf 6040502296) (lf 102259682246714)) (node (lf 1400875) (lf 3457325) (lf 1008892084881145884) (lf 123152416637000)) (node (lf 12886466746) (lf 3539307) (lf 136347495776296) (lf 15569829910)) (node (lf 1585320401457348688) (lf 7114129419) (lf 105557948629044) (lf 1585320401457348688))) (node (node (lf 153933775577110) (lf 206716307161204) (lf 1026906483658653724) (lf 8412724206189379584058)) (node (lf 4228243495) (lf 3522875) (lf 1026915279751708712) (lf 126450951569484)) (node (lf 44535120453701) (lf 3506553) (lf 837764093791649836) (lf 15570026566)) (node (lf 1933541) (lf 123152416636939) (lf 6040420404) (lf 1933541))) (node (node (lf 10478164982626875768844) (lf 17249018081) (lf 1116978477548339228) (lf 1116998268757835840)) (node (lf 11437512784544503578646) (lf 3457357) (lf 100061598367784) (lf 1117015860944126048)) (node (lf 5436465225) (lf 3506559) (lf 1008900880974020652) (lf 5436465225)) (node (lf 1941613) (lf 94562832187416) (lf 1117018059967332404) (lf 1941613))) (node (node (lf 2617548835) (lf 3424537) (lf 9150449837458353291292) (lf 125351037075528)) (node (lf 104466222637210) (lf 3490145) (lf 7114129448) (lf 12348293132)) (node (lf 6241869901) (lf 105557411561483) (lf 9150593961442522431532) (lf 6241869901)) (node (lf 909415) (lf 102261695397912) (lf 1026920777310109750) (lf 909415)))) (node (node (node (lf 614411) (lf 991351) (lf 125351037190168) (lf 1035930175722291258)) (node (lf 1417261) (lf 3391797) (lf 1008892085552283676) (lf 126450951569480)) (node (lf 175926222913568) (lf 3441009) (lf 94564040212524) (lf 12348686368)) (node (lf 2097377) (lf 7114162187) (lf 1026926274868150324) (lf 2097377))) (node (node (lf 1278107) (lf 958557) (lf 774704902646890524) (lf 1116994970223198266)) (node (lf 3288703017) (lf 3473729) (lf 105557411659816) (lf 7114276950)) (node (lf 58829979623499) (lf 3375485) (lf 837764095804915756) (lf 58829979623499)) (node (lf 13208400242012121219110) (lf 85767946993688) (lf 136347495530548) (lf 13208400242012121219110))) (node (node (lf 12617752730) (lf 3318163) (lf 8264961085922410414108) (lf 105560230510656)) (node (lf 12752191671) (lf 3359067) (lf 1008908577555300392) (lf 15570214960)) (node (lf 6510223433) (lf 4832034827) (lf 1008900880974053420) (lf 6510223433)) (node (lf 7315742765) (lf 4832264216) (lf 8264979114614571089974) (lf 7315742765))) (node (node (lf 55528357437477) (lf 3440925) (lf 1035913683047874588) (lf 6040502344)) (node (lf 12953559213) (lf 3424613) (lf 125351037075496) (lf 6308839436)) (node (lf 6241755165) (lf 4832264203) (lf 864791188308672564) (lf 6241755165)) (node (lf 7449976913) (lf 105559156588568) (lf 1116992771199778870) (lf 7449976913)))) (node (node (node (lf 29139004465171) (lf 974935) (lf 125351439925272) (lf 102261695545402)) (node (lf 11068532859376786292748) (lf 3522869) (lf 819749693805658152) (lf 123151745499212)) (node (lf 140750441906360) (lf 3359091) (lf 1116987273641361452) (lf 6308888612)) (node (lf 7181459523) (lf 123151745466379) (lf 5771952180) (lf 7181459523))) (node (node (lf 18143888236557) (lf 2105533) (lf 8412490002516081475612) (lf 1008911876090298432)) (node (lf 3691421747) (lf 3227973) (lf 6040223784) (lf 136347495776342)) (node (lf 51132458688581) (lf 3473789) (lf 864785692227010604) (lf 51132458688581)) (node (lf 15571148966) (lf 105557411561496) (lf 136347495612468) (lf 15571148966))) (node (node (lf 6375596055) (lf 3383707) (lf 837755297698627612) (lf 1035933474257322048)) (node (lf 136352328261814) (lf 3490139) (lf 105558888153128) (lf 15570214992)) (node (lf 2040033) (lf 123151744958475) (lf 1026915279752052780) (lf 2040033)) (node (lf 7315693645) (lf 7113965592) (lf 100060658991158) (lf 7315693645))) (node (node (lf 56628540153895) (lf 3211559) (lf 1008892084881031196) (lf 7114244168)) (node (lf 35738356244535) (lf 3408231) (lf 136347495612456) (lf 12348293140)) (node (lf 6510338135) (lf 125351036878859) (lf 1008906378532012084) (lf 6510338135)) (node (lf 1657385143260282928) (lf 123151745351704) (lf 8412724203990356328502) (lf 1657385143260282928)))) (node (node (node (lf 84023517438318590189256710) (lf 7986667575) (lf 85766739132444) (lf 1116994970223034426)) (node (lf 15839232173) (lf 3359035) (lf 94563100622888) (lf 123152416637004)) (node (lf 1459208065542299714) (lf 3408249) (lf 819749696221659180) (lf 12348801104)) (node (lf 13134604257418382426180) (lf 123151745499147) (lf 126450682888244) (lf 13134604257418382426180))) (node (node (lf 51129505521677) (lf 210014640652382) (lf 85767007666204) (lf 105559156686912)) (node (lf 1387172460461703188) (lf 3162443) (lf 136347495333928) (lf 1117015860944044122)) (node (lf 100344827939107644646129676) (lf 3383707) (lf 9150449846254446313516) (lf 100344827939107644646129676)) (node (lf 13355938164705535475786) (lf 6040125464) (lf 1026943867054456884) (lf 13355938164705535475786))) (node (node (lf 53328528777241) (lf 3260687) (lf 864776895462899740) (lf 1116998268758081600)) (node (lf 1414164371814629402) (lf 3318163) (lf 1116998268757737512) (lf 15569420300)) (node (lf 12765570287955624935450) (lf 85767678558219) (lf 94565114265644) (lf 12765570287955624935450)) (node (lf 15906668716) (lf 102259413696536) (lf 100062672257078) (lf 15906668716))) (node (node (lf 26940786663461) (lf 3457321) (lf 1116978477548535836) (lf 126450683035720)) (node (lf 4362592303) (lf 3391851) (lf 136347495645224) (lf 12348686356)) (node (lf 105784551419033653416149022) (lf 1008906378532012043) (lf 102259682132020) (lf 105784551419033653416149022)) (node (lf 958515) (lf 6040420376) (lf 864793388137316410) (lf 958515))))))
set_option maxRecDepth 524288 in
private def p13955 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd9204bc37903c6209c1b681c7001e0024006809705060bf40e14827838e07741bb8379065609e418681f4904b01bc0ec87a69027204c0fc48238392074c0e886a2904305ec3a1481f83ce078c34747b585d207d2140c20f0501109e21387b5085a01c421b47b580da01bc22244278836109c039841c8e6f079c1208343053a0bbc0628205035d067e0eb819e85031cdc11f40a380ce028a130c7b50319022e045828104c1207617382b0903702c408748198ef21edc0f94817864a1de240ac1e701fa1eea409c7b70ef120463ed81a2814701fc051480f863e0a3c3eb480d8446081c18e480b8326072c0d04809834e06ea403c28f01812016107823e90070c7c400c28f01791f7e3ef87788fff01cc0ec81a28ffb0a443b747e383b21f8a13ac16504e91f9606987e4862f02dc18b47fb8166043a3d4c7db01790b863d482e08ff3079c11f47f781fa1d943fac10b05830acc1a442b78eba0b92127c0e90229028e051824e828303ac073411f828204cc098811f056e0b023f9c0ed04751dfe3bf87788fe30b6c18181be85ab0c0c16a47ab81d21eaa3f6c1d70fd91d3e125874e8fdf064c0cf47ed823a067a3f5c17503921ebc0b2817502b51fa60f08195037d1f9e07e810c8fab08343ea42e985d20c3a3f2c24904591f8e03781a28fc3052c0f946f78f6a0622379c73504811b7637b86f3006e1b723efc31f051e1dba3eec1dd04751f6e17882928fb302dc00c80be8faf02dc05f47d58e960a7a3e9c31f051e0a7a3e8c2130f7d1f3e0c981a08f9b04bc0ad4269843e09a23e5c2db04a607ca070c1cf011203840e082a386060a8a188c31105b51f2616d82f1033d1f1e18181c08f8b0cfc0e0475f8ebe0d0a3dec2970f791f0e05c87608f83094c16d47bf841208923dec3290445024e106828f057e024c060428b839e0224197828b01b9098600680a104c11eee10a82408e7f1cfc11147b983ea1ede12983248eeb1dd40ae47b585ce0cc200fc003003d1ece0e087b181ea021c07247af85ae0d1c16a830303c606fc100823e8f5b1d7415647ab820a03923d4c735047d1e9e0c881a08f4b06243d1c2e7068d1e86124823a8f3f078c120479d83a20cba3cdc2e906010b0e10682da827f0b0c09f479985b6094c0fc4797816e0a5c05e416382f6058a0e1c1c903851e5605b80fd018d070e0f181c28f2703d4073479184e20cc2161c2fd05851e3e171818682bf05d40af477f8efe04323c6c0eb04750cfe18182da86770a2c070433981d208ea19bc0b901c10cce007800906650cae007800d06550cd619083008667053409e432d8f0e0b4c19082228657064c0e243238172037218bc0bd051e0aac085406584b20192164c1d1057d05461648150862708cc184c2b302190be619882e7030d093e002824e80f3001403c4131801e04c205fc20d017d030610680c0817b083405e41a38416068a0cfc20b033d068610581a085df0c8c17c42cd86460b3215dc32305750a76191829c84fb0c8c13e42678646099a174c32305dd0afe1998316850b0ccc142426d866609b212cc32b04b10ad619582be85670ad415942a7856a0a9a14bc2b5052d0a2615a828884e70ad413942e785d20b9a16bc2e905ad09c6174827086070c4c18142fb86260bea163c313058d0af618982bc85e30c4c1784207867e081a17ec33f05f90bd619f82f485bb0c2416e4001865a0002119c33b04650cc619c8232862f0cc411942db866e08ca126c3350465081e18b820682e30b6c0b84001849a000214fc20d053d0a1e149825f86260a1a009c25f00251e2e18a831b856a0acc087425d8d7a07b435d401f8026097400f4319868208fa12cc2590025093e127807885bf0ccc18c820684b70004009825b04990a0616f8280856f0c6c15b47898efe043a3c3c16502e60572045c00d01151e163bc808104fe0c923bcc2090ef11e0e056810e8f0303e408542a186660a823bfc32105590896112877d84660c7c19983308ef70a4c13fc31304fd1de610782248eef06e40da477586820b4619982d08ee706e40d247718166042a190c3230641098613080128edf083405c80be85ff085c0bb8242853f02e405e428b867e0a7a13ac2570485098e39a82ea84bb098c18d825c84b70cb412d406584ea019213cc33305fd093e13c8013049e098205ac0b500260a2c1958258862307d4129c25306211db610782410e6f1cdc111433d8482095e19e8257065f0cbc119476b829e1d523b4c16d00be06223b3c20f04850a3e199828e84a30c8412882ad02151d9610c824285330cfc14c42918522043412882ac8ec70cf419f828c8ec302fc3a5c2330e960a42392c1e7024a1c92134c01b018d095612a8268859f0cfc167475f84a20a7406342cb867e0b2a137c26f0ebb0c8c148475b843e055600d81548eb308fc0f98757867a0cfc185475584461d4e0c3832106460b923a8c21901fa03123a7c0ef04751d3611982ef0e970c8c19a47498466042c198833305551d1e079823a8e8b03c411d474382ce04bc0e6815b04660b3c19f832e8e83082411281a10e7f0c7c176c33305d91cf6119828706260cda39dc167025e058239cc16502b91cde18e8735867e0cf2113c2090422089a399c2090426089a398c1d5016207e2397c0bb01ee0372396c16502e6056a111c20904451cae0a5814f0d41) (q (ReplayFast.packedGroup 6 0x63a3f7c1cb0fdd202610688089087082c42148db830e1e8c12148d982ce093246bc1c903a61aa246ac1750ec9234e07c886491a303e42be48cf81e20142466c0890129232e05c88ca81230244085478f82ca1e3a465c0f901bd232607a876c917f22fc28b46b1909a1ac40bb86be8f2b08643ca48c781f20432462c0f90b95230e0ed8098810301b404048c180da0a7a45fc5850112172227ac17702ea13d245ec29d0685229610788a4917702e405b85ce91731f4c3bc48b781661fda45ac0f906ed22b6456858c900f201c18648b3829e0534331431181660c42458c0fd070d204640880bc915f05ec3dd48ad82f6162a455c193037d05560bd81548ed70bb43b548a7843203f445348a9859e0cba453c1e301622192452c217043217ba3bac21702f61dd411f486b81fa095c1bb47e3823a1f8a40ec20910391d9e0b3886a82bb05ec18f831d05a21cd43b3815c902f205c0d040b5814a02d2027c0ed009d228e16f834091430a14155481785e2205a045c0a101152036109880c8f87082c3e146f38de60c2a401c0fd03c6200a16ec0af010905fe0bd815c8027004c16e817e8f9f072c05987b50f9d227e07e85f0913b13b40b384f888cb01c4232489b8056012a3d2c7a50485226605981f4912f0aac40d42e1842e078c17081888ec70b1c3b18834912b064c0e0489383c607023edc071106a1f6c3e747a98f521f3a3c5c78b03f11cc60588731111f223c085480f80c6203a3e3c2db03261f1a132c28f04c922460ca821d03c220c603b81ae8ad320c42b4474d84161d32447c253055d0cb6108832c902702cc409472d816614ca169c2d30e59223605880af09b122260fa830d11120c2a445c0af03e91ee60f187b8911309e439a87b2910f02c418842cf859e0572442c1770b89220e05984a2819705cc3ad408d811a032c0724881816207d243fc2f50615028e02a80a286330afc18c41f7829a078c0fb4873816e1d82419c063021d145641988730a2908961198297017a080c11245658aca07340e7854e8acb1a7c0ed856490fb0864120487b815e025239bc2190e6d21e605b8213018921de056810a90eb05340a7859484c305341304871832a07840e0484b82ee05d42d8415b8b7216cc2d485c1109604bc0ad45c38aa6170c438820910960cda2e1c5c90b7a16bc09785c290e321c419a487383b616b2438c16b02ca169a09ec16b02790b1616280968ec308343b0486f829e1cc2436c16b02ca178a435c32f059e1cea434c14d02d60be23f5c12f0fd51e3e0b9878f0e59219e0bb821703c608fa402c86706611eee0f188048f6706540f687b30f75215e0e4885690cf0b9c0bb81868aa707242a9475983ce1d62432c7f504811ee63dc877890c705dc140415b82f60cac0ad486182f608fa42fc5f102ce179242ec0ed00a1216e0f181bf0402090242cc06d106920ae109882a90af07542b647ff8ffe0ba4398433984920ce23b4c1770ed121560398741841e1d02400c16d02d611f22a9c1d303aa154a169c2cd05a51d063bc8741063e081440046af85fe1aba429c05f00851e46106879090a301cc03884a48523006402e8290909f01cc03884ac909b05ec0ba86b2909716a40b385b8909302340724641909219040b38652909305940b5863e88cb01cc251426f88c605942324045816e00641378044908f01b42804491908e11fc0b58490908f05bc0b686a0884b05bc212479380c21f9a221c7930b5205bc221479382d605b421f44458b5605bc22247678ece00ac3c94797841a1e5a422c0fd0e91094612882228ea71d4c3bc473f83961cfc3f7484383b20afa18bc071062d126e03980710935203605b880c90830184148483f816e109c05e483d811a1eaa41dc177047d033606980cc835b06540f681ac90731f6c06048038fea0b52130c06304c11cce4018732906f1ec41204835816e02f23f4c2db06061fa2418c1cb106120ce0e781cd0a191e5e3cb823281d303a408280e68ad315a40ec81d70aa515a62b481db0d4520c60e781cd0aa120be0308312905b03f4189429181fa0a423d3c0710f4d20ae106822486130c241a4474d8326072c3a681a0900702dc40147f18326072c3f848298f46061a413c0ef0f412026104820b0b8d06a640481a8903b084411247f9903a043a3c7c2d10f1d1f0e0e883368477091c11d47898f12088a2e1c7f90b850b5610c80fd0481071610687c282c3209c0fe81c505aa0582413c32f059e0582407c2e703190a4614887d68ff31fac2de47af837206ca3bec2790ed70c340f94725829e07ca2e2c2150ff10e9e0c9813e871f161c07e8570835b04940d6438b83c60a021c3c1e30ed90de6407873286ef079c3dd437183a208ca19ac20f0f7d070e19a81c286db05dc3b5433f829e1c9219bc77d0ef10cce0e881c90b89047e08c811e827f074409f432b83921eba0afc16502bd0b1e07e8764858b05940b5838a8507002c006833684df09bc05f413d829a061a04bc09705060cac09e83a68507071c1418333058e08340e382da827b0cac14181c702ae003c00483870756052c09e877906420b12195c00f001a070c0e3820d067d0a0e10681c7001e00341c7833f038504fe03881a0812f025c141836d06de071c007800903ba0ddc1bc8371023a04fc195436d86e2059c1ba436583c607ca141c36d015e) (ReplayFast.packedGroup 6 0x1ccc0008378889f113c23a452f8e66067440644ed841a22e2247c00b0dc510ee10688e285d3034c067421b83921df20cfc1d7033d06b60e882e88007086c0d64001853202dc001800081ef03dc29743b3916210ea13bc1690b4d081e201816f0765029e1a088ea80f301e4245816708f901e60b4816f0d35019e400848f02de1a7a000c0150532006c13480c900ce029c03c82770002065c103447982f622a2228c47902de1a62227c16508ed10062f3816f08a10ec61d8816f08011096227816d02de1792210c42509da05b4210444f889605ac227448f9002123a491c4f102de10a2490c54102ce1512244c59502ce166223cc48902ce11e234cc1690d31247e0e481d50a91095e0b582570b751fa60e6812f0fd1247623284b68f5b00f43b742c18582043239ec1db0e791e0614f87ad0f0124660e988d88cc705b42cd403f807e0262235c663123211aa47ec68702d619aa46ac1e311f91c3608188d502ea00b4386834084eb05d413a41e98c1a05ac30340a383d2028a48dc089120123de12588f6918b23142e888c5020617f23e4c20b0f9122560b687be8047017c01142eb85d60bf444a466382d205bc331491982ce11a248bc45502da1832305c45502d2182a483c90702de05b433249158c62053431b490788da236e0b584689077074c0e886668e2720ec38948cd8a8e05942a2467f8d0a059433f488180c21fea43fc05d021d211e08f81f28ffb017400c87fc8fcf0a6448847b784461edc3f0473783ae2362397c24b01e2045a0b9c0770e6d024607b80910e5d04fe176828f0fce04fa09ec173027920ee11587109063224443f81f483cb07940a381f2827704ec0f947e183a61f823cdc79b1155204e41888468fdb121c0bd8482837f212c0df85b88dc7002400786e28dcf078c37347d381d60392256c4ad0162137a212c16b084906fe0bd85b2827704ec09981be8f9b1f4c111430986120dda39cc1d3065d06460c887ec8593082c164470d85a21ce2374c05f00321dbc132c26500510c5e05983168dcb05340fc467b88da05a433d40358e1a1ba401a86e48f5303e43bf475b83c607243e542cf83a2241a135c0711021010e0b48043059e09aa1ebc0b900e20f5a20bc1d10392105a36bc035118d0bfe08182fe8da3040c3b245c9829e052c34b45c183aa22020d7c215035d16ee10b883a8b6b072444945a1839e23322c8c1670f9912f6078809e87af072c3d44225841a08920aac21702a90b36104820d0b7909862da88130b82168413085c904220f5c11882cd097a16421ebc2610b92088c19382e71026170416685910b760f5c0c645bb902617042d0c14f0b410f5e03183d68b5b05dc46d4261902617042d6814d03a616ec40985c102d60b342c8822b07ae1b4413045bb902617042d6814d03a605ac166859107ae1b5c1304189816606222bcc1770dc10b3616685bb0b910b362da88130b8205dc2d6814d059a15e4069871e859b16d440985c102ee16b40b5814d030e0b94166875b07ad1b7e07a82688b7716b440985c10b7605940a688130b8216d436f85ba9227079c3e5475f803602ee08180bb0ebd1b8603086e091fb074c47e4911817609a2487c21701f21e04160c2c1048522a60b4802d1151204e2d681d3031e091c2e4820f0b76059c3df44bd902612f23f2c1b90fc921ee0ea887a921b07243dc49098b0e15c448484b0835f06540f681ae8e7b00440b7873d01311ed605787b48ed707440f1876b0fdd1bce37981f28047006c011490b82ee1d6a41cc071107204fa18dc0b30635242607e8004920f01c40d0c20d05b608cc1788297034124160ec807312070bb414781a18fce0682024c0f905fd00c6028804901da00c2408c0b91021098e13187ee9203078c44a48ff811221c2151c1c105460372011c019004609943eb47b583aa079c3da882491fb05340f947c783961f1a3a4c20d0e9123ee27e819309f523e60b78232911f223c0fa4871839221c23a5c74b10b109660a1805904b123de07881148dbb03cc028403980721b7247ac10311b5231607e88c48ff312bc24d84da8313018c3fc818891e703e43a44767839a1d9a478c33104e2010a370c6e1058d0be60b982f88fe3082c3f8482f82da20ba477c1dd0e9d22e60e6816f057d1f6e0e587da90b708c437c426f84de05b40b4865290a305b415f4847897216fc03785109063214442385628fcf081405e477b80e222e210ec21d10611d563bd80808e1701bc40546f980e21d020dac075036906960ee81a48deb052c0fc46df842205cc3aa403b841e1cfa01cc03b00721b7a01dc03b0dbd1b9e0e486e7060606fc42d81fd04ad1b9e1a282db03f60902370c2c10fcd1b7e37380350dc100e601c870a806f1be436f80370de91c3601d80390e1923b628284bf00e612b22e3c06d00de171a3ccc1d50f310136078804c8feb08840dd400586ee02cc3fa400380060014064423f83d205e411f480d841a203242ac1d510a90ba60f1876b1015067e0a5811d03e60ba40cf48eb8f3e044607a8110816b050c02c80b491c30c0c47048c983c6232408a4337841205bc19b477d8efa06fa3e3c20b0f8d23a60e481d309e11d7e10b875f05fd239e16088c691cb05ac15f40df8172037a471c0b9040d238644a809b810e026a46fc1dd034d22ae0e588aa912b072c44a48dd8496))) (q (ReplayFast.packedGroup 6 0x1de418f8225094a127c1f684968263045c06a81a70ef20c7416581d910aa04c42d485730b4a242c1e84131841e069c3bc831f051e04c442a831d05960bec2bb85b307aa05542dc41d9822e03540d38779063e0a3c09881d90df214320ecc11701aa069c3bc831f051e04c410782fb10261d0428841a786f21de418f828f034e07642a841a78ef20c7c147820f034e076c17d88130b7e20d42fb41a78ac605ac1d84113815e1b9206ac113022e088406a872f034d044e11085150226045c110866300de03543fa87148227088428a8779063e0a3c08b8113026206f2089c779063a0a6412582210a26148c2a880b70ad20ecc07880d50796155c36f811287670cdc21b43b18ad20cd2112c855044a12e21c3c4210a590de628084ef06cf05ac2964213866a1be422141d98b5621642f341a78baa1de418f828f034e076448284b308be10720ecc3b5083612543ec8496837b1be419a842d02de14320d3c779063e0a3c19a8401076211143ec883e8263076434481d7025a143208bc8df0426088403380d9019e03d43bc832905660c8410483870aa6045c3b88378822f191446c8658822b0564098409f846a045a033c8cf013e0454110855307660cd43bc806709a2108419281e3041e02bc12987e10d2d04561258213107a154c10481a70472045407a8335018e0d9c1f9820f0ef21f3418f831d064201b4150843b0e6a0de419181bd04810fc60ee81a8813f0774077809e8767247c34c422591ca12ca109c21307e21b8c1d98334842710c411282130412088c18f852911d20afa112c22503ba1d3c0004225886208942a9800101e2092c464821304460c741658335097a1a6c20181550d2512f60b384fc886b232413044318dc608940008431086a077425e44358426088c19084350412154c29082fb0a9a05943df453d83c61a1a290c55b11b2153a218c213044a000413081c90862088c19282530a4216a40f187250b2914861098225000210c41308223064a094c0e4851d06c9145606a872e88630984078824b11910fc60e483f086db07240e9847c844b08940ee822103510896371836d0a7a0894218443584261ef442c44318dc61452112c779063e0a3c112843508620cd221ac4350a42153c0b7882a8a3b052c43a859a886310941098430844b01b442c842504490db637185650462074c0ea851d0a961504109836c8a2b145422183348a7b1b8c29e842106691b8e11080d50002092c07dc0fb022d1b5e0c181f28d33241c19a46978862153a344c1d703b21472331c20f08a215a43df452d841e1de43df831f0a5a210c0eb849e8a5b129c0ed84ee895b14b4256456f882a04bc202452d8166198a04ac095114221da175c2eb101514a62b7889c827b14b4293813d0a51198e057853e8bcb074c0e8864288ff1794246816708fd17960b781690d3917560ea81d1094d10c62f287bf02d610c22b7c16502d613aa29ec1d503a6127a29bc0b30f1114d60ea888688ef053c0a5847685eb0bd4197452f913e194a28cc7570b8112ae39584aa89bb074c0e886a489ab05b434b44d180ce2434248418b829e062a262c20b0ded130600888c2896b05dc27244ab8cda0534344449b80de1cf222fc16f1085102e205817b082910ce3cd880a8853078c379427782d6059c0b78486818f031c0b7827687e70fcc0b7816708650fce21881690a990d9e1b3816f02ce11621b3c61302d2115a15ac3670c7e05a422f403f84621e0c056806d007d05c60b4816708ed04c60b882b502610fc60e985e8879b232c36b876e876f078c10d43b390da217a1b3c16f02ce118a17dc16b0f7d03ee11c81a6818f10fc0b38440803b03ec00e80c68397198c21e40f783c61f8206bc1c9057d02460e58334800300040488779064208242f489190be50246000809107e60f0c1098223063a0a6418f828f06ce0982048c2fb012200041098223063a0a6418f828f04c21f641b3842881231b7417d821304460ca4159831d05320c7c150828f0002098442e88350122035c42c80f6812312ac04884d086f313c446c84fc86cf03f406b42fb8426088c18f828f0002137417d853d10b2098217dc00111be13741098223063e0a3c32e8261025b01c441a4029803200a2000c12d00020bec12884970162243217dc4c10ade14640368779064a09fc16e412d839204b400082fb04a2131217dc12d0ef20c84000820911b2131c128c0b3121904b6000812d11be1752096c4c10ade064c0e58071102d000645880010426078c1f487b707d5035e109883504a201fc43c40019162035c000821304460c7439a88ad0f7500061098223063a0c7c147832505f600040e4829904a602dc42c883511be14cc29b85350036052c064807f03f1000e0a5812c8003084c1b384af09aa135c001800081af035c45883f081af035c458821304460c7c17683b681af126c1098223063e0bb43f780d70a5e0ca41598379016621fc1d94379883a1a6425a40d78426088c18f828f0442035c1e6837887e30fc411080d70c9a0f3600d81bb0e090ede1e683b6830b06143fd449b9162084c111831f051e0bb436e849a879b0fc41d383cc8d3301741098223064e095400d80268bcb05b419a449b8936136c29d88590b1d126e405846189361fe40378508816b02d40f943ed82d61f421bcc3ed0b161f6423040018412) (q (ReplayFast.packedGroup 6 0x55c3418175034e199a1a8c91100cd04de0598136814702dc16a82c70f2e028c3a843318eea019a15dc32b0b210ad615a82da826709e41e5412b8fe21f2c09987c8824b08340ea833081f703ec3168117034503ee09286030c1a068c1f2861d01f606e43f285cf0c2a006c0a5870881f7183412481a306a2034c07d4125899e02cc30681a30c3a18540a581d303f20c3c13e82bb010604ac03a81250eee18a213dc0b30de9021603880b3010a04fc13d41a38c1a189c30a811d03ae160c267807103460bb418680f70c550d461f286290b9e18741ea812506a10f561f2861d0b9e006c30e862102f61c0a1e9c66b0c0e1504175859485a7078c1ae40cb85a6032a1e8c20d05c3052417083d8879f02cc479414982ae0f3c1e883d5029205ac1e9813106b90f3607587b285c30f3c1e6832504a60b821e6c22707a50b861e880f704c10a2e2b78418812b207403340898112025213bc17705c1084604480dd051506ee0e481e310310676106874a826f03e40f1821710c903660f080b3106101be1f5827700de036442a83cd016202bc25740d987d609dc0e8806f026e036438880b30e82142209bc741092901be09b83ed016202cc250827700de0fac1088779063a04dc1f680b10166125413b87c302d2109c0dd80d90e3a067421d885d093109de13b83ed81b206ec38c43eb895a0cdc1e6c0d90e210f2e1868332876f174c44886588547082c3ce40dd83c608c406e82a3054e08041a4879e876b08c40f186d70f7502b603680ad061e09f404243b383c609660e487c482a309640a843b1829e1e3a1c3c12f0dcd09d610c810304e906f610581bc86f301b443d409581f202521b5c20d057d0da610b81e310c10d9e0e481d30cd507be0bb81ee86bb05dc41485ba86a3006c1158706831b017c0b6818c866f0cdc476404380be05d40214337866e171c4278516866f14142e3856a8667075444540c58432031445e8764864f239c024406780ce165a14cc0af00ee1d5442c406780ce19d410686770cc20a6433742bd80e20af2175c0af050d019e27183270c6619dc2cb8333015e150c17585d900ce1f6c33940678f5e019c33c42eb8c6607242cb820d03c60bac33987e503ba19e43bc8281063e0c9412981f3057e060c3a7867085d701c41d382eb05e6021c14b87ab053e1822199c3270c6619dc0e485970666078c48681f50cf20c343f282ed074e19ca199c6770392165c03d81e3121a07d433c830d05da0e9c3bb8672864f19dc059890d0cf2078c0598597039207d418682ed074e1ebc339428780da168414388c084ef09dc193432d841608342ce432789b602bc29d42fb85660a5c15383cc85d323442c342dd82ee243a0aac10302a904de09b87f90b1e01b429d42cb8372069215ec0b30f010ad60f088e08533059c3f44095815a025213fc6ff0df6049c37e422d837208b213bc0b30162129a01dc175007509ae23b846c83df207443181ef0ea5098e0ea8516842707540f38212844b0754109c7c11115081e0bb81e5830e1e8c2e241db80e21d32037c91d08ca01bc28741d9805a16f20dac10505d1064631988670c7505c6131879e827309dc0da817109a904de0cd84608263078c130411f85ce1da206ac341054201e2063c11f115501e644d80de807705dc24040298052045c09840298076000c08b8823066a01e406a82b5018e1d040358779063e0cd442a80db064e095418e8735064a094c13c820f0052081c1a883f507161ee43cf890103220164045402980ba00a206ac0db0ef20c7439a831f04f20bb4107847d087e0d74405885500d60e2c3dc879f120211cc02c817d011501e619a877906520acc18f82a1051e0c7410780d502d204dc03c83cd0c25035623e843f01aa115a09bc5890bfe1f7c00c83ea80f315fc1e8805d0f5100ee0ec80c7026e00ec03c413783ae1d040b7811d026e04e40ce83b708e107660eb8334837b02bc24d41b584ee113a0b8c16502e1069e0e98868832307240f2415d83a209aa0aac2170b5903560c9843a816b02bc39e4003919e0354001808f0212045c411813102aa1be43bc831d0e6a0c94129820f09e20dac1b4879f0f720e2c0f180b482ab1de41928253063e09e410786f9066a248c0c9813b0e7d04c6228820f10461efa06ac131022e1de418f832505da09e412980d504c20ccc3f7813d0b520e2c0f181750e4a211c455413d8ef20c7c17687ef04f2064c19282530275035606a80028277078c09d41318006045c3bc832504a616ac06a85bf11aa098206ac0ef049610d2001c13101aa045c001885502aa04f424f854f0ef6149c074802b02b904f608b815510aa04f41b384a4827b045c0c8815510aa1de419382e70ef6217409e852a832305541c38569042505762a6832d0a95055642a81550ad2057424f877b0a4e041447b415d81e221543bc831f05da0574110849d0322069c254415d90aa1de418f82ed10b61dec03881a3023a15142a1815d0a49055642a8155093e15a40de415590aa075c0aa8337083505560eb88550379000e098811700061de4192827f02aa12cc03782dc82ab1de418f82ed02aa088425881910976069e0dd81b282ab000c3bc831f05da01bc41287e30442167c0dd80af036a1e12001c50d0ef20c9415e850b023a000a098c117119e198a06ac0d5022e08240d381310baa) (ReplayFast.packedGroup 6 0x12e1ec809f026a03041118239046a1f740f180c70096142c2be80af06660c3c17788910b3e06e442e846b0d9e0892025c135044608e411a87dd013e03040f1821b051e21642a084ed085e012c01589210662151210dc135044608e411a87dd03c6031c0e3830d066607cc2a0814d02ae151a09ac1e3013e071c1ec821b0ae201c41d381ad08660bc42eb81350585086e1ec81ef818e1f6c2ca81ef0326078c10d81570a3907be2ca812f0b31027e11c80c701a6027a0f0c157018d04f643a815a818f078410481ef03c208c411e8223027a09843bc831f05da0c7439a832504a609e40638066827b078411e813d0445031e3f781e306ca0da4063423d822e07820f7c779063e0d9c15f413b83c604ea09ec85b027901e607c807883c307842d14009841a21ac00441e1841a19b434886811042019a0dbc1d311f104ee1808343106e2402096c28f00af04b41ec403b80761fb200fc057003d0306060857081471cfc0c9813a811b06e40db808d04721dca004c0090145019600480648027002400941c38012096a00fc009003d06961e983d482d3078c2b6416380e20f620afc20d029e057a0b0c06d0349057e057879882a7054c02f805d0ca5054e1f780610819041e37c84fc81e32234441853881c7053c03188330f160ac4118880e801f0754030800e8197056c45d81e0812f14641b4400f90a2225a006c419080a1054145840b0575002e0a980668013025c004831f05a2002a004c009001e00340e18778812f1de4004400b8016003c1d0816307310116105837080130114004800f0196025c08386ec81970024007848f001a1bac07186ed012f002400786f1047a1bba022c04502ae0eac005800f001a235c1d2839302ce0582022c045012e0e94005800f02be05d41d5800f0655025e00580f102ca025c0b480cb06a61e1c16c82a705060ce41a540cb82d2059404b800f0016057c00582d904e60a9c1f282830492032c1c087f306bd032e124800f019607bc1bd87f306b107be12481b50e8a0d6a0b4c00f06e60ec41b740f1872a0d541ba8249001605a41c18283054a09c41f280f082d30dd41aa8249036a0df401180f186c20b143a2404587520e7c1cb800b001e056c02281b501f60a0c15282d702c501161ab839f03de03c4022816906c507be1cf87a1012e059c1c64045801600240ad837f008a0d8a0f2c19b044201ba0ecc1d90b09078605e815a831b053c0c641cf820605ca0e0c80706650446088833c836707540ce41a5815e13020c3c3d9015e1cb2062c0b70ec603f43fb807f018900b60bb802d034e00b40a681770da9054616783d8805b05441e5802c82a305b40c383cb02a1061e019816d030e16541dc82cf0445061e0b68177029e061c17182c90b560dac374841682a3190c31885e50416053c402402d834a05b4019802d0c62053c1698644805b054406d87e5005906960b7816d080a1aa402f827682df05b40f7415182a205bc3348885068e0b9c3b4803e82df05440b6814f067e0b4c353415188f60cfc234402d82ee060409c802d08961b441a0836d08fa0afc0f186da805b05440c08139005a1c343ba81e30bd105460bb81810272178c30986d1068e0b9c459818681b308540a7875904620792052c03f07c20f441f381cd03c6052c3e5816707c502560e480d8807f0fec01f83db03c6089c05283c706660c34147885905c100fe0f18227014a0f1c04a8333061a0bb43858223007e0fe43f283e9015a0b8201fc0a5078e089c199831505660c3413c8285012a23fc43883df010e06d41f4887701ea039417080ed041a0eb401f8534814b0254052824901de1f741708095044e088c1d3807105e60a5c14f83df036a04b41ed40a5844e0fa40a8822303c602920a8c151044e0fa405981c9012a06e41fc81e103ea0c3418a828f05660b8410687fb057e05bc07580f307be1eb41d6416f82a202540dc83f907d2072411380b303c207d41868279032a070404381dd0139054611383e9016607240d983f903c207d418682ed05c20e9c0d28222814b1f3c03882e08113073c044409587fa02940e48094814b08c40a8803307fa0d3c1a6877903c62434192831d06521db414080a504a61cd415980f500b20ed40f983f7028623dc03283e90ff60f620a8c3fd069e0d341d681c90ef2083c0f1890d066a0c9444a876d050202940b7825302a207ca1ddc10310f9028e15f83410556093414e80fd108a028c08643b383260eca113c3bd07760f14113831d0e6a0f0c1b483be8777055c1de83c102ee0b8410681a707750ade15b829e8277072409d411383a6044a10fc1c90851007610f801c87cb00640b6885287b304f40ab84b100ce083427284b5034e13821eac15702790ee6258841f027a055c1dc84e500ce00643b483d505c6130c14781b50ede132a1eac13d0772055c01184e4827b138427381cd09d2045c09e822287970184193418f81e21e820a8c14302a1030611180c10bae0f2c0e9820d037217740c785db029a05ac489418f848e063a060c0c10797045c2f040c18bae074c1ed84c3041a0f2c224801902de1d8412682bf05b602e43ae83410606172c060806d0a36177c0ee80eb0f661dcc2ee43cb8bae130c0d2851b00da055c0e985db02d61f5442e85ca844719f41e5868d041e088c18e873500ce22bc34543cb865a)))) (q (q (ReplayFast.packedGroup 6 0x2cc02b8065055600f2032c005041a19fc15f4057800a072434740518012031c3b9804107b2002c111804b83a202cc09f82cf05560c340c281f8808300240638773008100f6419803e8017031c0028685001201d41ec815b001618dc0e88071027e0c3429e8898801700740ad80c300160f641eb8686803b031c01e800900ea031c00e83d9009601c40cd803f0492002403380510e8a015c2ed80cb03460a3408187e680af015c22485cb056e1da202bc023003602ec22a4051818e00740048338809700fc00e80c70012056c2b880670ebe0ce42be401d807a031c0048075003a17442c380b7041a086431b863b0326019c45188668083058c111401d8096010400e846d02b60a4401f401d8096031c020815b016e01440198385007a0024033801d00ae01d200ec0fd05360d043a88269003a0b1c16a80a902fa019202bc04b008204b40ad40518082012c07e803d018e0434155828f02b6015c3d782228083012c020803d07b203f40638009116e02cc3b882ab055e094c02880758ee6088a028c2c9030607e2025c5db007e018c02580410bb6019c06081770989012e2ed816b0bad010601e821b107500f600286850bba0024033804b007e00f43af804080970014342806702ee031c2ee82490c72167c06283d880831fcc307403d800a167c2ee8685004611ba005c0c70bb606d407d4005808207b406380050096055c03b40058082001401e80ef0016002403a82228097002c01e8215000a0f6402080ef018e09240cd80d705ee029c448804a8083002c130820d06ce19ac489814d03c21a1a002c051007a0024063804100f611c431d81350c2203ac11d868707b2001444080f505560504136802b07ca00fa03dc3d9007a0724020820d0016035c1a0832f05fa0f3418682f70356207c0d781f5062201fc3ea85fc808300f413081c900820f62028c051035600f410a800b018e207c1ec808101a601ec13081c9008101ee03d83d90356207c005820d06ce0c4203dc051018e06ac005803d042a207c04080d3001203cc11d807a81030f64063800901e608ec36983670e420c4448a8249022101ee31d86350c6e1fac3184077841a04f436c40758392082c15a405187b201ec03a808100a201dc0b980fd0c7501460058050810301d4484407783da01dc00581c911221b3417a40518bbe076c060404b81a6030201ec03d0096142a01ec3d9018e019c0ab800b035600f42a38207029a150201ec20d103e0892005c03d00160024063850b104e00f4005850b07b208c4020c58703ce001405982e901d62224130403d808200f40e783d8807b010405b800b0012031c0288525067214cc07e881506120d0414780bf007a10bc076823b1199014602080b7042a08bc00480c700a20ce4075823b00ce02041a088fd032a0b7a040c815110a18da028c0c30012031c1ec8173104e2312020c00b00a20104299846b00eb00240c780c680a30024028874708d5014603a80c7048e0924028826f0c1619ec09a88da80a301d40638249048e08dc0f480d500a101d60058009018e0ce402085330f1a091c028c63702d618c2020c3d903ce08c400280b303ea03d4186830f05da09f43d380c1010601d4068400b83ce012c0288009018e002c19c804b03ce023c11883d9030e0ccc036830d06160704142873506f202641bb8087008203d407280ed08b9002e025800b01120f640f380c70f6a0ccc05780c1061a0c3c185828f04fa1cd4460808106ee17f403a80f50199022602581e700a30f6405683328097079c0638067009622140ab815a80970d14129833307b1003e05888d280170f6410a807703ce0ccc187830b053a0bbc39a821d03621714102800b01910026004804b0b0e003c05983d8801f00242ca81c7001e07741308223065a078c244812a801f003c0288009047208d40e380c704c2077c0f18889011a167a028c00904c200242b8804b0b0e08e411a805104461f74453850a80a300242b8804b071e00240f182190416071c244833c801f0f64004804b0b0e15f4130813700cd002604f82230096002431d8239046a1f7429980c7038e078c00780c107b2061c14385fd1112023431c400f8472027c111804b001208d43ee8533038e054402580090c62059c31a40098472027c11182350fba002449083d90472031c04f82230012003c0b582350fba012c03681570111003e11c8235013e088c3ee80c7038e19ac2a081e30162200c06083d907a622240468668801308e4063809f044608d43ee820d038e08cc00482b301820f641e7877101ea003c0f7821300a219a40d2808d811a08b20f7c239046a1f744248524801f08e404f8223009608d43ee820d038e08cc15983d90ee203d41e7818705b6094c00780510a9207dc2a34051841a071c11c82db04be0de40b0808701ca014422a400f8cca15041e9800f10ba11a20a8c19d07b104d645a82fb0691035607c80d5116902262a388fd0c6e241c044885d03d1027e0f0809f11fa054204fc09f07b104ae0c9812a813f078402581c700e20e9c176830d03c606b444c89148097031c0ab809f03ba088c02583d904c223f4167409f87b2012c04f813503de088c2ef854905321a3c10dc7af018d07be0cd81de826b0984025c1e30096027c1ec813507ae07bc2b84135807e012c04f80c10776040c1a1829d06a1) (q (ReplayFast.packedGroup 6 0x76106832f0e6a1b0443386ac802f1ae411886ad0d82078c4338005068a094c39240138036005c002801301ea17243984013802602c4000871b01f2217400f4013802206e4002801d002603e400fc0fb099a02b4437401d83aa02c4398888f029e097200dc1570021005e058801109f601b438940118022045c00d8011002e1954360825109f5005e008820f002e1de41928253063e09e400e80a30b4d0076130801780221de418f8209008200441188017020e1b0200bc01b00221de41908001002e03cc107801d003e08c412884fb002e0044486820f0ef20c7439a879f064a094c1b287bb00b2050c047831f04f21d0403580a312020e24045401f8caa196409d8600803b0044107801b0002005c0798779064a094c18f8279054201e432a8659014618fa00bc01b002e01ba00dc0030021005e08b80118d3a00443618005023a052c3b586c480230fc42b0801300221892009c85d00010046362803d0b7900260a5800480030024000801102ae0032008c0110ef20c7c0048013004a089a009c00905c1004608b840f001300a4004801700221b0c00980190d8a064c41c84fe8023006c00480290026196c02e801700320b3423f869d03a607143c88625008e00442b081dd01d61b1404e87390ec2021c17e82050b69005e00485bd0026006c2c6805d041e006c2c68537096d004e0048029091900260ab80018026002400d80010c02118c01686488013004c00080090882009c2c040098002004c00484590902007416e4009802e01840b6820d003e00ec01f8008807700ec312403f83a603e43bf869c803f018400f81c70392188c19380f9026a1ff435687730821007e106806102da002442882ab1102133200bc06102da08340e88009059e1332009c15b0036000407d8653090e03e43fe840c8003004c0008045002e13e40ad801b0ca6007c35c852f062d007e00d865302b6007c42c855b05961af404a86ba803f006c329828f055614bc3b84017807e05b402280010026006c028820d002e136416781b30caa14e41658657076e196406b82f6802f0a4442085790f261b8400b82ad055205e414e87350f2a0b540f5801e80a3006c2c684b7037e22da022c03f0026006c2ba85d3084a17c4263820d11020aac06b85f28003006c166803f0026000436285f50cb61afc24881c900c220b201fc0130036118c21180b3089a200c24540138026121c245801b08c607240f1842301660ebc41982af04a61c94002401d8166108a009c01b00520074028820d0026196c1378539007e03d432c820d003607240f1833d042e192201fc01b0fa6019432c808707661952009c029003a006c022855b00ae1ae400987d30d7a021c480830702a60c6c27c4013808a015c35c805101ea1af40e8839d041a078c02f803f06261b9c3a4833d0682016c0558217048a0514009405f83c61aac10b88650166108202bc029003a011446f855a808b01441068029003a05b4030804500ae017c07a810101fe05043e9802b010e01941d186c50392078c06b87c511e20d0410081970332005c11f81c280cb0774068877300f9017e030810d105e0aa40e487350d5d015e030816d00ae043c15580d70abd015e00d80f0808b05b4022855d059e128a022c06102da083402b81d10546011418982fd04e603d40a087d30056021c1f289010825015e0b6820d0d82035c155888109f5014600d858d02b6018422182610392014415f82ab0ff612da028c15b10961b2a00ec01b003a16f40ad858d00c2206c15882e7000a06340a4401d8272075410682bf05c60aac00d81531036194c00e83ee80830b2406b86c0807f035c35e402580e204fa00dc01b0052009201dc16f0c35006e00d8157036a00ec20680a5080e00b41d7403b82ae006c00280d3007e00ec243814f0e3d00fe00d8005007e034c00c827e807f055c00d81b5088216040ad8027805a16c2012c0250c4a12342de82cd001a00643b78297036e1a72012c02708fe006c08286c503921f4c04382cd03c609643e382010d8623bc012403d85d613fa013c47f09fe15840ea82cd049a1d742de801b118220f4312402589221ac418c401b803600a434e81d308fe0b3416d82530d8a008e07b8004803b0634002401b82ae006c2d885ed0d56120420387d900be0064132401b804a0074220857505c2017c3b4801b05ca099c013401d804a05dc00e8023003208340d38474804705dc00283af07ba05b411380d9082206cc16783c90596103a00ec01d075e0f740b687d710e60a340e3873505fe0ce4052401d8046113400d801d0fad008e0bb821702da017c01187690f4a0b8c07a826d051e214c023876f0056024c2e681410a3d00960ad84870be2103400c87d90036007614a82550049002e0f1862e801303e41894005818e055c0058005007a161c033803f00c60c9c2be8005003a00243f9803d0396002c01f83d900ce161c0bb8188803b019c0058005003a00f42c380c7042e05dc01f80630452033c07a82c0807b0074002800b0012031c12481b50afa019c0168745087900160028041003a031c01e8639036a183c05c8067007e092400580090e8a11bc00c80bf023e0a52020c05107b200f4005821b0446010409f83410321014600580c707b2086c111801d001209240da8745059e05b448b83d708e100f6028800b07b2) (ReplayFast.packedGroup 6 0x56c03c813d02ca23d2013c001003603ec05280bb02ca002c1ae401f816a00b406881d30122055404c401b803a004c00d80630056083442e80b7114a078c18c80ad0001006e057885d016e00ac00d820d00ee04c4040401b816e007c00d8027013e056c0988256804f02dc15f834104660a2402a803302c2009c023401b8092019c00d82568057012c015883c809701a40e3807503ba004c025800f041a0afc1a0807f008e219c036407f80d201d40ee800f0026012c045807f029a08343ad404b8116012c0b5807f82b603ec175806680eb01d4001806900fe012c06081ad002501fe40481c7011a01fc023880500d901fe001807f02b6018c022811310860c3203ac00300d2071c03b801300ea023405980c10faa021a03ac08707ae012e03a804a816705340364069816a01a2049c743002501a60d4800101562024056806901821c5a034c04700d201b2040c09f06ba056a00fc01f012501fe1678002806701fc019808081531e7c009408781f6053402e401f812a007c04c4085809e01ba038c07100a101a60c080cb05f100a60598028806702dc0ce8032807b0b3c028402d83a60212015c1b500c6004c46f8003032607240f1804f041a00ac05b80eb05860b3c15f87c706060d04043802d0f56086401e404f91be000c00980ab03c6064c105802b016e03ac04780db00c60b6c19782bf049a1fc43e383030e6a0aac3ae8087005a1f4c101821701ea02f400880a9048a1d240868069028a013a068c1d300b901de03b815a811b012c049805d01821f52045c0950096024c175805c80ab01840d9806c8087024c04f80430025013e02a808a8057004c0468001119e00ac02180888057013c000808d01a6237c00180f50056082c3b388cf03c6085c0688864811b034c07a8001011a0242069c0ed01ca013c000802b11be000c04380130156064c449830506060b5c1a2873b06d20242068c0890166012a007c00f0089033e0048092819b078c00940218e02008438740c1800601c403180c0819705940b38084801f04c4007400582520012064c1210009031e0918004818b049c00240c3828e001205fc11b000902ee0a78004811b059c1c34063800a237c0018063012501360008043825e05ec15d4041843e004a007c01300f6003c03e85c3002601ec02080bf017601340468205042203d447b80b700860cbc061833a811b04cc2da404d80f607f40ff80e10056030c0268042801f003c07c81fb0406084203bc14d012501d60b5806c80c7052c08e805f8ed6004a016c5b50f621e7a013c8670025007e0ce804a8027004c46f808d0006098401182cf003d004e013808d00c600b403b80b1015e004c08582af04a6001413d801e80270234016807701f2017c07a800102ce03b4073802b00c60984092807505ae05fa001c0030025002e001800a801b000c00640c380060762060c003066d02fe00188be8177000c13140b7800611fa05ac003095502be0018856815b000c42640ab80061372054c0030735029e00185ee814b000c30f40a380061aca04fc0030b6d027600186048133000c2f5409580061552049c0030b5d02460018694811b000c35440898006191a042c0030d41020e00183908103000c215407f800610e203ec0030b2501ee001858480f3000c2bd40778006197a03ac0030d6d01b6001850280cf000c2b34065800614fa031c0030ad9018600185f880bf000c317405d8006186202dc0030a610166001846680af000c22d40518006134a025c00309e501260018558808f000c27b40458006145a021c003088d010600184be807f000c26f403d8006132201dc003090900ce0018452805b000c016862f04c2083400088cf0926007423c86b6805b233c019800311ae098423f8873005900ce001849304c20064006402d8006098400085fb01d20414015800d119e124c01686c70496093a016c019008500a637a8004804f000c24980270c5e098405c820d001a006405f8297036e1aa2013c0030ada0984106801f00da1aa405a885d0925008e0b38000803f000c283401d8006235a00dc1690007045c001801d0ef20c8400d8209003e000412889190d45007e3bc832504a6006c32e80230c8500763bc83210036082408b84ef1232000200dc20900361de419087370001006e001802903a2007c3bc8027066a060418f827905da006c0798033003a1fbc0f181bb071622ac0a181190229009e18e8735063e09e400f802703c60e2c455809102b20002013c0270c89007e3bc802d003603ac190801e805b1de418f8261004a13c2013c6930d3e012430b401f841e04ea00ec779063e0a8430b826100f2191200dc00303c9005e08e800480271b2440486a50002208435a40118c7a162c106864f002200140a5801302ae192a009c16b0eb5004632881170c9a088432786510ef20c7c176880b0b1601c426b40018022233c00040118026004400284d90b1a00040ab86410ca6057c36e853880270014009801b02b612dc05980e305c1004e00e8013002e01c400f8004802f001400b802d00c6004c01381d10316240c171402d803a006c35c808509f1009e02584f4803f13f447d81e3033e13aa00ec19b0025005e1ff8413080e0734106801103c6095c0ab840c8027006c009801711be00142ad8109079203c407140178d72005c00e81c90d81))) (q (ReplayFast.packedGroup 4 0x3c001801901220254058802c8007003c001805b00ba005c00487fe800b001c0018063001a005402e80170012001415c802500a10056031800f000603e400c80910106085c0168023017e010407c80c303e2005412040238006003c07c81710025006600180170012017a007c01b007e006c03e80890006005c00c804f013a075c00740198036006442e809d0006019403e8073053e0a4c181891b0025006600d8065000602240158058801f03044084007801a006400d800f0006008c00c800f0006001c15e80468047022400b815d007d001e07c80068033006442e800f000601c400c885d00ba000c0eb800f0046068200fc217003d001e0168217000e031c0648015003f007c121402d921e007e0bd8000802b0d041a4828f05420acc14f876f0646037c463806b002a028402981c2801f003c0318044801f023c00c885d001d006600d801f009e02dc001820b01560cbc39a801900c600b401e800304160bec119402d8036013c01d8057042e03e405440198036013c05580b700b2027400c8062805706f401f4027803601f407c807a8033071400c800c803f01bc00dc8dd0056006c0008027005a027c05180a7041a059400f8274805b009c00080ad00562294016820d006601843688341003a032c15f403382ca02ec1698012805b) (q (ReplayFast.packedGroup 3 0x8ac00140058006055c000800d000a1c7a006c0210dfd002e0ab8002801300d401b400782f605d4241400582f605d420440038036000c0088013009a0222001c013000a018c00181dd000e02dc079800901f202e404d80dc80130014009801b009e0294026805c800f00740028063041a006c02782bf061a001c02e800b001207ca003c005003a018c10682bf06820c3407c801f012200a40234005803600140448013000a006c0268010800b00040578005000e059c048801303c6025a003c043000a083416d8253019a1702002c049008a0254106817b0125000e00d8085000a000c0078045004e033c3984003800a) (ReplayFast.packedGroup 1 0x600c401780010016002400387290e4603143934003800600c40058005005e00e405d826a8007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13955 : (runProg 6 (evenMask 217) (s13955,get4 s13955 0) p13955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h52 h56 h63 h64 h68 h76 h84 h90 h100 h106 h107 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84) u100 100)
  have u72 := (R (R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84) u100 100)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u119 := (R (R (R (R (R Z2875 u87 87) u103 103) u117 117) u120 120) u127 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u75 := (R (R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79) u107 107)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have u105 := (R (R (R u106 (R (R Z2187 u74 74) u98 98) 106) u110 110) u122 122)
  have u108 := (R (R (R u106 (R (R Z2188 u74 74) u98 98) 106) u110 110) u122 122)
  have u44 := (R u108 Z2242 108)
  have u123 := (R u121 (R u105 Z2956 105) 121)
  have u125 := (R u121 (R u105 Z2959 105) 121)
  have u113 := (R u121 (R u105 Z2961 105) 121)
  have u89 := (R u121 (R u105 Z2963 105) 121)
  have u41 := (R u105 Z2083 105)
  have u109 := (R u121 (R u106 (R u105 Z2115 105) 106) 121)
  have u111 := (R (R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109) u127 127)
  have u101 := (R (R (R (R (R Z1923 u69 69) u97 97) u103 103) u109 109) u117 117)
  have u102 := (R (R (R (R (R Z1972 u70 70) u98 98) u101 101) u104 104) u110 110)
  have good : Claims4 f s13955 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u57 Z2939 57),(R (R Z4853 u76 76) u102 102),(R Z5513 u109 109)⟩,⟨(R (R Z992 u28 28) u52 52),Z3524,(R (R Z5021 u107 107) u109 109),(R (R Z5685 u100 100) u109 109)⟩,⟨(R u63 Z1563 63),Z3805,(R Z5172 u84 84),(R (R (R Z7252 u28 28) u75 75) u104 104)⟩,⟨Z2454,(R Z4387 u107 107),(R (R Z5332 u90 90) u109 109),Z2454⟩⟩,⟨⟨Z547,Z3071,(R (R Z4910 u84 84) u102 102),(R Z5559 u109 109)⟩,⟨(R u7 Z1132 7),Z3591,(R (R Z5064 u84 84) u107 107),(R Z5736 u102 102)⟩,⟨Z1767,Z3860,Z5215,(R (R (R Z7762 u28 28) u104 104) u119 119)⟩,⟨(R Z2582 u52 52),(R (R Z4635 u109 109) u117 117),(R (R (R Z5359 u90 90) u100 100) u117 117),(R Z2582 u52 52)⟩⟩,⟨⟨Z670,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4944 u90 90) u109 109),(R Z5601 u102 102)⟩,⟨(R (R Z1314 u28 28) u30 30),Z3665,(R Z5089 u84 84),(R (R Z5824 u109 109) u117 117)⟩,⟨(R u7 Z1981 7),Z3882,(R (R Z5247 u100 100) u102 102),(R u7 Z1981 7)⟩,⟨(R Z2741 u61 61),(R (R Z4761 u76 76) u84 84),(R (R Z5399 u90 90) u117 117),(R Z2741 u61 61)⟩⟩,⟨⟨Z774,Z3388,(R Z4982 u107 107),(R (R (R Z5654 u100 100) u102 102) u107 107)⟩,⟨(R (R Z1472 u30 30) u61 61),Z3758,(R (R (R Z5127 u84 84) u100 100) u102 102),(R (R Z6922 u28 28) u70 70)⟩,⟨(R (R Z2320 u41 41) u61 61),(R Z4091 u109 109),(R Z5290 u109 109),(R (R Z2320 u41 41) u61 61)⟩,⟨(R u56 Z2826 56),(R (R Z4815 u76 76) u102 102),(R Z5452 u100 100),(R u56 Z2826 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R u62 (R u57 Z2966 57) 62),(R (R Z4869 u76 76) u107 107),(R (R Z5523 u100 100) u107 107)⟩,⟨Z1032,Z3534,(R Z5030 u109 109),(R Z5691 u100 100)⟩,⟨Z1606,Z3823,(R Z5195 u90 90),(R (R (R Z7285 u52 52) u75 75) u104 104)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z4521 u102 102) u109 109),(R (R Z5341 u90 90) u102 102),(R (R Z2477 u44 44) u64 64)⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R u108 Z3116 108),(R (R Z4917 u84 84) u117 117),Z5567⟩,⟨(R u7 Z1148 7),Z3614,(R Z5068 u84 84),(R (R Z5748 u102 102) u117 117)⟩,⟨(R (R Z1839 u44 44) u52 52),Z3864,(R Z5226 u107 107),(R (R (R Z7846 u52 52) u104 104) u111 111)⟩,⟨(R (R (R Z2612 u82 82) u98 98) u122 122),Z4667,(R (R Z5366 u90 90) u102 102),(R (R (R Z2612 u82 82) u98 98) u122 122)⟩⟩,⟨⟨(R (R (R (R Z700 u70 70) u74 74) u80 80) u110 110),(R u126 Z3303 126),(R Z4954 u100 100),(R (R Z5617 u107 107) u109 109)⟩,⟨(R Z1365 u28 28),Z3689,(R Z5100 u84 84),(R Z5858 u117 117)⟩,⟨Z2041,Z3886,(R (R Z5254 u100 100) u117 117),Z2041⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z4776 u76 76) u109 109),(R (R Z5413 u90 90) u117 117),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u1 Z817 1),Z3437,(R (R Z4991 u100 100) u102 102),(R (R Z5658 u100 100) u102 102)⟩,⟨(R u126 Z1530 126),Z3763,(R (R Z5136 u84 84) u100 100),(R (R (R Z6944 u52 52) u70 70) u80 80)⟩,⟨(R u62 Z2358 62),(R (R Z4145 u84 84) u102 102),(R Z5299 u117 117),(R u62 Z2358 62)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z4826 u76 76) u100 100),(R (R Z5460 u102 102) u117 117),(R u63 (R u56 Z2833 56) 63)⟩⟩⟩,⟨⟨⟨Z267,(R u57 Z3021 57),(R (R Z4878 u76 76) u109 109),(R (R Z5528 u100 100) u117 117)⟩,⟨Z1077,Z3566,Z5040,(R (R Z5703 u100 100) u117 117)⟩,⟨(R Z1654 u88 88),Z3829,(R Z5201 u90 90),(R (R (R Z7512 u28 28) u82 82) u88 88)⟩,⟨(R u57 Z2509 57),(R Z4545 u102 102),(R (R Z5348 u90 90) u117 117),(R u57 Z2509 57)⟩⟩,⟨⟨(R (R (R (R Z651 u69 69) u73 73) u79 79) u109 109),(R u62 Z3191 62),(R Z4926 u102 102),(R (R Z5587 u100 100) u102 102)⟩,⟨(R u56 Z1197 56),Z3618,(R (R (R Z5076 u84 84) u90 90) u100 100),(R (R Z5794 u107 107) u109 109)⟩,⟨Z1893,Z3874,Z5233,Z1893⟩,⟨(R Z2638 u52 52),(R Z4745 u76 76),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z2638 u52 52)⟩⟩,⟨⟨(R (R (R (R Z704 u70 70) u74 74) u80 80) u110 110),Z3333,Z4960,(R Z5623 u107 107)⟩,⟨(R (R (R Z1393 u75 75) u89 89) u123 123),Z3735,(R (R Z5111 u84 84) u117 117),(R (R Z6549 u28 28) u104 104)⟩,⟨(R Z2052 u8 8),(R (R Z4005 u76 76) u102 102),(R Z5262 u102 102),(R Z2052 u8 8)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R (R Z4788 u76 76) u90 90) u102 102),(R Z5431 u100 100),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z879,Z3456,(R (R Z4998 u100 100) u117 117),(R (R Z5673 u100 100) u107 107)⟩,⟨(R u126 Z1542 126),Z3780,(R (R (R Z5144 u84 84) u102 102) u117 117),(R (R (R Z7026 u70 70) u101 101) u119 119)⟩,⟨(R Z2370 u42 42),(R (R Z4271 u90 90) u102 102),(R (R Z5315 u90 90) u100 100),(R Z2370 u42 42)⟩,⟨(R u56 Z2888 56),(R Z4832 u76 76),(R Z5481 u109 109),(R u56 Z2888 56)⟩⟩⟩,⟨⟨⟨Z452,(R u63 (R u57 Z3031 57) 63),(R (R Z4899 u76 76) u117 117),(R Z5540 u102 102)⟩,⟨(R Z1102 u30 30),Z3572,(R Z5059 u84 84),(R (R Z5726 u102 102) u109 109)⟩,⟨(R u1 Z1666 1),Z3835,Z5209,(R (R (R Z7695 u28 28) u52 52) u88 88)⟩,⟨(R u57 Z2525 57),(R (R Z4607 u107 107) u117 117),(R (R (R Z5355 u90 90) u100 100) u109 109),(R u57 Z2525 57)⟩⟩,⟨⟨Z657,(R u126 Z3208 126),Z4935,(R Z5593 u100 100)⟩,⟨(R u57 Z1242 57),Z3653,(R (R Z5081 u84 84) u90 90),(R Z5817 u109 109)⟩,⟨Z1935,Z3878,(R Z5239 u109 109),Z1935⟩,⟨Z2694,(R (R (R Z4756 u76 76) u84 84) u100 100),(R (R Z5390 u90 90) u109 109),Z2694⟩⟩,⟨⟨(R u7 Z725 7),Z3382,(R Z4971 u109 109),(R (R Z5628 u109 109) u117 117)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z3741,(R (R Z5119 u84 84) u109 109),(R (R Z6685 u104 104) u119 119)⟩,⟨Z2297,Z4063,(R Z5283 u107 107),Z2297⟩,⟨(R u62 Z2790 62),(R (R Z4797 u76 76) u90 90),(R (R Z5445 u100 100) u107 107),(R u62 Z2790 62)⟩⟩,⟨⟨Z940,Z3505,(R Z5006 u102 102),(R (R Z5678 u100 100) u107 107)⟩,⟨(R u63 Z1557 63),Z3787,(R (R Z5165 u84 84) u109 109),(R (R (R Z7080 u52 52) u74 74) u80 80)⟩,⟨(R u63 Z2409 63),(R (R Z4299 u90 90) u117 117),(R (R Z5323 u90 90) u117 117),(R u63 Z2409 63)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R Z4844 u76 76) u100 100),Z5492,(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2941 57),(R (R (R Z4855 u76 76) u102 102) u117 117),Z5514⟩,⟨(R (R (R Z995 u4 4) u28 28) u52 52),Z3527,(R Z5022 u107 107),(R Z5687 u100 100)⟩,⟨(R u63 Z1566 63),Z3806,(R Z5176 u84 84),(R (R (R Z7254 u28 28) u75 75) u111 111)⟩,⟨Z2456,(R Z4391 u109 109),(R Z5333 u90 90),Z2456⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z4913 u84 84) u109 109),(R (R Z5562 u109 109) u117 117)⟩,⟨(R u7 Z1135 7),Z3594,(R (R Z5065 u84 84) u109 109),(R (R Z5739 u102 102) u117 117)⟩,⟨Z1770,Z3861,Z5216,(R (R (R Z7815 u52 52) u98 98) u111 111)⟩,⟨(R Z2586 u52 52),(R Z4641 u109 109),(R (R Z5361 u90 90) u100 100),(R Z2586 u52 52)⟩⟩,⟨⟨(R Z675 u30 30),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4945 u90 90),(R Z5602 u102 102)⟩,⟨Z1341,Z3671,(R (R Z5090 u84 84) u100 100),(R Z5826 u109 109)⟩,⟨(R u7 Z1986 7),Z3883,(R (R Z5249 u100 100) u107 107),(R u7 Z1986 7)⟩,⟨(R Z2743 u61 61),(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z5401 u90 90),(R Z2743 u61 61)⟩⟩,⟨⟨Z777,Z3425,(R Z4983 u109 109),(R (R (R Z5655 u100 100) u102 102) u109 109)⟩,⟨Z1487,Z3759,(R (R (R Z5129 u84 84) u100 100) u107 107),(R (R Z6926 u70 70) u101 101)⟩,⟨(R (R Z2321 u41 41) u61 61),Z4095,Z5292,(R (R Z2321 u41 41) u61 61)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z4818 u76 76) u109 109),(R (R Z5456 u102 102) u109 109),(R u63 (R u56 Z2827 56) 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R u62 (R u57 Z2970 57) 62),(R (R Z4874 u76 76) u107 107),(R (R Z5524 u100 100) u109 109)⟩,⟨Z1044,Z3545,(R (R Z5032 u109 109) u117 117),(R (R Z5694 u100 100) u117 117)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3826,(R (R Z5196 u90 90) u100 100),(R (R Z7297 u28 28) u80 80)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z4523 u102 102) u109 109),(R (R Z5343 u90 90) u107 107),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨Z599,(R u108 Z3117 108),(R Z4919 u84 84),(R Z5568 u117 117)⟩,⟨(R u56 Z1191 56),Z3615,(R (R Z5069 u84 84) u117 117),(R (R Z5789 u107 107) u109 109)⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),Z3866,(R Z5227 u109 109),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,⟨Z2613,(R Z4715 u117 117),(R (R Z5367 u90 90) u102 102),Z2613⟩⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u110 110),(R u126 Z3306 126),(R Z4955 u102 102),(R Z5618 u107 107)⟩,⟨Z1372,Z3716,(R (R Z5103 u84 84) u100 100),(R (R Z6337 u80 80) u111 111)⟩,⟨(R u56 Z2042 56),(R Z3995 u76 76),(R (R Z5259 u102 102) u107 107),(R u56 Z2042 56)⟩,⟨(R u62 Z2777 62),(R Z4778 u76 76),(R Z5419 u100 100),(R u62 Z2777 62)⟩⟩,⟨⟨Z873,Z3451,(R (R Z4994 u100 100) u109 109),(R (R (R Z5659 u100 100) u102 102) u117 117)⟩,⟨(R u126 Z1535 126),Z3775,(R (R (R Z5140 u84 84) u102 102) u109 109),(R (R Z6976 u70 70) u101 101)⟩,⟨(R u62 Z2362 62),(R (R Z4147 u84 84) u102 102),Z5301,(R u62 Z2362 62)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z4827 u76 76) u102 102),(R Z5462 u102 102),(R u63 (R u56 Z2834 56) 63)⟩⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R u57 Z3022 57),(R (R (R Z4879 u76 76) u109 109) u117 117),(R (R Z5534 u102 102) u109 109)⟩,⟨Z1095,Z3568,(R Z5052 u117 117),(R (R (R Z5721 u102 102) u107 107) u117 117)⟩,⟨(R Z1655 u80 80),Z3830,(R Z5202 u90 90),(R (R (R Z7520 u52 52) u82 82) u88 88)⟩,⟨(R u57 Z2512 57),(R Z4547 u102 102),(R Z5350 u90 90),(R u57 Z2512 57)⟩⟩,⟨⟨Z652,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z4929 u109 109),(R (R Z5589 u100 100) u107 107)⟩,⟨(R u56 Z1200 56),Z3619,(R (R (R Z5077 u84 84) u90 90) u102 102),(R Z5800 u107 107)⟩,⟨Z1925,Z3875,(R Z5235 u100 100),Z1925⟩,⟨(R (R (R (R Z2660 u99 99) u113 113) u119 119) u123 123),(R (R Z4747 u76 76) u117 117),(R (R Z5383 u90 90) u107 107),(R (R (R (R Z2660 u99 99) u113 113) u119 119) u123 123)⟩⟩,⟨⟨(R u7 Z707 7),Z3335,Z4964,(R Z5625 u109 109)⟩,⟨Z1427,Z3737,(R Z5113 u84 84),(R (R Z6565 u28 28) u119 119)⟩,⟨Z2207,(R (R Z4015 u76 76) u107 107),(R (R Z5264 u102 102) u117 117),Z2207⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z5435 u109 109),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z882,Z3458,(R (R Z5003 u102 102) u107 107),(R (R Z5674 u100 100) u107 107)⟩,⟨(R u126 Z1546 126),Z3783,(R (R Z5146 u84 84) u102 102),(R (R Z7058 u28 28) u74 74)⟩,⟨Z2402,(R (R Z4279 u90 90) u107 107),(R (R Z5316 u90 90) u102 102),Z2402⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z4834 u76 76) u117 117),(R (R Z5484 u109 109) u117 117),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩⟩,⟨⟨⟨Z503,(R u57 Z3032 57),(R Z4904 u84 84),(R (R Z5551 u107 107) u109 109)⟩,⟨(R (R Z1124 u82 82) u88 88),Z3574,(R Z5060 u84 84),(R (R (R Z5728 u102 102) u109 109) u117 117)⟩,⟨Z1715,Z3854,(R Z5210 u100 100),(R (R Z7703 u52 52) u88 88)⟩,⟨Z2560,(R Z4613 u107 107),(R (R Z5356 u90 90) u100 100),Z2560⟩⟩,⟨⟨Z663,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z4939 u90 90),(R (R Z5594 u100 100) u117 117)⟩,⟨(R u57 Z1248 57),Z3654,(R (R Z5083 u84 84) u90 90),(R Z5818 u109 109)⟩,⟨Z1936,Z3879,Z5241,Z1936⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z4757 u76 76) u84 84) u102 102),(R (R (R Z5393 u90 90) u109 109) u117 117),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z761,Z3384,Z4977,(R Z5630 u109 109)⟩,⟨Z1447,Z3742,(R Z5121 u84 84),(R (R Z6705 u111 111) u119 119)⟩,⟨(R (R Z2316 u41 41) u61 61),Z4067,(R Z5285 u109 109),(R (R Z2316 u41 41) u61 61)⟩,⟨(R u62 Z2792 62),(R (R Z4801 u76 76) u100 100),(R Z5447 u100 100),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),Z3509,(R Z5007 u102 102),(R (R Z5680 u100 100) u109 109)⟩,⟨Z1559,Z3789,(R (R Z5166 u84 84) u109 109),(R (R (R Z7129 u28 28) u74 74) u98 98)⟩,⟨(R u63 Z2413 63),Z4315,(R Z5325 u90 90),(R u63 Z2413 63)⟩,⟨(R u57 Z2933 57),(R (R (R Z4845 u76 76) u100 100) u117 117),(R Z5504 u117 117),(R u57 Z2933 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2946 57),(R (R Z4857 u76 76) u102 102),Z5519⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),Z3528,(R Z5027 u107 107),(R Z5688 u100 100)⟩,⟨Z1580,Z3808,(R Z5181 u84 84),(R (R (R Z7255 u28 28) u52 52) u75 75)⟩,⟨Z2469,(R Z4485 u100 100),(R Z5338 u90 90),Z2469⟩⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4914 u84 84),(R Z5564 u109 109)⟩,⟨(R u7 Z1137 7),Z3595,(R Z5066 u84 84),(R Z5741 u102 102)⟩,⟨Z1773,Z3862,(R Z5223 u100 100),(R (R (R Z7826 u99 99) u104 104) u119 119)⟩,⟨(R (R (R Z2608 u82 82) u113 113) u122 122),(R Z4643 u109 109),(R (R (R Z5364 u90 90) u102 102) u107 107),(R (R (R Z2608 u82 82) u113 113) u122 122)⟩⟩,⟨⟨(R Z677 u30 30),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4946 u90 90),(R (R Z5604 u102 102) u117 117)⟩,⟨(R Z1363 u28 28),Z3674,(R (R Z5091 u84 84) u102 102),(R (R Z5833 u109 109) u117 117)⟩,⟨(R u7 Z1992 7),Z3884,(R (R Z5250 u100 100) u109 109),(R u7 Z1992 7)⟩,⟨(R Z2744 u61 61),(R (R Z4766 u76 76) u84 84),(R (R Z5404 u90 90) u117 117),(R Z2744 u61 61)⟩⟩,⟨⟨(R Z780 u8 8),Z3433,Z4984,(R (R Z5656 u100 100) u102 102)⟩,⟨(R (R Z1495 u89 89) u125 125),Z3760,(R (R Z5131 u84 84) u100 100),(R (R Z6930 u52 52) u70 70)⟩,⟨(R u62 Z2351 62),(R (R Z4127 u84 84) u90 90),(R Z5294 u117 117),(R u62 Z2351 62)⟩,⟨(R u56 Z2828 56),(R Z4819 u76 76),(R Z5457 u102 102),(R u56 Z2828 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R u62 (R u57 Z2972 57) 62),(R (R Z4876 u76 76) u109 109),(R Z5525 u100 100)⟩,⟨(R (R (R (R Z1072 u69 69) u81 81) u87 87) u117 117),Z3563,(R Z5034 u109 109),(R Z5696 u100 100)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3827,(R (R Z5197 u90 90) u102 102),(R (R Z7305 u52 52) u80 80)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z4527 u102 102),(R (R Z5344 u90 90) u109 109),(R (R Z2480 u44 44) u64 64)⟩⟩,⟨⟨Z609,(R (R Z3119 u122 122) u123 123),(R Z4921 u90 90),Z5570⟩,⟨Z1193,Z3616,(R Z5071 u84 84),(R (R Z5790 u107 107) u109 109)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),Z3868,Z5228,(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨(R Z2634 u52 52),(R (R Z4739 u76 76) u100 100),(R (R (R Z5369 u90 90) u102 102) u117 117),(R Z2634 u52 52)⟩⟩,⟨⟨(R (R (R Z702 u70 70) u80 80) u110 110),Z3319,(R Z4958 u109 109),(R Z5619 u107 107)⟩,⟨(R (R Z1389 u89 89) u123 123),Z3719,(R (R Z5107 u84 84) u109 109),(R Z6445 u119 119)⟩,⟨(R u56 Z2044 56),(R (R Z4001 u76 76) u100 100),(R (R Z5260 u102 102) u109 109),(R u56 Z2044 56)⟩,⟨(R u62 Z2780 62),(R (R Z4786 u76 76) u90 90),(R Z5423 u109 109),(R u62 Z2780 62)⟩⟩,⟨⟨Z875,Z3452,(R Z4995 u100 100),(R (R Z5661 u100 100) u102 102)⟩,⟨(R u126 Z1536 126),Z3776,(R (R Z5141 u84 84) u102 102),(R (R Z7003 u70 70) u101 101)⟩,⟨(R u62 Z2364 62),(R Z4191 u90 90),(R Z5308 u117 117),(R u62 Z2364 62)⟩,⟨(R u63 Z2836 63),(R (R Z4829 u76 76) u107 107),(R (R Z5473 u107 107) u109 109),(R u63 Z2836 63)⟩⟩⟩,⟨⟨⟨Z443,(R u63 (R u57 Z3029 57) 63),(R (R Z4881 u76 76) u109 109),(R Z5535 u102 102)⟩,⟨(R Z1098 u30 30),Z3569,(R (R Z5057 u84 84) u90 90),(R (R Z5723 u102 102) u107 107)⟩,⟨(R (R Z1656 u80 80) u88 88),Z3832,(R (R Z5204 u90 90) u117 117),(R (R (R Z7529 u28 28) u52 52) u82 82)⟩,⟨(R u57 Z2518 57),(R (R Z4591 u107 107) u109 109),(R (R (R Z5352 u90 90) u100 100) u102 102),(R u57 Z2518 57)⟩⟩,⟨⟨Z653,(R u126 Z3201 126),Z4930,(R (R Z5590 u100 100) u109 109)⟩,⟨(R Z1203 u8 8),Z3620,(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z5805 u107 107)⟩,⟨Z1926,Z3876,(R Z5236 u102 102),Z1926⟩,⟨(R (R (R Z2661 u113 113) u119 119) u123 123),(R (R Z4751 u76 76) u84 84),(R (R (R Z5386 u90 90) u107 107) u117 117),(R (R (R Z2661 u113 113) u119 119) u123 123)⟩⟩,⟨⟨(R u7 Z714 7),Z3337,(R Z4967 u100 100),(R Z5626 u109 109)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z3738,(R (R Z5115 u84 84) u100 100),(R (R Z6677 u104 104) u111 111)⟩,⟨(R (R Z2212 u41 41) u44 44),(R (R Z4019 u76 76) u109 109),(R Z5266 u102 102),(R (R Z2212 u41 41) u44 44)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z4792 u76 76) u90 90),Z5437,(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z917,Z3469,(R (R Z5004 u102 102) u109 109),(R (R Z5675 u100 100) u107 107)⟩,⟨Z1553,Z3784,(R (R (R Z5157 u84 84) u107 107) u109 109),(R (R Z7066 u52 52) u74 74)⟩,⟨(R u63 Z2404 63),(R (R Z4283 u90 90) u109 109),(R (R Z5319 u90 90) u109 109),(R u63 Z2404 63)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R (R Z4838 u76 76) u100 100) u102 102),(R Z5486 u109 109),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩⟩,⟨⟨⟨Z512,(R u57 Z3033 57),(R (R Z4905 u84 84) u90 90),(R Z5552 u107 107)⟩,⟨(R (R Z1127 u70 70) u82 82),Z3575,(R (R Z5061 u84 84) u100 100),(R (R Z5730 u102 102) u109 109)⟩,⟨Z1724,Z3858,(R Z5211 u102 102),(R (R (R Z7746 u28 28) u52 52) u98 98)⟩,⟨Z2570,(R Z4621 u109 109),(R (R Z5357 u90 90) u100 100),Z2570⟩⟩,⟨⟨Z665,(R u63 Z3231 63),(R (R Z4940 u90 90) u100 100),(R (R Z5599 u102 102) u107 107)⟩,⟨(R (R Z1310 u28 28) u30 30),Z3656,(R (R (R Z5084 u84 84) u90 90) u117 117),(R (R Z5819 u109 109) u117 117)⟩,⟨Z1948,Z3880,(R Z5243 u117 117),Z1948⟩,⟨Z2732,(R (R (R Z4759 u76 76) u84 84) u107 107),(R (R Z5395 u90 90) u109 109),Z2732⟩⟩,⟨⟨Z770,Z3385,(R Z4979 u100 100),(R Z5639 u117 117)⟩,⟨(R (R Z1469 u30 30) u61 61),Z3754,(R (R Z5123 u84 84) u117 117),(R (R (R Z6891 u28 28) u70 70) u74 74)⟩,⟨(R (R Z2318 u41 41) u61 61),(R Z4077 u102 102),(R Z5286 u109 109),(R (R Z2318 u41 41) u61 61)⟩,⟨(R u126 Z2816 126),(R (R Z4805 u76 76) u109 109),(R Z5449 u100 100),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),Z3510,(R (R Z5008 u102 102) u117 117),(R (R Z5681 u100 100) u109 109)⟩,⟨(R u63 Z1560 63),Z3801,(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R (R Z7130 u28 28) u74 74) u99 99)⟩,⟨(R u63 Z2418 63),(R Z4339 u109 109),(R (R Z5328 u90 90) u100 100),(R u63 Z2418 63)⟩,⟨(R u57 Z2935 57),(R (R Z4847 u76 76) u100 100),(R Z5509 u100 100),(R u57 Z2935 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u57 (R Z2948 u41 41) 57) u61 61),(R (R (R Z4868 u76 76) u107 107) u109 109),(R (R Z5521 u100 100) u102 102)⟩,⟨Z1023,Z3531,(R Z5029 u109 109),(R (R Z5689 u100 100) u117 117)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z3809,(R (R Z5188 u84 84) u117 117),(R (R (R Z7276 u52 52) u75 75) u99 99)⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z4499 u100 100) u117 117),(R (R Z5340 u90 90) u100 100),(R (R Z2475 u44 44) u64 64)⟩⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4915 u84 84),Z5566⟩,⟨(R u7 Z1146 7),Z3596,(R Z5067 u84 84),(R (R Z5743 u102 102) u117 117)⟩,⟨Z1819,Z3863,(R Z5224 u102 102),(R (R (R Z7830 u52 52) u99 99) u111 111)⟩,⟨(R (R (R (R Z2611 u82 82) u98 98) u113 113) u122 122),(R Z4659 u117 117),(R (R (R Z5365 u90 90) u102 102) u109 109),(R (R (R (R Z2611 u82 82) u98 98) u113 113) u122 122)⟩⟩,⟨⟨(R Z678 u30 30),(R u126 Z3302 126),(R Z4950 u90 90),(R Z5606 u102 102)⟩,⟨(R Z1364 u28 28),Z3675,(R (R Z5094 u84 84) u109 109),(R Z5848 u117 117)⟩,⟨(R u56 Z2036 56),Z3885,(R Z5251 u100 100),(R u56 Z2036 56)⟩,⟨Z2772,(R (R Z4772 u76 76) u100 100),(R Z5406 u90 90),Z2772⟩⟩,⟨⟨(R u1 Z814 1),Z3434,Z4989,(R (R Z5657 u100 100) u102 102)⟩,⟨(R (R Z1496 u89 89) u125 125),Z3762,(R (R (R Z5134 u84 84) u100 100) u117 117),(R (R (R Z6936 u28 28) u70 70) u80 80)⟩,⟨(R u62 Z2356 62),(R Z4139 u84 84),Z5296,(R u62 Z2356 62)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z4822 u76 76) u117 117),(R Z5458 u102 102),(R u63 (R u56 Z2830 56) 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R u63 (R u57 Z3019 57) 63),(R (R Z4877 u76 76) u109 109),(R Z5527 u100 100)⟩,⟨Z1076,Z3564,(R Z5038 u117 117),(R (R Z5698 u100 100) u117 117)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3828,(R (R Z5200 u90 90) u109 109),(R (R (R Z7448 u28 28) u80 80) u104 104)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u111 111),(R (R Z4539 u102 102) u117 117),(R Z5346 u90 90),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u111 111)⟩⟩,⟨⟨(R (R (R (R Z647 u69 69) u73 73) u79 79) u109 109),(R u62 Z3189 62),(R Z4925 u100 100),(R Z5582 u117 117)⟩,⟨(R u56 Z1195 56),Z3617,(R (R Z5075 u84 84) u90 90),(R (R (R Z5792 u107 107) u109 109) u117 117)⟩,⟨Z1879,Z3873,(R Z5231 u117 117),Z1879⟩,⟨(R Z2635 u52 52),(R (R Z4743 u76 76) u109 109),(R (R Z5371 u90 90) u102 102),(R Z2635 u52 52)⟩⟩,⟨⟨(R (R (R Z703 u70 70) u74 74) u110 110),Z3326,Z4959,(R (R Z5621 u107 107) u117 117)⟩,⟨(R (R (R Z1390 u75 75) u89 89) u123 123),Z3733,(R Z5108 u84 84),(R (R Z6525 u52 52) u88 88)⟩,⟨(R u56 Z2047 56),(R (R Z4003 u76 76) u100 100),(R Z5261 u102 102),(R u56 Z2047 56)⟩,⟨(R u62 Z2781 62),(R (R (R Z4787 u76 76) u90 90) u100 100),Z5424,(R u62 Z2781 62)⟩⟩,⟨⟨Z877,Z3454,(R Z4997 u100 100),(R (R (R Z5672 u100 100) u107 107) u109 109)⟩,⟨(R u126 Z1541 126),Z3778,(R (R Z5142 u84 84) u102 102),(R (R (R Z7024 u70 70) u101 101) u111 111)⟩,⟨(R u62 Z2368 62),(R (R Z4267 u90 90) u100 100),(R Z5314 u90 90),(R u62 Z2368 62)⟩,⟨(R u56 Z2881 56),(R (R Z4830 u76 76) u109 109),(R Z5479 u107 107),(R u56 Z2881 56)⟩⟩⟩,⟨⟨⟨Z446,(R u63 (R u57 Z3030 57) 63),(R (R Z4890 u76 76) u117 117),(R (R Z5538 u102 102) u117 117)⟩,⟨(R Z1100 u30 30),Z3570,(R Z5058 u84 84),(R (R Z5725 u102 102) u109 109)⟩,⟨(R (R Z1658 u80 80) u88 88),Z3833,(R Z5206 u90 90),(R (R (R Z7558 u82 82) u104 104) u111 111)⟩,⟨(R u57 Z2524 57),(R Z4595 u107 107),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u57 Z2524 57)⟩⟩,⟨⟨Z654,(R u126 Z3203 126),Z4931,(R Z5591 u100 100)⟩,⟨(R u57 Z1239 57),Z3635,(R (R (R Z5080 u84 84) u90 90) u109 109),(R (R Z5812 u107 107) u117 117)⟩,⟨Z1929,Z3877,(R Z5238 u107 107),Z1929⟩,⟨(R (R (R Z2663 u99 99) u113 113) u123 123),(R (R Z4755 u76 76) u84 84),(R (R Z5388 u90 90) u107 107),(R (R (R Z2663 u99 99) u113 113) u123 123)⟩⟩,⟨⟨(R u7 Z723 7),Z3341,(R Z4968 u102 102),(R Z5627 u109 109)⟩,⟨(R (R Z1445 u76 76) u84 84),Z3739,(R (R Z5118 u84 84) u107 107),(R (R Z6681 u52 52) u104 104)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z4023 u76 76),(R Z5279 u107 107),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u62 Z2789 62),(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R Z5443 u100 100) u102 102),(R u62 Z2789 62)⟩⟩,⟨⟨Z926,Z3500,(R Z5005 u102 102),(R (R (R Z5676 u100 100) u107 107) u117 117)⟩,⟨Z1554,Z3786,(R (R Z5163 u84 84) u107 107),(R (R (R Z7072 u28 28) u74 74) u80 80)⟩,⟨(R u63 Z2407 63),(R Z4291 u90 90),(R Z5320 u90 90),(R u63 Z2407 63)⟩,⟨(R (R u56 Z2902 56) u64 64),(R (R Z4842 u76 76) u100 100),Z5488,(R (R u56 Z2902 56) u64 64)⟩⟩⟩,⟨⟨⟨Z515,(R u57 Z3034 57),(R (R Z4909 u84 84) u100 100),(R Z5557 u107 107)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z3589,(R (R Z5062 u84 84) u102 102),(R (R Z5734 u102 102) u117 117)⟩,⟨(R (R Z1734 u2 2) u42 42),Z3859,(R Z5214 u109 109),(R (R (R Z7760 u28 28) u104 104) u111 111)⟩,⟨(R Z2581 u52 52),(R Z4623 u109 109),(R (R Z5358 u90 90) u100 100),(R Z2581 u52 52)⟩⟩,⟨⟨Z667,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4941 u90 90) u102 102),(R (R Z5600 u102 102) u109 109)⟩,⟨(R (R Z1311 u28 28) u30 30),Z3661,(R (R Z5086 u84 84) u90 90),(R Z5821 u109 109)⟩,⟨Z1949,Z3881,Z5245,Z1949⟩,⟨(R Z2740 u61 61),(R (R (R Z4760 u76 76) u84 84) u109 109),(R Z5397 u90 90),(R Z2740 u61 61)⟩⟩,⟨⟨Z771,Z3386,(R Z4980 u102 102),(R Z5648 u117 117)⟩,⟨(R (R Z1470 u30 30) u61 61),Z3756,(R Z5125 u84 84),(R (R (R Z6899 u52 52) u70 70) u74 74)⟩,⟨(R Z2319 u61 61),(R Z4087 u107 107),(R (R Z5288 u109 109) u117 117),(R Z2319 u61 61)⟩,⟨(R (R (R Z2821 u102 102) u117 117) u120 120),(R (R Z4814 u76 76) u100 100),(R (R Z5450 u100 100) u117 117),(R (R (R Z2821 u102 102) u117 117) u120 120)⟩⟩,⟨⟨Z971,Z3512,(R Z5010 u102 102),(R (R Z5682 u100 100) u109 109)⟩,⟨(R u63 Z1562 63),Z3803,(R (R Z5170 u84 84) u109 109),(R (R (R Z7132 u28 28) u74 74) u104 104)⟩,⟨Z2423,Z4343,(R (R Z5329 u90 90) u102 102),Z2423⟩,⟨(R u57 Z2937 57),(R (R (R Z4851 u76 76) u102 102) u109 109),(R Z5510 u102 102),(R u57 Z2937 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13955 ok13955)
