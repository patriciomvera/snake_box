import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s34517 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 2751766563) (lf 9371765730346996776988) (lf 2751766563) (lf 2751766563)) (node (lf 57729259986953) (lf 134703731900490) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960209) (lf 999900282413105174) (lf 16040960209) (lf 16040960209))) (node (node (lf 79791760605864921497911300) (lf 109960223064104) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 1117002666804314152) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 828752500516749320) (lf 14966972619) (lf 14966972619)) (node (lf 25502367836) (lf 7969903257133114802212) (lf 25502367836) (lf 25502367836))) (node (node (lf 1187977) (lf 116555346771979) (lf 1187977) (lf 1187977)) (node (lf 101717107859607) (lf 864791191127326774) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691760790363645214744) (lf 5534689831825006821388) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326235) (lf 8191291226307494019142) (lf 3326235) (lf 3326235))) (node (node (lf 87421711769747) (lf 900819985864507416) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575609) (lf 9150620998433449492552) (lf 12953575609) (lf 12953575609)) (node (lf 843875) (lf 7010501419716539875348) (lf 843875) (lf 843875)) (lf 3391821))) (node (node (node (lf 1597573) (lf 116557292929035) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 8486457122796149047324) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311039013063) (lf 134704670769240) (lf 119311039013063) (lf 119311039013063)) (node (lf 811091) (lf 6272631660065350516762) (lf 811091) (lf 811091))) (node (node (lf 1663115) (lf 900814488306286603) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 1144034160575987752) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 7969741112153366380552) (lf 6107619411) (lf 6107619411)) (node (lf 140203773386943) (lf 101166210678822) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013723795) (lf 139646433148939) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 1116992771199778870) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 6051207673089068548108) (lf 121510733373595) (lf 121510733373595)) (lf 3244331)) (node (node (lf 10537361549) (lf 981894675969933336) (lf 10537361549) (lf 10537361549)) (node (lf 15235326147) (lf 9371981933915436531796) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 7969786154746709934100) (lf 56631493189671) (lf 56631493189671)) (lf 3408215))) (node (node (node (lf 4630585349) (lf 9060401176) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 1116978477548781596) (lf 26940786663433) (lf 26940786663433)) (node (lf 113263322349706) (lf 6493920521460625080328) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007253) (lf 747687705076613156) (lf 2007253) (lf 2007253))) (node (node (lf 647179) (lf 100064618528822) (lf 647179) (lf 647179)) (node (lf 11215908654132681343016) (lf 7822284272944942678060) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12544200349672429731908) (lf 855785093397463048) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3178761) (lf 909828291610361904) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670533) (lf 1144050654123114616) (lf 117108525670533) (lf 117108525670533)) (node (lf 104465551409306) (lf 954868681233039424) (lf 104465551409306) (lf 104465551409306)) (node (lf 761885) (lf 828752500785184780) (lf 761885) (lf 761885)) (lf 3391797)) (node (node (lf 1302683) (lf 1035947767908483096) (lf 1302683) (lf 1302683)) (node (lf 117111478853765) (lf 1117012562409242714) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870067985174806694) (lf 882786897804951572) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391845))) (node (node (node (lf 13221798021) (lf 954848891969896476) (lf 13221798021) (lf 13221798021)) (node (lf 783720904639398026) (lf 981884780365135912) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 7305586267904576503816) (lf 1695823) (lf 1695823)) (node (lf 17114783927) (lf 999900283352629284) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695879) (lf 954873081225707592) (lf 1695879) (lf 1695879)) (node (lf 1466531) (lf 1035922479141011500) (lf 1466531) (lf 1466531)) (node (lf 48934106488855) (lf 8191237149027105013768) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178773) (lf 1071965575314260038) (lf 3178773) (lf 3178773))) (node (node (lf 86871553228934) (lf 109955994943512) (lf 86871553228934) (lf 86871553228934)) (node (lf 17114341567) (lf 954873077937373256) (lf 17114341567) (lf 17114341567)) (node (lf 17114587355) (lf 101164465848332) (lf 17114587355) (lf 17114587355)) (lf 3547567)) (node (node (lf 1335331) (lf 1035913683047612444) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 134702523580428) (lf 127007486173379) (lf 127007486173379)) (node (lf 1957999) (lf 7010501420816051503126) (lf 1957999) (lf 1957999)) (lf 3285391)))) (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 335909) (lf 8043645193033766928412) (lf 335909) (lf 335909)) (node (lf 57730333745221) (lf 134705074077790) (lf 57730333745221) (lf 57730333745221)) (node (lf 15973843152) (lf 8191210135125922136086) (lf 15973843152) (lf 15973843152))) (node (node (lf 900799099506311300) (lf 9060401192) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486540) (lf 1035944469373550632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845519) (lf 7674584199774221926408) (lf 16040845519) (lf 16040845519)) (node (lf 1941725) (lf 828755801064947750) (lf 1941725) (lf 1941725))) (node (node (lf 1712273) (lf 1144030862645379156) (lf 1712273) (lf 1712273)) (node (lf 105015642841239) (lf 8486403093894271664182) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762026697) (lf 6272559594774731063308) (lf 136903762026697) (lf 136903762026697)) (node (lf 3522845) (lf 999907975907491910) (lf 3522845) (lf 3522845))) (node (node (lf 14698127515) (lf 1035927976698888216) (lf 14698127515) (lf 14698127515)) (node (lf 869299194305118384) (lf 9372062992111659581512) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007331) (lf 7969732111551181389844) (lf 15504007331) (lf 15504007331)) (lf 3539277))) (node (node (node (lf 1597575) (lf 85770966892568) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 981870486714236956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912455598217) (lf 6051162634893771505672) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023669) (lf 7453232287984164061210) (lf 2023669) (lf 2023669))) (node (node (lf 80999653353768227677749252) (lf 981879282806915083) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 136347495776296) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 6494019600652427411464) (lf 14295916691) (lf 14295916691)) (node (lf 140203706269886) (lf 7969876236634862157862) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 7748434236364146507923) (lf 1117012563684425818) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 9150566945342316298294) (lf 16644571321) (lf 16644571321)) (node (lf 120410684874907) (lf 828744804203675660) (lf 120410684874907) (lf 120410684874907)) (lf 3391789)) (node (node (lf 12684861589) (lf 1144024264971190296) (lf 12684861589) (lf 12684861589)) (node (lf 14161633475) (lf 1035947767908483158) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 891813891221798932) (lf 131407143526599) (lf 131407143526599)) (lf 3342681))) (node (node (node (lf 2483200005) (lf 126450682494987) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128485) (lf 864785690750451752) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436432453) (lf 7453151213295266594824) (lf 5436432453) (lf 5436432453)) (node (lf 8121147479) (lf 765702103586127908) (lf 8121147479) (lf 8121147479))) (node (node (lf 647215) (lf 1116992771199516683) (lf 647215) (lf 647215)) (node (lf 12953460911) (lf 8043681230626878980140) (lf 12953460911) (lf 12953460911)) (node (lf 12544200349672429617172) (lf 936849886690279432) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3293449) (lf 882809992917844030) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 864776894657298456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559213) (lf 1035933474257289280) (lf 12953559213) (lf 12953559213)) (node (lf 1810645) (lf 738667311682322444) (lf 1810645) (lf 1810645)) (lf 3522869)) (node (node (lf 10671579287) (lf 1117019159478976536) (lf 10671579287) (lf 10671579287)) (node (lf 954873085387358340) (lf 9372063008604333998182) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500755017) (lf 891794097059708948) (lf 66527500755017) (lf 66527500755017)) (lf 3539301))) (node (node (node (lf 581639) (lf 981870486713761803) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 1144014369366392872) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 8191029983444245594120) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161192) (lf 8191210142822503530532) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7600842271574581133446) (lf 109960491614280) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 169328146415636) (lf 8486484153190006341676) (lf 169328146415636) (lf 169328146415636)) (node (lf 103367511432038939215151126) (lf 7969885227341442498568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211543) (lf 114361558171728) (lf 3211543) (lf 3211543))) (node (node (lf 13745439023113) (lf 126450682626072) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325175) (lf 9150539933640156676168) (lf 17114325175) (lf 17114325175)) (node (lf 140202699612319) (lf 909804097522712588) (lf 140202699612319) (lf 140202699612319)) (lf 3227975)) (node (node (lf 2886000675) (lf 7379472334386467536924) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278150) (lf 134702523662358) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13503516619794991923246) (lf 828753600967917590) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 11544076450) (lf 7822320292945868685340) (lf 11544076450) (lf 11544076450)) (node (lf 48933703852041) (lf 1103489673596534846) (lf 48933703852041) (lf 48933703852041)) (node (lf 15839396016) (lf 7969876227838769135638) (lf 15839396016) (lf 15839396016))) (node (node (lf 1138699) (lf 126450682626059) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 119852807929896) (lf 3288719403) (lf 3288719403)) (node (lf 14027448521) (lf 6272640657369000624136) (lf 14027448521) (lf 14027448521)) (node (lf 2089087) (lf 792724800862027814) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 126450683002891) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 8043735279319965663286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278219) (lf 7231790286609372577804) (lf 51133398278219) (lf 51133398278219)) (lf 3260711)) (node (node (lf 1286173) (lf 954868679756480536) (lf 1286173) (lf 1286173)) (node (lf 5570601027) (lf 1117009263874195540) (lf 5570601027) (lf 5570601027)) (node (lf 195720049868836) (lf 828753600833699860) (lf 195720049868836) (lf 195720049868836)) (lf 3277139))) (node (node (node (lf 1335443) (lf 94560952975371) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 1144000075715493916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7969930299079227113608) (lf 7231754255613330292744) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2023651) (lf 7674611231267590848538) (lf 2023651) (lf 2023651))) (node (node (lf 702640716170477700) (lf 94567328989228) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452267) (lf 7822239236948668891180) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 8191120055436793167880) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 972868785957175334) (lf 3252619) (lf 3252619))) (node (node (lf 1946361877) (lf 1117019159478976519) (lf 1946361877) (lf 1946361877)) (node (lf 12819259563) (lf 900825484362317888) (lf 12819259563) (lf 12819259563)) (node (lf 990912328639266970) (lf 7969669056758351577100) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522861)) (node (node (lf 8117414155484147122316) (lf 116555346771992) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4899512387) (lf 126450951569494) (lf 4899512387) (lf 4899512387)) (node (lf 135805726941351) (lf 999900282278887444) (lf 135805726941351) (lf 135805726941351)) (lf 3473755))) (node (node (node (lf 10000343173) (lf 136348770959384) (lf 10000343173) (lf 10000343173)) (node (lf 10920940892388331913224) (lf 981879282806915112) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5033730061) (lf 666607518621007880) (lf 5033730061) (lf 5033730061)) (node (lf 8523800631) (lf 7969786163542802956324) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302673) (lf 954868679756480523) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 9371846803936382615596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002018649834406084) (lf 1071957875511640072) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293453) (lf 104465953521726) (lf 3293453) (lf 3293453))) (node (node (lf 47830836387863) (lf 981870486713761816) (lf 47830836387863) (lf 47830836387863)) (node (lf 69823350956087) (lf 8486484164185122619456) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909938767) (lf 7453250294686092181516) (lf 52232909938767) (lf 52232909938767)) (lf 3244351)) (node (node (lf 14966579351) (lf 1144050653250650136) (lf 14966579351) (lf 14966579351)) (node (lf 47833655337027) (lf 1103489669972656136) (lf 47833655337027) (lf 47833655337027)) (node (lf 7047028777) (lf 972858890352525332) (lf 7047028777) (lf 7047028777)) (lf 3359083))) (node (node (node (lf 1630343) (lf 1116978478823964700) (lf 1630343) (lf 1630343)) (node (lf 1351106279510409228) (lf 981890277923356712) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989319) (lf 6272586614173472079880) (lf 6375989319) (lf 6375989319)) (node (lf 136905708437720) (lf 8191237164420267802660) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5435957261) (lf 1117002667811340360) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578662) (lf 9150620983040286703660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603545) (lf 7674755336560062316552) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326231) (lf 7969885260326791331908) (lf 3326231) (lf 3326231))) (node (node (lf 1261056275853262868) (lf 900814488306286616) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 140200551833759) (lf 109958277021768) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827033) (lf 6124994653782087483412) (lf 1827033) (lf 1827033)) (lf 3408201)) (node (node (lf 11476967587) (lf 774704904928591900) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 101166076616740) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718439) (lf 7969741119849947774998) (lf 17114718439) (lf 17114718439)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 11544076420) (lf 9150485866255372320796) (lf 11544076420) (lf 11544076420)) (node (lf 99135754527523827993837576) (lf 134703328591940) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 974899) (lf 7969930271034297679894) (lf 974899) (lf 974899))) (node (node (lf 614411) (lf 136348770959400) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 139646433148968) (lf 3154468903) (lf 3154468903)) (node (lf 1712273) (lf 7231871349203642138632) (lf 1712273) (lf 1712273)) (node (lf 14093884496544902398014) (lf 909828290939273254) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403094675) (lf 136347495612427) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 9371900852629469298742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 7969660049559096819724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3408169)) (node (node (lf 1279072873654468620) (lf 105560230330392) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97322144410151951708749891) (lf 9150566961834990714964) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892455) (lf 747678908983590932) (lf 1892455) (lf 1892455)) (lf 3473749))) (node (node (node (lf 1089541) (lf 109960223064088) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 9371927859933582409756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 8190984947447971807240) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 828753601907441700) (lf 1859763) (lf 1859763))) (node (node (lf 139275) (lf 864791193341919286) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 819749697295401004) (lf 1450033) (lf 1450033)) (node (lf 51133264076869) (lf 7674638242969750470664) (lf 51133264076869) (lf 51133264076869)) (node (lf 3350935) (lf 909828291207708714) (lf 3350935) (lf 3350935))) (node (node (lf 5704491029) (lf 136347495776267) (lf 5704491029) (lf 5704491029)) (node (lf 104466222563498) (lf 9371846814931498893376) (lf 104466222563498) (lf 104466222563498)) (node (lf 761947) (lf 7305604284502109274124) (lf 761947) (lf 761947)) (lf 3260721)) (node (node (lf 6375596059) (lf 126450683002904) (lf 6375596059) (lf 6375596059)) (node (lf 5704851525) (lf 139646433312854) (lf 5704851525) (lf 5704851525)) (node (lf 1108016365720846502) (lf 7453367392674450538516) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 774704900767711243) (lf 11074117765) (lf 11074117765)) (node (lf 10994736874783047434250) (lf 1144008871808172072) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1495245659191197764) (lf 6272568599774962565128) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 17114800375) (lf 891813892295540772) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433739) (lf 105560230330379) (lf 1433739) (lf 1433739)) (node (lf 417811) (lf 954857686116761644) (lf 417811) (lf 417811)) (node (lf 9003002018649834291348) (lf 7305793433487435923464) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244303) (lf 972885284000301124) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279848181766) (lf 1144000075715018776) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11732696719620923834398) (lf 9150620994035402981440) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 12913148743045081579550) (lf 792710507210866700) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3375425)) (node (node (lf 1286289) (lf 900805692213231644) (lf 1286289) (lf 1286289)) (node (lf 98531217821732469624815622) (lf 134699302060040) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13355992209000575549482) (lf 6125057705276382412822) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3506539))) (node (node (node (lf 40133852274697) (lf 100064618266664) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915728511141) (lf 109956934729768) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448519) (lf 8191047997842755108872) (lf 14027448519) (lf 14027448519)) (node (lf 1040507) (lf 7674737337554715590692) (lf 1040507) (lf 1040507))) (node (node (lf 9731940489) (lf 116554004594699) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 9372062976718496792620) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 8191327221019652587528) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195163) (lf 8191291225207982391364) (lf 3195163) (lf 3195163))) (node (node (lf 10404098780955983101962) (lf 1035922479140667416) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 21475369022) (lf 981894677043822664) (lf 21475369022) (lf 21475369022)) (node (lf 1810641) (lf 6125057704176870785044) (lf 1810641) (lf 1810641)) (lf 3260747)) (node (node (lf 15235080355) (lf 7822239228152575868956) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 134702926594110) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114718383) (lf 855785094336987158) (lf 17114718383) (lf 17114718383)) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 303139) (lf 7379562406379015110684) (lf 303139) (lf 303139)) (node (lf 48933703852101) (lf 134704134553680) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960177) (lf 101165136936982) (lf 16040960177) (lf 16040960177))) (node (node (lf 79791760605869319544422404) (lf 109960491499560) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6936768500368374268044) (lf 1144024264971190312) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714443) (lf 7231862342004387381256) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 7969930278730879074340) (lf 2007277) (lf 2007277))) (node (node (lf 11879456905) (lf 1117009264881107028) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669479) (lf 7822320307239519846454) (lf 135802102669479) (lf 135802102669479)) (node (lf 103972048106303450790821912) (lf 5682263784414951669772) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3375389) (lf 936857581124190278) (lf 3375389) (lf 3375389))) (node (node (lf 10671595675) (lf 954863182198259736) (lf 10671595675) (lf 10671595675)) (node (lf 12953575601) (lf 9371981927318366765128) (lf 12953575601) (lf 12953575601)) (node (lf 876643) (lf 7231862348601457147924) (lf 876643) (lf 876643)) (lf 3440973))) (node (node (node (lf 1138823) (lf 9060401163) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 954848890023739420) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614601) (lf 5460866824533992112136) (lf 114912455614601) (lf 114912455614601)) (node (lf 811059) (lf 7231862351899992031258) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 900814492802809900) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 126450951569448) (lf 7449600047) (lf 7449600047)) (node (lf 102157552558725185994768402) (lf 8191102041038283653128) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140204243271902) (lf 1071957877524906022) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14161207443) (lf 1035947767908483083) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 1144014369366655030) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 6124994649384040972300) (lf 122610245066955) (lf 122610245066955)) (lf 3309867)) (node (node (lf 14832345243) (lf 1035937872303685656) (lf 14832345243) (lf 14832345243)) (node (lf 13624729795) (lf 1117009263874359380) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 792714905257377812) (lf 61029808136231) (lf 61029808136231)) (lf 3424599))) (node (node (node (lf 1409392645) (lf 9328836632) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128487) (lf 1144000075715657756) (lf 57727649128487) (lf 57727649128487)) (node (lf 119860593516682) (lf 828743704423596040) (lf 119860593516682) (lf 119860593516682)) (node (lf 2023543) (lf 828755800930730020) (lf 2023543) (lf 2023543))) (node (node (lf 385031) (lf 981884780365135883) (lf 385031) (lf 385031)) (node (lf 11215841098488869093392) (lf 864785692227010604) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544200349672429731860) (lf 882806691161735176) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3211529) (lf 972878686393663536) (lf 3211529) (lf 3211529))) (node (node (lf 85771907383428) (lf 85764591550488) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581245) (lf 9150539929242110165056) (lf 1581245) (lf 1581245)) (node (lf 1810651) (lf 7231862344203410636812) (lf 1810651) (lf 1810651)) (lf 3424565)) (node (node (lf 1302679) (lf 119853881704472) (lf 1302679) (lf 1302679)) (node (lf 116561655931074) (lf 1144034160576118874) (lf 116561655931074) (lf 116561655931074)) (node (lf 8121032807) (lf 7674737328758622568468) (lf 8121032807) (lf 8121032807)) (lf 3424613))) (node (node (node (lf 73735) (lf 954848888546885643) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 1035927976698888232) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 7453160220494521352200) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 101166076461092) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433759) (lf 954873077803057163) (lf 1433759) (lf 1433759)) (node (lf 1466515) (lf 94565114232876) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 882780300735184904) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 936859785516154954) (lf 3195157) (lf 3195157))) (node (node (lf 100065692762246) (lf 116553870016536) (lf 100065692762246) (lf 100065692762246)) (node (lf 140200686117047) (lf 8043735289215570313288) (lf 140200686117047) (lf 140200686117047)) (node (lf 14967070879) (lf 7453367388276404027404) (lf 14967070879) (lf 14967070879)) (lf 3359043)) (node (node (lf 2617548835) (lf 85769020833820) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 1103472078591655956) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 69826438324327) (lf 7231862349700968775702) (lf 69826438324327) (lf 69826438324327)) (lf 3309935)))) (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 368677) (lf 8486367050803601473564) (lf 368677) (lf 368677)) (node (lf 48933166948361) (lf 122058139721822) (lf 48933166948361) (lf 48933166948361)) (node (lf 15973843120) (lf 855766399552307222) (lf 15973843120) (lf 15973843120))) (node (node (lf 900799099506311300) (lf 119852807553035) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 116555346772008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297862) (lf 7969732104954111623176) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941693) (lf 828759099599880230) (lf 1941693) (lf 1941693))) (node (node (lf 14027202705) (lf 119852807929863) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 9150485880549023481910) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885001) (lf 6493920523659648335884) (lf 16711885001) (lf 16711885001)) (node (lf 3162407) (lf 7969930299621600002122) (lf 3162407) (lf 3162407))) (node (node (lf 14698143899) (lf 100062672109592) (lf 14698143899) (lf 14698143899)) (node (lf 1597507) (lf 981901273039814740) (lf 1597507) (lf 1597507)) (node (lf 126459072495778) (lf 8191093040436098662420) (lf 126459072495778) (lf 126459072495778)) (lf 3178833))) (node (node (node (lf 1204363) (lf 85763786211339) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1035913683047989276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502109321) (lf 6272523563778688778248) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007267) (lf 6494019610548032061466) (lf 2007267) (lf 2007267))) (node (node (lf 95118293082253) (lf 1035922479140667403) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 139646433312808) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 828755799051681800) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 7969885243834116915238) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 1144034160575987723) (lf 1220629) (lf 1220629)) (node (lf 12819341483) (lf 9150620988537844842550) (lf 12819341483) (lf 12819341483)) (node (lf 999920078253867210) (lf 7231799293808627335180) (lf 999920078253867210) (lf 999920078253867210)) (lf 3440941)) (node (node (lf 14832345237) (lf 116554004594712) (lf 14832345237) (lf 14832345237)) (node (lf 15235375299) (lf 119853881704534) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 909828289731313684) (lf 131407143526567) (lf 131407143526567)) (lf 3359067))) (node (node (node (lf 4630683653) (lf 126453166161944) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 900814488306286632) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241787979) (lf 7674512142180183867400) (lf 6241787979) (lf 6241787979)) (node (lf 8121147447) (lf 828759099465662500) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 1116992772475125814) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460909) (lf 8486403088396713525292) (lf 12953460909) (lf 12953460909)) (node (lf 119311307530389) (lf 972878683709308936) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326217) (lf 891817192172601406) (lf 3326217) (lf 3326217))) (node (node (lf 116558702747780) (lf 900805692213133336) (lf 116558702747780) (lf 116558702747780)) (node (lf 12684992669) (lf 105560230510656) (lf 12684992669) (lf 12684992669)) (node (lf 1810589) (lf 828753600296828940) (lf 1810589) (lf 1810589)) (lf 3359031)) (node (node (lf 12819095707) (lf 1144040757645852696) (lf 12819095707) (lf 12819095707)) (node (lf 116561454579844) (lf 1144050653250650218) (lf 116561454579844) (lf 116561454579844)) (node (lf 57731273269289) (lf 7674755343157132083220) (lf 57731273269289) (lf 57731273269289)) (lf 3359079))) (node (node (node (lf 1122439) (lf 1035913683047514123) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 900825483422728232) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 675614717875765256) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161176) (lf 7305793448880598712356) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187857) (lf 981894675969933323) (lf 1187857) (lf 1187857)) (node (lf 20669825044) (lf 981879283881033772) (lf 20669825044) (lf 20669825044)) (node (lf 1777753) (lf 8191246156226359771144) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 118759604682840) (lf 3227927) (lf 3227927))) (node (node (lf 48929945346069) (lf 7113867288) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114325167) (lf 9371900862525073948744) (lf 17114325167) (lf 17114325167)) (node (lf 1144036915530023070) (lf 8781559983183671934988) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3260743)) (node (node (lf 3422871587) (lf 7822194192156302082076) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 101165137092630) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503584176538449985582) (lf 7010510428015306260502) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 900805693153017884) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874249) (lf 1103490773510832196) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007735) (lf 7969885235038023893014) (lf 1007735) (lf 1007735))) (node (node (lf 106507) (lf 126453166161960) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 126450683002920) (lf 3288719399) (lf 3288719399)) (node (lf 1712335) (lf 6494001586253917896712) (lf 1712335) (lf 1712335)) (node (lf 69826438225983) (lf 855785095410728998) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5570207763) (lf 126453166162006) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 8486457137089800208438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 7305577262904345001996) (lf 52232909840411) (lf 52232909840411)) (lf 3309863)) (node (node (lf 15944730714125) (lf 105558888153112) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 1144030862041071700) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648525766692) (lf 7231871355800711905300) (lf 1603338648525766692) (lf 1603338648525766692)) (lf 3375445))) (node (node (node (lf 1597587) (lf 94567328481304) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 8486484144393913319452) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 7305541231908302716936) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023635) (lf 972878684917268506) (lf 2023635) (lf 2023635))) (node (node (lf 774698310208405636) (lf 1116987274648551468) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226791) (lf 819749695953223724) (lf 12819226791) (lf 12819226791)) (node (lf 48933972369429) (lf 828759097586614280) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260675) (lf 828759099868315690) (lf 3260675) (lf 3260675))) (node (node (lf 46731190542357) (lf 1117019159478976523) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819259547) (lf 8486403099391829803072) (lf 12819259547) (lf 12819259547)) (node (lf 999919527894007962) (lf 6125012663782550487052) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178801)) (node (node (lf 1302559) (lf 1117009263874179096) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 1117019159478976598) (lf 565315) (lf 565315)) (node (lf 131407143297191) (lf 101165002719252) (lf 131407143297191) (lf 131407143297191)) (lf 3490139))) (node (node (node (lf 11074084997) (lf 139647037456408) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 1035922479140667432) (lf 1400875) (lf 1400875)) (node (lf 6241787973) (lf 5682272789415183171592) (lf 6241787973) (lf 6241787973)) (node (lf 7986798679) (lf 792723701350400036) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433745) (lf 105562445103168) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 954857684774584364) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 7231979435594699227144) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326221) (lf 891820490707484740) (lf 3326221) (lf 3326221))) (node (node (lf 47832447000599) (lf 1035913683047514136) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823350956079) (lf 981890278997311552) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451415) (lf 765688909446594572) (lf 69825364451415) (lf 69825364451415)) (lf 3277119)) (node (node (lf 14966841503) (lf 774704900767809564) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 1103490769484300296) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500509225) (lf 999880488116797460) (lf 66527500509225) (lf 66527500509225)) (lf 3391851))) (node (node (node (lf 1122313) (lf 1144000075715018763) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 1035933474257109032) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 6493947543058389352456) (lf 7449731143) (lf 7449731143)) (node (lf 136905708437688) (lf 882795693897973796) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3288473609) (lf 1117002668079775816) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 9371981911925203976236) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882121) (lf 8191264170624869285896) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408153) (lf 8191246189211708604484) (lf 3408153) (lf 3408153))) (node (node (lf 10330573011789929414664) (lf 954857684640038936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9371810785588483047582) (lf 1117002666804428872) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1827025) (lf 828744804740546580) (lf 1827025) (lf 1827025)) (lf 3490121)) (node (node (lf 12013838499) (lf 9150359765465805717532) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 1103489671851704356) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911055) (lf 747680008495218710) (lf 16040911055) (lf 16040911055)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 9371846795140289593372) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 1103496271203270726) (lf 114912455614661) (lf 114912455614661)) (node (lf 1007715) (lf 936831192845123606) (lf 1007715) (lf 1007715))) (node (node (lf 1155211) (lf 139647037456424) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 1035947767908483112) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 7305658325498614562824) (lf 1728595) (lf 1728595)) (node (lf 140204310388959) (lf 936849888703545382) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12013707411) (lf 136348770959446) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 981884780365398070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584816600607743361050) (lf 8191020978444014092300) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3457321)) (node (node (lf 10478164980977407000588) (lf 1116998268757737496) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13356277955) (lf 9371927890719907987540) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 6494019607249497178132) (lf 61029942616135) (lf 61029942616135)) (lf 3490133))) (node (node (node (lf 872488965) (lf 116557292929048) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 1035913683316555804) (lf 26940786663461) (lf 26940786663461)) (node (lf 7181393995) (lf 5534689829625983565832) (lf 7181393995) (lf 7181393995)) (node (lf 1728691) (lf 7231871364596804927524) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 900819990092513334) (lf 253969) (lf 253969)) (node (lf 35737416605737) (lf 9150404810258172526636) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133264076821) (lf 7969786148149640167432) (lf 51133264076821) (lf 51133264076821)) (node (lf 3449251) (lf 972878685991010346) (lf 3449251) (lf 3449251))) (node (node (lf 5704425477) (lf 136348770959466) (lf 5704425477) (lf 5704425477)) (node (lf 104466222563482) (lf 954868679890862144) (lf 104466222563482) (lf 104466222563482)) (node (lf 6241869853) (lf 7453178237092054122508) (lf 6241869853) (lf 6241869853)) (lf 3309873)) (node (node (lf 4228112407) (lf 7114244120) (lf 4228112407) (lf 4228112407)) (node (lf 696389) (lf 1035947768177016922) (lf 696389) (lf 696389)) (node (lf 1071983720075411622) (lf 7674728321559367811092) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342687))) (node (node (node (lf 13221601413) (lf 819740897712504843) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 900819985864507432) (lf 11745468587) (lf 11745468587)) (node (lf 1495245659191197708) (lf 6493929528659879837704) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 16712130791) (lf 909828290805055524) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 1116998268757737483) (lf 1695883) (lf 1695883)) (node (lf 1499315) (lf 9150539918246993887276) (lf 1499315) (lf 1499315)) (node (lf 48934106587207) (lf 7453367386077380771848) (lf 48934106587207) (lf 48934106587207)) (node (lf 3260687) (lf 107764488405060) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546408279781031942) (lf 94560953106456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96114251527134608588390430) (lf 1116998268758081600) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12913288357382577569822) (lf 882806691430170636) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3408193)) (node (node (lf 1581213) (lf 954848888546983964) (lf 1581213) (lf 1581213)) (node (lf 98531217821735768226848774) (lf 1103463281961631756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355992209000575352874) (lf 6272631657866327261206) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3539307))) (node (node (node (lf 40134926082057) (lf 100059182333963) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390243469) (lf 981894675969933352) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 6125057697579801018376) (lf 14966989007) (lf 14966989007)) (node (lf 1007723) (lf 7969885242734605287460) (lf 1007723) (lf 1007723))) (node (node (lf 1187981) (lf 981901273039798283) (lf 1187981) (lf 1187981)) (node (lf 101717107957911) (lf 7822284278442500816950) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972287513) (lf 972852293282758664) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244315) (lf 936856481612562500) (lf 3244315) (lf 3244315))) (node (node (lf 85232590831888008332066826) (lf 94565113888792) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 9150566955237920948296) (lf 175926223028272) (lf 175926223028272)) (node (lf 1777873) (lf 6272631656766815633428) (lf 1777873) (lf 1777873)) (lf 3293515)) (node (node (lf 12013887651) (lf 819740899860201500) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 134703329247300) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773452495) (lf 891813891356016662) (lf 140203773452495) (lf 140203773452495)) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 3020234789) (lf 7822284264148849655836) (lf 3020234789) (lf 3020234789)) (node (lf 57729796874309) (lf 134704671424600) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040730801) (lf 1071957876451164182) (lf 16040730801) (lf 16040730801))) (node (node (lf 79791760605869320014209030) (lf 116557292929064) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8707709976289488486564) (lf 116554004594728) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972615) (lf 7305649318299359805448) (lf 14966972615) (lf 14966972615)) (node (lf 2007261) (lf 936838889426518052) (lf 2007261) (lf 2007261))) (node (node (lf 14026940553) (lf 1117009263874179083) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669463) (lf 900819986804178998) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564368585) (lf 6051198665889813790732) (lf 14564368585) (lf 14564368585)) (node (lf 3440925) (lf 8191327255104513048646) (lf 3440925) (lf 3440925))) (node (node (lf 10537361555) (lf 100061329932312) (lf 10537361555) (lf 10537361555)) (node (lf 106115557171377) (lf 1117002666804592712) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181492323) (lf 7305649324896429572116) (lf 7181492323) (lf 7181492323)) (lf 3457357))) (node (node (node (lf 1204359) (lf 126452897726475) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 9150539909450900865052) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502125705) (lf 5534653800828964536328) (lf 119310502125705) (lf 119310502125705)) (node (lf 679987) (lf 7453223280784909303834) (lf 679987) (lf 679987))) (node (node (lf 24740957921293) (lf 954857684640038923) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702699) (lf 1117019159478976552) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 747672311913824264) (lf 14698586323) (lf 14698586323)) (node (lf 140204243271870) (lf 7305793449980110340134) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12013756563) (lf 119853881704459) (lf 12013756563) (lf 12013756563)) (node (lf 16644513974) (lf 8486484158687564480566) (lf 16644513974) (lf 16644513974)) (node (lf 122610245066907) (lf 6272568601973985820684) (lf 122610245066907) (lf 122610245066907)) (lf 3326251)) (node (node (lf 86322065875085) (lf 109958276907032) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 1144030862041235540) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 855785094202769428) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178841))) (node (node (node (lf 2483134469) (lf 119852807421959) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 9372062967922403770396) (lf 57727112241161) (lf 57727112241161)) (node (lf 119860392116362) (lf 7231790284410349322248) (lf 119860392116362) (lf 119860392116362)) (node (lf 8523817079) (lf 7231889378995314442276) (lf 8523817079) (lf 8523817079))) (node (node (lf 385055) (lf 1035927979182309430) (lf 385055) (lf 385055)) (node (lf 11215908654132681310224) (lf 7822320301741961707564) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12544182333624451366932) (lf 891813890416492552) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227913) (lf 101166881767472) (lf 3227913) (lf 3227913))) (node (node (lf 116558702747794) (lf 774704900767711256) (lf 116558702747794) (lf 116558702747794)) (node (lf 1548461) (lf 9371900858127027437632) (lf 1548461) (lf 1548461)) (node (lf 14832853205) (lf 7453223273088327909388) (lf 14832853205) (lf 14832853205)) (lf 3473717)) (node (node (lf 1564831) (lf 1117012562409111576) (lf 1564831) (lf 1564831)) (node (lf 954873085387358340) (lf 9372063002007264231514) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274569) (lf 7969885233938512265236) (lf 7047274569) (lf 7047274569)) (lf 3457381))) (node (node (node (lf 188423) (lf 85767678558219) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 100062672109608) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 7674521149379438624776) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 1071957877390688292) (lf 2039929) (lf 2039929))) (node (node (lf 1695903) (lf 954873081494143048) (lf 1695903) (lf 1695903)) (node (lf 20669939748) (lf 1116987273641639980) (lf 20669939748) (lf 20669939748)) (node (lf 65426780905495) (lf 7453376393276635529224) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277077) (lf 972888582535184458) (lf 3277077) (lf 3277077))) (node (node (lf 100066162565254) (lf 5771690008) (lf 100066162565254) (lf 100066162565254)) (node (lf 12819292335) (lf 8486457146985404858440) (lf 12819292335) (lf 12819292335)) (node (lf 17114587343) (lf 7674755338759085572108) (lf 17114587343) (lf 17114587343)) (lf 3162439)) (node (node (lf 2885984291) (lf 1116978477548240924) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 134702523645972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324303) (lf 7969732112650693017622) (lf 69826438324303) (lf 69826438324303)) (lf 3342703)))) (node (node (node (node (lf 286731) (lf 3473789) (lf 286731) (lf 286731)) (node (lf 303109) (lf 9150449837458353291292) (lf 303109) (lf 303109)) (node (lf 57729259970569) (lf 16443179112) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857723101360) (lf 7453367393773962166294) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 109960827576454) (lf 119856096297000) (lf 109960827576454) (lf 109960827576454)) (node (lf 8707709976289488437388) (lf 1117009263874179112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 8191093033839028895752) (lf 1712209) (lf 1712209)) (node (lf 1810621) (lf 7305703377987562766374) (lf 1810621) (lf 1810621))) (node (node (lf 1204243) (lf 119856096297046) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 9371846809433940754486) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354006204616) (lf 828743704692031500) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211559) (lf 972891875701358672) (lf 3211559) (lf 3211559))) (node (node (lf 14698111123) (lf 1116992771199516696) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 1035944469373567060) (lf 4765294659) (lf 4765294659)) (node (lf 7046996005) (lf 738671709728833556) (lf 7046996005) (lf 7046996005)) (lf 3244369))) (node (node (node (lf 1335435) (lf 9060024344) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 85769021210652) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311039013001) (lf 6493884492663606050824) (lf 119311039013001) (lf 119311039013001)) (node (lf 2007251) (lf 7231889373497756303386) (lf 2007251) (lf 2007251))) (node (node (lf 95118293049477) (lf 1035922481624170540) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 1144050653250650152) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 7305676339897124077576) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 891803992664358950) (lf 3195139) (lf 3195139))) (node (node (lf 1946329107) (lf 126450951569419) (lf 1946329107) (lf 1946329107)) (node (lf 12819341467) (lf 1116992771199942710) (lf 12819341467) (lf 12819341467)) (node (lf 999920078253867162) (lf 7453160222693544607756) (lf 999920078253867162) (lf 999920078253867162)) (lf 3457325)) (node (node (lf 12684861581) (lf 981901273039798296) (lf 12684861581) (lf 12684861581)) (node (lf 1613893) (lf 1117012562409111638) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 936849887495585812) (lf 127008828350631) (lf 127008828350631)) (lf 3391835))) (node (node (node (lf 4630814725) (lf 7113736203) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128457) (lf 954857684640038952) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436432397) (lf 7969660047360073564168) (lf 5436432397) (lf 5436432397)) (node (lf 8523800679) (lf 7453277329477995986980) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 1144014369970962486) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 900814490588217388) (lf 11879686289) (lf 11879686289)) (node (lf 117112149942421) (lf 999900281473581064) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 936853188446388286) (lf 3195149) (lf 3195149))) (node (node (lf 1237015) (lf 954848888546885656) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1116998268757917760) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 7453232280287582666764) (lf 14832803997) (lf 14832803997)) (lf 3408183)) (node (node (lf 14966579355) (lf 136347495776280) (lf 14966579355) (lf 14966579355)) (node (lf 116561655931012) (lf 134700107522068) (lf 116561655931012) (lf 116561655931012)) (node (lf 8121032777) (lf 7969930269934786052116) (lf 8121032777) (lf 8121032777)) (lf 3424615))) (node (node (node (lf 1237127) (lf 85769020735499) (lf 1237127) (lf 1237127)) (node (lf 1351106279510458404) (lf 954868679756480552) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 8781325793804024987656) (lf 6375989323) (lf 6375989323)) (node (lf 206716307046488) (lf 7453367401470543560740) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1140957193) (lf 1035937874518523976) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 9150566939844758159404) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 891787499989942280) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277079) (lf 1071975470918910040) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346057) (lf 136347495235608) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325151) (lf 981894675970048072) (lf 17114325151) (lf 17114325151)) (node (lf 1827037) (lf 936825695286984716) (lf 1827037) (lf 1827037)) (lf 3293511)) (node (node (lf 6644097059) (lf 8043555121041219354652) (lf 6644097059) (lf 6644097059)) (node (lf 1646665) (lf 134702523695130) (lf 1646665) (lf 1646665)) (node (lf 13503584176538181550126) (lf 7231871356900223533078) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 11074289796) (lf 8486403079600620503068) (lf 11074289796) (lf 11074289796)) (node (lf 57730333745161) (lf 1103496271069052996) (lf 57730333745161) (lf 57730333745161)) (node (lf 974947) (lf 7674755344256643710998) (lf 974947) (lf 974947))) (node (node (lf 221195) (lf 136348502523944) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 7114244136) (lf 4228259887) (lf 4228259887)) (node (lf 1712329) (lf 828753600028393480) (lf 1712329) (lf 1712329)) (node (lf 14093884496544902529118) (lf 882806693175001126) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812127763) (lf 7114244107) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 954863183674900534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961290) (lf 7453151215494289850380) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326247)) (node (node (lf 1279038238836817932) (lf 981890277923356696) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6644359235) (lf 8486484175180238897236) (lf 6644359235) (lf 6644359235)) (node (lf 195719646969892) (lf 7674593213570546450452) (lf 195719646969892) (lf 195719646969892)) (lf 3391829))) (node (node (node (lf 1597603) (lf 100064618266648) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 981870487788011548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972891882211819656) (lf 7453115184498247565320) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2023603) (lf 8191210137324945391642) (lf 2023603) (lf 2023603))) (node (node (lf 774704907479523466) (lf 1116987273641295883) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040452263) (lf 8043600165833586163756) (lf 16040452263) (lf 16040452263)) (node (lf 51132995625029) (lf 7305703361494888349704) (lf 51132995625029) (lf 51132995625029)) (node (lf 3293443) (lf 7453277332776530870314) (lf 3293443) (lf 3293443))) (node (node (lf 1677893637) (lf 1117019160754192486) (lf 1677893637) (lf 1677893637)) (node (lf 12819194011) (lf 900825485704495168) (lf 12819194011) (lf 12819194011)) (node (lf 1810525) (lf 6272586616372495335436) (lf 1810525) (lf 1810525)) (lf 3211569)) (node (node (lf 2080595991) (lf 1144030862041055256) (lf 2080595991) (lf 2080595991)) (node (lf 5704851525) (lf 1144040757645852758) (lf 5704851525) (lf 5704851525)) (node (lf 135805189808295) (lf 7969849205141493235732) (lf 135805189808295) (lf 135805189808295)) (lf 3211615))) (node (node (node (lf 13221568645) (lf 85771235426332) (lf 13221568645) (lf 13221568645)) (node (lf 10994466657705893576714) (lf 94565113888808) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436383245) (lf 6051207670890045292552) (lf 5436383245) (lf 5436383245)) (node (lf 7986798647) (lf 855785095276511268) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 981890277923356683) (lf 1695889) (lf 1695889)) (node (lf 450611) (lf 8043735273822407524396) (lf 450611) (lf 450611)) (node (lf 9002984002601856041108) (lf 7305766411889671651336) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162383) (lf 909834889216999492) (lf 3162383) (lf 3162383))) (node (node (lf 84022336846697872777953286) (lf 85769020735512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956063) (lf 9150566950839874437184) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364451407) (lf 828759097855049740) (lf 69825364451407) (lf 69825364451407)) (lf 3309887)) (node (node (lf 1302685) (lf 819740897712603164) (lf 1302685) (lf 1302685)) (node (lf 98530627489893313900199942) (lf 1103496267042521096) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076604459) (lf 7010456384819777716246) (lf 61030076604459) (lf 61030076604459)) (lf 3441003))) (node (node (node (lf 40133852209157) (lf 94560953106443) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292621) (lf 105560230330408) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 7453178234893030866952) (lf 7449862223) (lf 7449862223)) (node (lf 1121531563521802424) (lf 8781532974780047196196) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5435957257) (lf 1144024265575612488) (lf 5435957257) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 1116987273641803820) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106505241) (lf 7969930263337716285448) (lf 48934106505241) (lf 48934106505241)) (node (lf 3490073) (lf 891820485338775620) (lf 3490073) (lf 3490073))) (node (node (lf 1261056275853246472) (lf 94563771711512) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1581121) (lf 1144024264971305032) (lf 1581121) (lf 1581121)) (node (lf 14832836817) (lf 7969669061156398088212) (lf 14832836817) (lf 14832836817)) (lf 3195211)) (node (node (lf 11476983971) (lf 9371720694350722990108) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 134702523793446) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911023) (lf 6494019608349008805910) (lf 16040911023) (lf 16040911023)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 954848888681562140) (lf 56627600613411) (lf 56627600613411)) (node (lf 119310502125765) (lf 1103500669249847366) (lf 119310502125765) (lf 119310502125765)) (node (lf 1007699) (lf 972859989864153110) (lf 1007699) (lf 1007699))) (node (node (lf 1269899) (lf 819749699509993516) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 119853881704488) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 7453232278088559411208) (lf 5839167571) (lf 5839167571)) (node (lf 140204310388927) (lf 972878685722574886) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161191059) (lf 139646433148935) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 1035927976699150390) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825607806998102042) (lf 666609717644263436) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162411)) (node (node (lf 1279072873654419468) (lf 954873077803057176) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 13624713411) (lf 1035944469642133588) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 828759098391920660) (lf 61029942616103) (lf 61029942616103)) (lf 3539285))) (node (node (node (lf 1409359877) (lf 116553869885451) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 9150620974244193681436) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 6051198663690790535176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108019663920054450) (lf 7305658340891777351716) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 647185) (lf 954863185621057590) (lf 647185) (lf 647185)) (node (lf 26941055115281) (lf 9371765739143089799212) (lf 26941055115281) (lf 26941055115281)) (node (lf 48933972254741) (lf 8191147077034557440008) (lf 48933972254741) (lf 48933972254741)) (node (lf 3514795) (lf 101166479114282) (lf 3514795) (lf 3514795))) (node (node (lf 83418980732527781374738436) (lf 1144050653854679160) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 104466222497946) (lf 8043735284817523802176) (lf 104466222497946) (lf 104466222497946)) (node (lf 761941) (lf 8781343810401557757964) (lf 761941) (lf 761941)) (lf 3326257)) (node (node (lf 6375596055) (lf 136347495612440) (lf 6375596055) (lf 6375596055)) (node (lf 5704818693) (lf 9150621008329054142554) (lf 5704818693) (lf 5704818693)) (node (lf 1108012517094375590) (lf 7969876226739257507860) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 864776894657298443) (lf 11074183301) (lf 11074183301)) (node (lf 11611234467) (lf 954863182198259752) (lf 11611234467) (lf 11611234467)) (node (lf 1495245658788495372) (lf 828744803935240200) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16712130743) (lf 936849888569327652) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302663) (lf 1116998270033264704) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 9371900847131911159852) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 7674728314962298044424) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293455) (lf 936857586492899398) (lf 3293455) (lf 3293455))) (node (node (lf 100615985488019) (lf 100059182333976) (lf 100615985488019) (lf 100615985488019)) (node (lf 11732696719070564040734) (lf 1144019866924957760) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 105785658223678075989245982) (lf 909828289194442764) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3440961)) (node (node (lf 1581201) (lf 85767678656540) (lf 1581201) (lf 1581201)) (node (lf 98531217821735768159698950) (lf 666609718919331852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355992207350703931434) (lf 6493992586751244533782) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3162479))) (node (node (node (lf 79790579942186610048679940) (lf 105562176487464) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304007577741) (lf 1035937872303685672) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 6272631650169745866760) (lf 16040730831) (lf 16040730831)) (node (lf 1007707) (lf 891802893152731172) (lf 1007707) (lf 1007707))) (node (node (lf 11879456909) (lf 1035944471588290644) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 864791189785149494) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865689) (lf 999873891047030792) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277083) (lf 972885278631592004) (lf 3277083) (lf 3277083))) (node (node (lf 10404368998033204142090) (lf 1116987273641295896) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 21475369008) (lf 9371927884122838220872) (lf 21475369008) (lf 21475369008)) (node (lf 122060556402896) (lf 6493992585651732906004) (lf 122060556402896) (lf 122060556402896)) (lf 3342667)) (node (node (lf 15235113123) (lf 819740901202378780) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 134703463465030) (lf 57730333745223) (lf 57730333745223)) (node (lf 140203773452463) (lf 936849887629803542) (lf 140203773452463) (lf 140203773452463)) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 3020234789) (lf 864776896133988380) (lf 3020234789) (lf 3020234789)) (node (lf 44535120437257) (lf 118759604838488) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906513073) (lf 7305766419586253045782) (lf 15906513073) (lf 15906513073))) (node (node (lf 79174032212100) (lf 116557561364520) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707655931444491223180) (lf 981901273039798312) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714439) (lf 7453223270889304653832) (lf 16040714439) (lf 16040714439)) (node (lf 2007229) (lf 972867686445547556) (lf 2007229) (lf 2007229))) (node (node (lf 1450129) (lf 1117009265149542484) (lf 1450129) (lf 1450129)) (node (lf 105015642841255) (lf 8043681236124437119030) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 6124985642184786214924) (lf 16711885013) (lf 16711885013)) (node (lf 3490077) (lf 972886378143219782) (lf 3490077) (lf 3490077))) (node (node (lf 120407060603027) (lf 981884780365135896) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526449) (lf 1144024264971468872) (lf 12953526449) (lf 12953526449)) (node (lf 15504007363) (lf 7674584206371291693076) (lf 15504007363) (lf 15504007363)) (lf 3490125))) (node (node (node (lf 1335431) (lf 136348502523915) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 9371900838335818137628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311039013061) (lf 5682227753418909384712) (lf 119311039013061) (lf 119311039013061)) (node (lf 13651140118577370775602) (lf 828753601236353050) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 3020136461) (lf 94563771711499) (lf 3020136461) (lf 3020136461)) (node (lf 11879702695) (lf 1144040757645852712) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 8781397851398063046664) (lf 14295916739) (lf 14295916739)) (node (lf 140204243140798) (lf 7674728331454972461094) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14161240211) (lf 1117012562409111563) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 981884781439172662) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 6493929530858903093260) (lf 122610245001371) (lf 122610245001371)) (lf 3375405)) (node (node (lf 10537312397) (lf 1117002666804314136) (lf 10537312397) (lf 10537312397)) (node (lf 15235342531) (lf 9372062998708729348180) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798886) (lf 882806691967041556) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277145))) (node (node (node (lf 4630618117) (lf 126452897726488) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 819749693805658152) (lf 26940786647049) (lf 26940786647049)) (node (lf 981897982089117834) (lf 7305577260705321746440) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147495) (lf 7453250307880231714852) (lf 8121147495) (lf 8121147495))) (node (node (lf 647199) (lf 1116992772206690358) (lf 647199) (lf 647199)) (node (lf 11879702701) (lf 900814489246040108) (lf 11879702701) (lf 11879702701)) (node (lf 12544200348022960848916) (lf 909828288926007304) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3260681) (lf 891809490222497840) (lf 3260681) (lf 3260681))) (node (node (lf 116558232961156) (lf 819740897712504856) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548445) (lf 981890277923536960) (lf 1548445) (lf 1548445)) (node (lf 14832853149) (lf 7969732107153134878732) (lf 14832853149) (lf 14832853149)) (lf 3506485)) (node (node (lf 1826975) (lf 1144034160575987736) (lf 1826975) (lf 1826975)) (node (lf 109964384813188) (lf 1117019159479009382) (lf 109964384813188) (lf 109964384813188)) (node (lf 7047274537) (lf 8191246162823429537812) (lf 7047274537) (lf 7047274537)) (lf 3506533))) (node (node (node (lf 319495) (lf 85771235803164) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 1116992771199516712) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 7969669054559328321544) (lf 6376005711) (lf 6376005711)) (node (lf 1693419988264484952) (lf 7305766427282834440228) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1695919) (lf 109960223178824) (lf 1695919) (lf 1695919)) (node (lf 20669939732) (lf 1144008871808516140) (lf 20669939732) (lf 20669939732)) (node (lf 103367511432038939215151174) (lf 7674737322161552801800) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 972891881070067792) (lf 3162391) (lf 3162391))) (node (node (lf 819742003734659206) (lf 119852807553048) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292319) (lf 954873079279550536) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 7969903243938975268876) (lf 17114587295) (lf 17114587295)) (lf 3211591)) (node (node (lf 6644080675) (lf 1144000075715117084) (lf 6644080675) (lf 6644080675)) (node (lf 1035937878814244998) (lf 1103486372243030036) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438324271) (lf 738672809240461334) (lf 69826438324271) (lf 69826438324271)) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (node (lf 94569074278532) (lf 9371810766343270563868) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333810761) (lf 134706147819630) (lf 57730333810761) (lf 57730333810761)) (node (lf 15973613744) (lf 7674728322658879438870) (lf 15973613744) (lf 15973613744))) (node (node (lf 109960827576452) (lf 126452897726504) (lf 109960827576452) (lf 109960827576452)) (node (lf 1433647) (lf 1144030862041055272) (lf 1433647) (lf 1433647)) (node (lf 1513254010252492816) (lf 738665112659066888) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 134156258083004) (lf 7969786164642314584102) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1543675923) (lf 126452897726550) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 954863182332723254) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 7010429357724455305228) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 999917871512141912) (lf 3227943) (lf 3227943))) (node (node (lf 8043492070650799079562) (lf 900825483422728216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 116555346788436) (lf 5033730115) (lf 5033730115)) (node (lf 195720049868868) (lf 6494001592850987663380) (lf 195720049868868) (lf 195720049868868)) (lf 3342673))) (node (node (node (lf 1597579) (lf 9328459800) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 1116978477548617756) (lf 127005875364007) (lf 127005875364007)) (node (lf 972891882211819716) (lf 7010393326728413020168) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2007219) (lf 7305676349792728727578) (lf 2007219) (lf 2007219))) (node (node (lf 6346382602072256233604) (lf 94565113888779) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 7379517379178834346028) (lf 12819226795) (lf 12819226795)) (node (lf 981901281160872082) (lf 7453250292487068925960) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227907) (lf 7969930279830390702118) (lf 3227907) (lf 3227907))) (node (node (lf 5704425491) (lf 126453166194790) (lf 5704425491) (lf 5704425491)) (node (lf 12685041819) (lf 7822320312737077985344) (lf 12685041819) (lf 12685041819)) (node (lf 999920078253801626) (lf 7674521151578461880332) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506477)) (node (node (lf 14832345229) (lf 1035944469373550616) (lf 14832345229) (lf 14832345229)) (node (lf 46734143692867) (lf 1144034160575987798) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805726941383) (lf 972878684514615316) (lf 135805726941383) (lf 135805726941383)) (lf 3440987))) (node (node (node (lf 9463472261) (lf 136348502523928) (lf 9463472261) (lf 9463472261)) (node (lf 10920940888539839889416) (lf 94563771711528) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 6241738821) (lf 8191020976244990836744) (lf 6241738821) (lf 6241738821)) (node (lf 8523800663) (lf 7674638258362913259556) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187975) (lf 900825487650652224) (lf 1187975) (lf 1187975)) (node (lf 12953460881) (lf 9150485875051465343020) (lf 12953460881) (lf 12953460881)) (node (lf 119311307415701) (lf 101164197412872) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 972881985465417790) (lf 3244301) (lf 3244301))) (node (node (lf 30238650343447) (lf 85767678558232) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356211743) (lf 1144019866924793920) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826911) (lf 828755799320117260) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 12819095703) (lf 139646433312792) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 134702523547656) (lf 1630279) (lf 1630279)) (node (lf 8121032745) (lf 936830093333495828) (lf 8121032745) (lf 8121032745)) (lf 3457383))) (node (node (node (lf 1368199) (lf 1116978477548142603) (lf 1368199) (lf 1368199)) (node (lf 1351104630041640972) (lf 105558888153128) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731147) (lf 6125012661583527231496) (lf 7449731147) (lf 7449731147)) (node (lf 136905775325369) (lf 7674728330355460833316) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473613) (lf 109958276907019) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 9371927868729675431980) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 8781541966586139164680) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293463) (lf 7674737355146901635140) (lf 3293463) (lf 3293463))) (node (node (lf 48929945329673) (lf 139646432772120) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200551833775) (lf 1035937872303800392) (lf 140200551833775) (lf 140200551833775)) (node (lf 14967054545) (lf 6051207677487115059220) (lf 14967054545) (lf 14967054545)) (lf 3342663)) (node (node (lf 11208532131) (lf 8486276978811053899804) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 134702523777060) (lf 44535120453701) (lf 44535120453701)) (node (lf 110621361574202983892762670) (lf 7674593214670058078230) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3506547)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 900805694495195164) (lf 94569074278532) (lf 94569074278532)) (node (lf 99135754527527676485877828) (lf 1103500669115629636) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 974931) (lf 7969903249436533407766) (lf 974931) (lf 974931))) (node (node (lf 352267) (lf 136347495235595) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 136347495612456) (lf 7449485359) (lf 7449485359)) (node (lf 14027399313) (lf 7010510420318724866056) (lf 14027399313) (lf 14027399313)) (node (lf 14093884496544902529086) (lf 891813892429758502) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10134659219) (lf 136348502523990) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 9150539923744552026166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961242) (lf 7674512144379207122956) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3375401)) (node (node (lf 1279072873654468628) (lf 1035933474257109016) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 6644392003) (lf 981901274113589332) (lf 6644392003) (lf 6644392003)) (node (lf 195720049623076) (lf 7969741118750436147220) (lf 195720049623076) (lf 195720049623076)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 105562444922904) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 9150566931048665137180) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972891882211803272) (lf 7674476113383164837896) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1859795) (lf 6494001601647080685604) (lf 1859795) (lf 1859795))) (node (node (lf 774704907278172292) (lf 1116987274916986924) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040583343) (lf 8486322023603420708908) (lf 16040583343) (lf 16040583343)) (node (lf 51132995624981) (lf 7453277314084833198088) (lf 51132995624981) (lf 51132995624981)) (node (lf 3318163) (lf 792726999885283370) (lf 3318163) (lf 3318163))) (node (node (lf 5704458261) (lf 1144040757645852683) (lf 5704458261) (lf 5704458261)) (node (lf 12013887643) (lf 9150485886046581620800) (lf 12013887643) (lf 12013887643)) (node (lf 6241869909) (lf 7231817308207136849932) (lf 6241869909) (lf 6241869909)) (lf 3244337)) (node (node (lf 4228112411) (lf 119852807929880) (lf 4228112411) (lf 4228112411)) (node (lf 598085) (lf 136347495776342) (lf 598085) (lf 598085)) (node (lf 1108016365720846534) (lf 7305793440084505690132) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3244383))) (node (node (node (lf 10000375941) (lf 774704900767711239) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1116987273641295912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241689613) (lf 6124994647185017716744) (lf 6241689613) (lf 6241689613)) (node (lf 7986667575) (lf 882806693040783396) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302667) (lf 105562176831552) (lf 1302667) (lf 1302667)) (node (lf 417827) (lf 8486457131592242069548) (lf 417827) (lf 417827)) (node (lf 9003002017000365523092) (lf 7453340364479616499720) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 936856486981271620) (lf 3211535) (lf 3211535))) (node (node (lf 84023517438318590189256710) (lf 1116978477548142616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732417495893667069982) (lf 1035933474525855808) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 69825364418639) (lf 7453277316283856453644) (lf 69825364418639) (lf 69825364418639)) (lf 3350935)) (node (node (lf 1581215) (lf 864776894657396764) (lf 1581215) (lf 1581215)) (node (lf 98531217785703672605851654) (lf 1103500665089097736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355992209000575549514) (lf 8191048005539336503318) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3457387))) (node (node (node (lf 22541666230281) (lf 94567328481320) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125901) (lf 954873077803057192) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448523) (lf 7674539163777948139528) (lf 14027448523) (lf 14027448523)) (node (lf 136905573990584) (lf 7453376408669798318116) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 5436219409) (lf 116557292945492) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091763) (lf 1144008871808679980) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882073) (lf 936823496263729160) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162395) (lf 7969930296323065118788) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 981879282806915096) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 8486484168583169130568) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810649) (lf 675621314945531924) (lf 1810649) (lf 1810649)) (lf 3244363)) (node (node (lf 12013854883) (lf 7379517370382741323804) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 134702523826218) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114718415) (lf 7969786155846221561878) (lf 17114718415) (lf 17114718415)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 9059893259) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 8043735265026314502172) (lf 56628003282983) (lf 56628003282983)) (node (lf 110514274869385) (lf 134704133898320) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007667) (lf 8781623039076013375510) (lf 1007667) (lf 1007667))) (node (node (lf 1400971) (lf 864785690750451723) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 1117012562409111592) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 7674593206973476683784) (lf 6107603027) (lf 6107603027)) (node (lf 140204310257855) (lf 999900283486847014) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403111059) (lf 139647037456470) (lf 10403111059) (lf 10403111059)) (node (lf 12886417590) (lf 100062672371766) (lf 12886417590) (lf 12886417590)) (node (lf 121510733439179) (lf 8781316788803793485836) (lf 121510733439179) (lf 121510733439179)) (lf 3195179)) (node (node (lf 10537361557) (lf 109956934729752) (lf 10537361557) (lf 10537361557)) (node (lf 14161584323) (lf 9150621005030519259220) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 7674638249566820237332) (lf 57731273252903) (lf 57731273252903)) (lf 3359063))) (node (node (node (lf 2483101701) (lf 116557561364504) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 9371981903129110954012) (lf 57727112241189) (lf 57727112241189)) (node (lf 981897982089117834) (lf 6124985639985762959368) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040053) (lf 7969741127546529169444) (lf 2040053) (lf 2040053))) (node (node (lf 385035) (lf 954863182198259723) (lf 385035) (lf 385035)) (node (lf 91880723694654925561987088) (lf 7379562415175108132908) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51132995510293) (lf 792708308187611144) (lf 51132995510293) (lf 51132995510293)) (node (lf 3383707) (lf 909820590197129258) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670547) (lf 1144050653250650123) (lf 117108525670547) (lf 117108525670547)) (node (lf 103366039781530) (lf 8486457142587358347328) (lf 103366039781530) (lf 103366039781530)) (node (lf 6241820701) (lf 6272631652368769122316) (lf 6241820701) (lf 6241820701)) (lf 3375413)) (node (node (lf 6375858207) (lf 139646433148952) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 9371981937213971415130) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720617126) (lf 8191237155624174780436) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375461))) (node (node (node (lf 13221666949) (lf 900805696441352220) (lf 13221666949) (lf 13221666949)) (node (lf 11745452195) (lf 100061329932328) (lf 11745452195) (lf 11745452195)) (node (lf 1495245659191148556) (lf 7231799291609604079624) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 17114783975) (lf 972878685588357156) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433735) (lf 1144019866924613643) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 981879282807259180) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 7969876220142187741192) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326223) (lf 108864000032838) (lf 3326223) (lf 3326223))) (node (node (lf 819742003734659206) (lf 105557411561496) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575607) (lf 9372062987713613070400) (lf 12953575607) (lf 12953575607)) (node (lf 14967070927) (lf 972878683977744396) (lf 14967070927) (lf 14967070927)) (lf 3522881)) (node (node (lf 105563720745104) (lf 981870486713860124) (lf 105563720745104) (lf 105563720745104)) (node (lf 127007486189767) (lf 1103466580496564236) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941677) (lf 828752501456273430) (lf 1941677) (lf 1941677)) (lf 3244399))) (node (node (node (lf 79791760533807327459983364) (lf 105562444922920) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460010125) (lf 109958276907048) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 6493992579054663139336) (lf 13893198023) (lf 13893198023)) (node (lf 1007709) (lf 7674755351953225105444) (lf 1007709) (lf 1007709))) (node (node (lf 14026940557) (lf 1035944469373550603) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 8486367065097252634678) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426767385) (lf 1071931485487693832) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293467) (lf 7969930297422576746566) (lf 3293467) (lf 3293467))) (node (node (lf 10404368998033136959498) (lf 1144008871808172056) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691389105) (lf 1035937872572366920) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 828752501322055700) (lf 1859683) (lf 1859683)) (lf 3375437)) (node (node (lf 1351717) (lf 9150404801462079504412) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 108864000188486) (lf 48933166964745) (lf 48933166964745)) (node (lf 1144045712428351662) (lf 972878684648833046) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p34517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x416a833cfdd0d811ade03180990d6e414a832c7610ebe0df2831c6f90ecd110e05084428f170e4c3c54fe99fd2032a7e4c2991f914186085905ca0bf1d9c3bac8030ee9417604f82a501d11b5603180cb0daa20043608081000e08627f7c2cd01d11da60658fef02ad1b6606586d50db220043f886c10ed201fc00483d4888f0284223505b80de0a9c0745057836e025482b505985de3f5a82bc11520ab0bbc801444388ee110a36ec0cb0dba1ee43f185eca09303cc2359048a0a7118c031839307f60f5a828c0f308e2167c824504da09a032a827c0a10906110a826c6d90d8a020236fc6df0195412e349835c8f17175421e47658f161d92824c24d08021ac603186b0a08f1b5406550458826123a10cc219044d40ee81d80ca8fd720243f586268f1720043c5848ea08701740a1504180c608f401f807ca07f1b1439b503d80c60104206807e9feb1a4c2f64fd780c63fd43dc8713044a00440038fd69feb018c36486ef1fe93fa67f4822886b71a4c1ad503b8db61d4e3f087528e471ee43915039822e40da0b1c06d02c540de03681d102c140c60368117206140d60f88288a06701b4818c1c302c11dbe3ab876ea05f1ee437f46d78dae032a7edc0cb1fb605e2816c387065140ae80f837c9fcf07bc7f350298cca0c92812c06301da4092813c66506514096054807f0d8a1b3a811c11502a93f060378fc084ab025c12a502185760df27b8c06b00a23dc21f1c07108f20e6c1f146d18e461ee436840af813603f413d80aea03f1fdc3ae501da03a04c409b8a22a03b26c409c8954a0370a9c11850198cd2405e34087f51012201a38dc7e70e35405603580511f75404e036811702c5404624f84fd0a6e3ed235ec6bd0f353f061538fc0a01f1914334500d902e1eb640487ac8fef1fe43fb500b8dba032a3cac8090f2940262c090078b863cba7e1c0fb1f851b8e37188030d85401623e80e89f9701b40e78fca8e3b200438e470f8fe21c3a362c7f10d8905960368164a00701940658fef02b5400605084429f630b9439acfb10cd102ce04d80b28e3f1c7c39a82c29e63014404446cd90061b32399c73305851afe31386811e621fa234cc6bf0d3102be02c80ae9ff31c347f6c8030e3d3fa67f6870e8e17019c7fc46b9841627ba35bc76f01961ae436f46ab8e161c4c35586b70d821db47f44fff8db2032a358c0cb0daa1b6435586b10d821da47f4cfe901013ff606583d70db23fee3f887689ff307a41134ff78726138c1ee4ff580fa00140aa4ff38212183239ac8030e693fc6050847701d13fae7f580ca8dd71fc43754fef8dd63fb63f886d89fd71b6c7af81548e771adc39d4fe980120f5a7e1c09b034e3f0a373c8010dcd3f1603e80cb1f8a1b027f3c2b31fcb01bc17e82308dfb1f8437e4fe3813602c27e9cfd30e153f860da81549fbf200438546f990061be27eec8010ec93f6e37c88030dad3f6606882d0810f03e404346ed8dda1f843884fd782aa01f47eac6e71fa720043604fd190061b8a7e7c6b70e253f3640b87d390121f4a7e5c2ff02bd086638980cb0d6e1b72108c211003e08627e4c1e904493f1e15f873381961ccc7e2c8010da93f0e02b80ae9f8307bc1184fbf899e051a7dec07107360f9a79ec021006a083a409c0551e791afe40986bf100b20143404fbb8202021a7dcc4850ad53c8e3228f229f6f17c435241f983ee07e431e46718c7e14243384fb589861e6c33586bd8d7a1ff27d9c2e71f631fd43a0c8090e813ebe3fa866a9f5b0ae41bb4fab8cba18fc18e86729f53197431f831d0ce93e9e02c82129f4b194434c474b902a1d2a3a1c6790d311aee3a183790d761d727d1c813102a1cfa7acc2e70d023d643a14fa1891a1822179c15305e53e7e16a822105e11fb63f686269f3b1c143cbc7f90f2d1eae3d588150e053e6e32c86a49f331d1c0ba86f58d7a1bd27cbc7931f2b20543d54f938c7e19c23cfc8150f3d3e4619d833d05c209827c7cf870c793e363828f8b8ff21d0a7c4c2cf059203a27c3c0310066162a7c2c1fd056209827c1c15309d13e0615682609eff19441a882f09efb13b47bdc49d09813de600e8033078907ce0f981f1067d3dde19d833f013e07c415782609eeb0d8419d4f7380d63dc608180869edf028423f83a3088d3db67b68cf507f233a27b6cf6519ee0ff46734f6b828600c410a4f69868a0cfa7b3c3490d1d3d9620783f719d93d8e03883e2811301ac080808880030024002800108ca0fdc27083d502ae3d863b58f5f8fc21bb27aec0db01c200da7adc6810f863d663fc880a9eaf01c423f83e29eab01c4338865b07d53d4e0358109085a02227a8c6090c220aac7a7c48901d13d360808f4b80d6021a7a4c1011e8f01ac21580888cef142c33b4f458c7e19da7a1c06b0206022a7a0c5790d1d10fe050839d087d3cfe23c807108360e6c1f24f3d80d604142148088887f11dc21f4f3b88f2108c1f14f398d020ddc40388090eb53cde29c867d08763cd628a8f338d021eac798c8151009176e33e843b0bb53cbe33485911e5b1fd43e0c8090f813cae340872d0fce2032794c67d0a7210ec28d4f278b663c42792c491092e03a2791c6690d2e3c863f98f1f902a204a78ec64909ee19aa78dc127031d3c66325866a9e2f129c25480369e2b19ac789c61905c93c460fa82ad0471) (ReplayFast.packedGroup 6 0x26c07d80e89c130e6c20e8f629baf016c7f14dd59baa06d47044dd59bae37540de8e349baf06ec0db81bf1bad38260dc81b71c1144961c9840122470f5c8338080a24307040ec8524a23f071c83cc10920f1447603284e310063d840ad511b808203cc126840d01014466833807ea22f150c0c79115803a3f8a889c11f02c514962928f1aa22306ec1778154a21f016c059442d885a02322d7c6030d1d0c162108163060a432a2d4c5a90b5e18f2884c107221144363458608a2171534347430585f60c141d3c3a7074a18f27edc09705363f6a7e9cfd3044d155617785550dda0892884c057214943960d690e4a20f09f405951059e9a070c00e8160a20717dc35151018552041c1c182d0a1ff3f4c11250fd80da073c07450fb8062050a1c2c3850d1d43e61768164a1ef104403f90f58d9643ce3c7848ea1e307440b34fcb9f9600747a550dd86e60d1c86e50ef85560b42849c06d212543b607181dea1d7181c34750e98b021652873c29d1ffd43963038f40a1c7015c7f150d781fa016486b50e1838a077a86fc37321bb0b6c19f50db8696177c14550d98552074c83d50d784f602ca7a7c1d31e9d43561c683d4861b14f43404309861a0c2431e50d3890a0faa868c2930b3a17a27a7c2b71e9d433e24283e8a19b0e6c2428f62a19711e47b150c985ca1d043ad83768503055c7af86b284ff0a0413f868ea18f0e6c7b150c587360f12861c7bd0dbe1b043b78081218300241ea50bf8c7e1a3a85ec4e302b542ee25e813c8dcb1b9435950b987360faa85bc6d1015142d62a08fa4a16716641f550b18d4215aa857c0591fc542b635a873ea157014c7a550a9871a0f5a853c381063d42960d38fe2a147013c7f150a1892a184283fc2b7050f121c0744283850e1a2c14150578d420adc1b950519eb61652824c0fb0165411e7ca8514a04b073c0b24ff780b203fc7f14ff587360f1a7f4c0ff01653e963408f6b8ebe0de27b2c1ad035e1a3a1d0c3a1073e18f27aac0591ea902c602c80b09eab0a040594f2385ca2056178874b0e7d1c7e148826503ca1c7c12b481180a23d2a18cc057034e02c2188c3110c6a0c622a8c1bf0aa1203e23a8ff48433019c10c480d80ce3fa234cc6790d31202e04c904890130a4c82846b788d61ada355c0690d551e2e04c878a900f0a7c82b480388da3fda400c09320491fe633c8f228fe318fc7aa47ed80ba3daa3f4c07120fd1f9e02e820e8fcb19e47d247e388223d9233bc63f0ced0206031808080fb018c03e408380c6020a03fc06300fd021603180848bbb19ec2ee45d98cf617622ebc67b0bad147633e851c8a3319f428c45158cfa14520bcc09502f10896033822484af025c12b417b812a05ea0bfc09502fd0f6603483d887af01a41eb40a9812602a21eac06907a90f7603483dc87b701a41ed417d812a05f2115c0670455089e03382268453019c114415b80ca056a0abc06502ad0566032815882ab01940aa4259812e096221ec09908791a5633c86948a3719f428d45178cfa145a34bc6790d2d1f863fc87ec8f9b1fe43e647a38ff21e8a3a7c7f90e9d1f0e3fc87c28fbb20243f4478190121e02394c8090e511abe3f886ae8f7b2004823476190021f723afc7610ebd1d263b087488e631d8439847098ec21c223d9c7bd0f651e6e3de879a8f0f1ef43c347738f7a1dca383c7bd0e0d1f5e3f387d68f9f1f9c3e747858fce1e123e2c7e70f891ad640a86b4873320541cc47d1902a1f423e5c8150f951d5e3ab87e48f771d5c3dd47a98eae1ea23c7c7570f1d1ee63dc87e289471f8425147a78fc21e9a356c8030d591a0640886808fdf203c34047e9900e1a023c8c80d0d011d8e40586808c4f1fbc31346b58fd2189a251c79109450e663b18398802f1ad400b46b38d66005a357c6af002d1ab63568016a13f06dc14d83569f93019c7e44fe1822a01947f0501b80de406a84ec65b0ce13e1604f8f849f03027c7c04f3b80e23cea05bc09b016d3c9e0378f26846301bc118444181421102222c0a1088908e60378238846b01bc11a423380de08ca11bc06f046d098604f826089a7190426943e580e20f920b3c06d02cd0236035808c816b026c05a416180da058226cc64109b1135632084d489a3190426844d78c82135a045c06b011519ce31f86728ceb18fc33a4f1b813a3c6a0c7c09d031d0f9e03883e687d301c41f4509b8cb63e4a7abc3a31ead3d0e0298f429e9301547a44f1180de3c42839c06d20e53126624819318691cb63f3872ca1330d2414250778386059281dc06d038641da811c23b058515560db806705de408a058c09b01f602c22a8c5512006056c2aa86ef0eaa0d722a8c5530aa240ec1ae43eb80e20faa817c1c70ad51d563dc87548e2740bc3894fd783763f5a3bec7570ef91bde40086f6a12f02740e6907aa12b0824797415f80de070c180815ea127070c0744fbb80de014c7dd509183de084a847c0d101aa15aa846c3f91ff9422e32886bea1130ac42ff46db80d6014c04540cb8db6032a043c04f00d6021a843c0531e9942161c3831ea107014c7b95081809e3dca83fc10b08f203a283ec4a11e6d41ee085907988f603a283bc15f003a3eea047c055011d41d6074802b02c141ce02780868dcb1f84372507182121842837c43b14f541b604b9002a0d7041c0745069820e)) (q (ReplayFast.packedGroup 6 0x49e61c683f107a949de1508226a4eb051c0a192738a9a1342392c04f0e4949c624383e4a4df035406986a10bfd49b61ce8446a4d71984352526983f208c2933c51302fd412e0df82a320951b4614886d0a4cb06d408a815aa4c701940de900aa4c30eac31e525f8a4e3dba92ec299045548060dd815a8e4b03e40454257813217540f48257044e0af6900871484af0af412b872524031d5c2f442bd857a48042f4525b8c7a496624183ab0881495e3c887d70bad49563eb87b0a4a7058418d49238686248a414c829027220ea430c131026e2182928cd851b1213846b7507580da41d2927c5c31311385e3fa87c10b1d34c627b81531a6238642268e168f571eac0cc524d8cb23e4a925c3430d1d49262f8865f0d45491e3238666a48b0ee48ba84c50c4218942ca9243a40e0b9a8bac7990f3a1f143a49174a4830ee491fc5830b1d47ce30b861923e548f633083630d4d48ee1db85cd0b1d48e60e29192a46f191433352358b8a16042c7845924671e1c3e34f9d833a3e742635231840e0aec138522f86a20de2916c05b016d48ae64a8e9507ea3a5a914cf8b05c93f4e7e98080a44f14fc09991f6a44b0d347dbc65f1f6d353e1358d4e9c1f081c2cb4d2f814202742a3852e9a57383c69784491a55383e22684511c1d488e32c8672a443196c339521f81b248760168230a4370eec313c62724331e6c2605217813600ac00d809d242b051c0d852138a7a44ca8fec54323f9484617387490ffe19aa907c09b0036027c01691e8a41b026c04f91df0505482e28284d0a4131644903c7c50e89479e1a4809b013e0b2c8f3520585aa04c4173520385aa0b9a900c7b9201545e68bc8680a3ff160c2c851fd814202742b0852ea3f710ec28a51f9814202742a291ec85e7195c17951f7893a13c426151f5887617728f9c4c323e30b9c8f7c7490f3947b62528530a3d7035c0158166a3d3085414551e78bbe0a228f2c7910f8a163a8f1c7d70bb144962359124a3c30a2c8efc01b005a08528eec6bd098545368a68762a3b724dc26051d9855a07d411951d7854e473a8eac3b714ed07ee0fd81fd0c79474e31e81fd067d474604b82912015473e0f78232a39b3fa41a58fe2a0bf11ac1c983dd20be10f28e5c107070e0b428e4c46f0726168c1ee51c78b460f6a8e2c09908da1ef28e1c24d1d41470614f81bf1ffd46fe07e8275016546f63268696a377041c8dcc1c501d146de08391b5838e03a28d9cdad080e369a8d8c48707d146be15282608427098c10951ad86f21d6c3ae87410fee3c528d5cf2d0cd146a62c18594a34f464c074809d067d469622691a3889234428d0d0171e31446688c83d4a33f34640b68d00a01b403428b519d863e19d28cdc10901f6345a8ccc5d50e3d1b4613386d09c2310442038e10a32f01740a346d181521b4412a51958b6608e285dc1b5022a05e2025c04b217517ae2ea85eaa327027c15780e88dc7102c25e86e300fd464608781151a051b8e371813ca31f177c059476980ca1da28c6c061006d462e0f2826904a946262c386630c79461e239859b07ad45ee23f917aa30b17648c1c34d04a60ce28c0c33321b9459e13e80fd016544be34485710a5924ce7c5875c92470d7c16d8338922316042c848ff8f961efa435c5490d1d21262a484d0904b19743394145829600740a243cd904a21243838093079a21ac04a81989093459c1e6c3cd104b1f6489743cd8a9620941e68923012a026404987870f6644ac47f891109a20eb429c845c904b209449983cd124613ac283884911fe14dc09b915ca2ff0abc1b9517d8abe11021e6c3470a8e0f32455c50711210f3641289330c7e1a3c2ef912f11561f6c39883cca2f70e8c1f251798e12066a8bbc7c30fa945d617486230b2945ce31f91378696177c34743cd8126025c89b43c3878600841e6517185aa1d2417249378f361fba448c545094a134a412d1710fea209449b8891201d45c63e9912ea2df1e543e0858f0c4213028b6c53d07761172488c825126e025404c849b094a2444491451d8aa614728b5c4a509ad3d46083857d038e3d428b4c7910fae1772448c5cf1121459e2a0886a922314742a98910a2cb18941734fb589de3ed28b1c34d067545862a391588eff1f443bf515f875a13428aec095013244ac24f87af229b1e5c261514b8c8a19aa8a1c4a50a55209641287b10fae44ba89cc6330a553fbe1638fee925b0d143474825812a44e424d892d104a3ca44914825a29644e431986a30bee450c41280990126025c255914d088214ba8a6c6330d4617dc2fc86a70a52072c19a8e351aa144e604a8099227223fc895914d1245456e8ab86a8a25714dc895514da29a21ac8a5914322b3062429651578bf217dc8a751558bf203a28a9c66b22a3407c1bc514f83b207540745139a28644e4435914d812a024c89787db0a821c240cc51398c82024c04b83470d1e177c89791391155452e04a80990a9e15844918911094214728a4c1390335451e398826ea28b13bc8995143812a026429a85430a92248c89588fea2830d341bc513f8d02184c335513d8596183289dc099012e44b289cc7db0e6244de1378207112144d63fb87d4a267405c33551318d3e0cea897c099012e24b4896c5830bb944ae24f851aa253019c3b68ffb1f9e3ffc0068226a24f026423787bc9c6b) (ReplayFast.packedGroup 6 0x7d47c052c38412082c4e952c18bbe0b4295ac1a30a86063a954c10703be0b4489bc54b226d4a4e1538232a4ef3d9c0ef4fbf811a022406a8f0f80423d8a70bc6470b02385c3344e1b85aa1afa444c5a324ed208e0368e1b1112208c78783ff08023872787c06d00d6319c1fe8c6a9c3715ec4448e1b00da01ac9548c649c37208c444806d07f6386a444c8231e1e0fd41fd84011f7e3bec2bd88889e1f3efc96088889e0314dc24f84c09df3078c7804ef38a4e063a6a6c5750d1d30762f6837f183933e604980991a9922264118ef3104633e444481690ae62104271882308020ffc7874cf9911233e4411816b258533e64118ef32526208c03585731df233e2949c06b104622240958fbf19be0fbc67a85790ae6136467c84e325253efe1f692b49deb06f4271815699d74b7c21f482390460fb40388fbf0af64ad4630cef5080e1034781482380e201ac4448cc52592208a60ec69106e5208e038806b25c233a42bd806d18c23074087882319ab076c194482380de01c40358c9b00da318406e80cf0ae2077c6758387070215ec0de8cb519aa339c14980f705de119c4119002a5c301ac038806d18c205ac42052df91220f12967c043032604f260ec3ed0052006428383c518394b2696483ed00e201ac96783ad18394b2e7c9863309a54b26035807100da31842b9857b19d6137c6744cfd8c0a16fa60ec07100d630749648cd8983b4afc67183ef19ed222667e8889183a4b06038806b258233642bd92c999ce101467652c180d64b042bd92bf19c54b062bd83f307de4b2295fc3f9257d33f6960840d080e33f460e80710af63c0a960ccfd111201c49658ef59dde104c77a47fb8ff619b277cc4e3108133f620083fb07ea222460e857b1df5222660e8cfd07da00a400c8ef9078a133c44483fb080215ec6e7488980d60fb40148019078a133c0368c3b18a2138c28389170ba6222277cc07100d64b2c77c8c479b864b0462352dd83423f8a77ccef918394b6e1a3818ea5b31d2417552cb8af6307294acc431b520fec6d64c1d983a0fb401480250032152c2a483c52596052494a52cd8c9219aa965c02500320524038806b2596311c2058db6a5970ffc1f88c44a52b01c40358c4d1b8a0fd46de4c1d87da307494a83f508020ffc96652959f7e30727d9cfb30cd13efe1f68071256a371a783c0f304820a4c3de87690d82001403e4c1d99fa01c40358f0719d201b463384e300de328460e8cbb19f6090c4444f0787da4ad4038806b252a3c161fe840919b13076038806b183a3c146238c4d07fa3142782cc1d1e0a10041ff8dd09e0b01c46e284151b9130769658c1d19f93bce038806b1e123db478283f719ed371e6e38ef1082a3bd26e3c40b081a3c1a60ec3ed00e2371c7798fbf25a230742058c12a5a30fd420083ff1df9371e2a78dc69e0b01c40358f6d19f5371e875857c99fb371c67e92d11e094b5e0f48218a5ab0a648c552d3a40e165a968c3ff08020fd41f692cda56a3bf2784c3ff08020fec7864f059b8e33f40388dd31b8e33f42b98f048e170a643854f0580e23c1420a8f0899fb371c1f6807100d633f49668ce919ce100c967d2b519b14b3603583ed259a33d41f792b519bd4b3603583ed07ee0fc495a8cdca597009400c81a9028533f66e3857319f94a56038806b250733b41f88ce29f7f01c40358bd717a60fc45e84f0184764a0a779c029003219041e44cfd80d601c46758cf907fa33f26e3cdc700e201ac7798f010ade33ac67e83f31df23382780cdc71de63c0494a92cb07de009400c8fbf00d6338a965cdc71de63c0494a92c980d633da678ccf108a230da963c18905b60cea94ac06b07f20fcc77c8cdc9e033bcc6e3807100d6339c78084051df23362945c66125153c06779806b00e233b2779c0711de6101c1fa857b0ae23c02779cef31b8d3be626792949de7009400c8fbf00e23be41fd85711de53be62bd85711df14b1630c82e69ba7374c20884131e0d374e77f84151e05371e038806b1ba6311c6e38dc32583104c6e44dc79ba601ac0388c471b8e372420a856f1b89374e96083fb08020ffc6e88dcf0ade374a960c06b189e01ac96041ed8a4e49b20f5c1ed03d61ad2961c4e110814b062b88573189a0fdc625471b8e8a1c6c12752bf87e6337265fccbf19494af62c0858ea5770a7c82c52b98e820baa2dfc5bf0c6216ea95bc6450d294ad60148019078d4a1e32f9286a567038401484409167082c45952b18fea4abe3a082e4a55b1f04955c20b0b2d448e00a800722454aa6038806d00d631ac1fc8c6091fb23f444252a7826e1322820c65d1f25088e82086c104461ef2864c2d521914a9685682e4a54708ec11e8cbaa543481c172529f848205bc6be529d98b605ac620529b80de01b4035929b18ae05bc6b8529b80de01ac0b6816b187d23f647e822111794a3e416928f10694a6648788c10442222294bc22b0dda056a94ac0250032051a666cccd1c0205a46d85293826e23da948c377103b1d7c40e4cbf847632fa70dc4011c354a3e110884690c3090c63f482990c220a2946c5470d1d368e6d18c41048a363a945c06f00da0da416d831a90f320b4444815310f14a26120823d1c954a1e038806f0be216fa942c68723d14a0e14982188d571aac113528184c249fe16d927d868a0cea93dc1c902c1))) (q (q (ReplayFast.packedGroup 6 0x20148b48f951ad13cce799912aa6d70c549b4c1c9023e063a9b3c66b0fea1d043ca927aa6cb4ac433653638d76480a98dc67926354d862778a2ca62f4c5c3ea52c58fba1d8c3fa8f8b258a19a29afc13914754d7649b84c6a6b708c42df53598cb616da9abcf8b05d54d5639f82e492b304e409b8958a6a716148b45351a5721fd26e9c65922051f8e6e987e29f2f127c7cb912aa69f173c4eb4f979f2e13029a6c13914694d2e99d9102a69304e409b8948a68f082455453459e9610ca9a1c36d267942562e79094a6833e2c3d7533f8042085299ec6a7267718a43475339890618327dac49d1f694cde1e985a4a66b142c2be53338a5a18b44964fb58c923ed2998c74905cd4cbe3a49202a2a3454478c532d89d613242608139093a28b2995cf8b05cd4ca60e081dea64f070407453258ec63e2c901531b8fba1fd480751698cf645a297ec6451e5d3e367c682ea90bf208c42f52e389924b468f782eaa59f208c47052bf8562182a942c6590d4d499e33d9266a4f7459426152678b0645a28bcc13922f148d633c920b8c8a44ca80bd0170cd947363249132a38f0c846024f9d8a7e3e727edc1b71fb5385e2e18e16a3831a0c94251bb82020232368c0ef0da146561db9234a31f019c8e0511d837a44728aec29b06b9155614f85548d6f03d435b4f6d891a3db28acc111259d451e20092be9b8f4b446e351178372499a883c0ff231d415e23991c69fd30aa48dd4fa78a96445a28ec4a10a393dd614d82548f1711ac3c5480380d2200a400c03b10013bce2a4920a9aa3151c6a84ebf8a8a4b8a75ac1f725f9391e0e68ef29c63047c93d4e2f856a46523f2c3510fc9074e0e990569c5b03fc8e64e2b8a6e45726abc0ff220d34fe1a18f748a4b073429248a184ee21d20fec0b90126025c2ef854110b207f44508d3e83fb1a2c3448e2510ea07f424090010882149c01a83ab07464c9a42cc093012e21b498988589a7b177c43a8d3d01aa02d40598cf90042111269ec5df10ea40042208cf9004202da43ac0c11c4a02ca0f9c1f31f4d02e66ab80b9012602642ef88750422351243ac5df10e934e68008441094a34ce1ce84d683fb02540498f811c52039c241847f04c200d40fe8445031214b46998d3d1a7218cc9924e29a00211041d49158817302e46ab8093012e177c69fc21110ea34fa712c01f00421cbe13080e7088102e605c85df1f021cbc71480e7056211041d18e249c533e0413080350882120c23f8e258cf6026404b85bf26520f32710c6890d461aa431983350a5935ae2d186aa9aaf228407d8d569ad3188428d4d578bbe02cc02c80b510ea025404c81a11c4935460c4852e9143354406a8441006a00842ef80c1016e085c4504d518bbe02d4059801f0042016422080e704c2228267cc68b0d1232de0c488af8a5a18ec19f48a1812a025c43a81a11c4121d610488748e5f02640498097115e082c137872f0f0e117422d83bb076e123448088ef0b771a2498c40c181a603541308035088102e634480950132024c04b854f017222bc105826f0e561c9c3978f8b1f2a1e1c28c845d124a0eb41dd8901094a4c6a05cc54f0126025c33d80b9018216ec0ff8681228e22822ddc099012e024c6a885df1c8e16ec8b38ebf009e32bc12588748b77025c04c8e47012635442ef8eb5196e03e42dd4cb78126025c04c8d510166013c2ddccaf048e21d2060c0b90bbe02640498f810b76034c130801f03e2030407e8d6919f2351411f8874818302640498d57012a026407c80c1016d16ee2ef8f81017232dc2dd82111c5116ee04a8093013234ec0e68f8119f2180c1528d691ad609842ce802703fa0f3482e84850b7538a604980991aaf351467c8d57047621d269ac489056203a265bcf81012a026405a80b3003e013c02c8261054a03060d08e291c4a030443ac20b10e903060608c8704823932060c23b047a32da05cc5df0cf61a2c05c800f0006030404a80990126025c2408441200200d4010839d07560e8c2938217264e34d47108e2d1c5e02cc7f4916701f238c47158c7107de091c04086c11fba0f5c994c58522d14c9e04a80931f02098406982af056202cc19d8d3d1a7234cc31a93258b4617041e65323890a3822453cf8d05cd228634480950132024c2ef913b0faa1f643fb87870f66117428c83ad07760edc45488a51142129426888310a12229c78e88b4915f177c45753218cf219f4495531f8c6a0ce298ec20b04dd1af635e8f1ca637135c09582eaa63314142be53178fee19a2971c18925c54c560f78230a62744ec10591470fb54c4616d8312a61f04dc8fb530d841221d2985c505260d4c263198f92a60f1294424436386c649aa982c5c7040e2442981c2a7046d4c062e38207049f093c48892ff8f821c6288cc031003a085236cc6d90006003c88c52fd85f208d297dc1ef04694be631c85bca5ef18ec18b52f5870e4aa21ecc38d07b1448e07f80b48d57448c355525d83d24972979c3bb2351210e2a484d2907f214441f84ef10854bc632986490c9e2f22977c53d135a14ec4a652ed8cc60f9a83ec55320f93db61fd8c609ba7374c7b64f09867e09cc7bb47e39ba633dc3f18cfa9ba73c246e952eb87762e7a974c1e3053e0892851c0f921454b9e1dd89eaa5cb150c971c4a50a594b862c48036a5930dcc1a1833e9f03) (ReplayFast.packedGroup 6 0x4f929f6c5e126c14fae33d93e98fba1fd432286690b9e29329f3c67b0fde1e1c340873115ba4f96053820b24ae4f8e22d8271279b178424693618572183a973c875196e0a149e692e7148627c433c820b267b0eec99e8a410fde1d8c3cd87c30b2a18842c084c1147613ac84d533d8cf21fbc3b1879b0f861654310936109814b9e1428875196e4f3499e92e6a1170b54845533d8cf610e49ec52e788724b9c99e53e184164f7e16a82e4a7bb19ec9ec53db897a46a29ecc3bb0fde1d8c93387870f86117413492f2996f151c1a38cb6a79b0a149e6813908724f549ebc0a704160eec9d2845d05d21e1430f8790a4c30ea493053d595ee0eec33c87ef0f36131c24e8ae2a5b34b6434053d38f221f5c9d85335892a4cd23c4c343217d1e0e09c845d0f061e243cb8709098e452424d81770a594f469ac8609279f0eac9d453cd88724e829e5c0a703394f2610582eaa78f0eec2634f1581ce035478a53b18b0a178c2eb53a187764cf633d87ef24ae1e1c2f0933ca6870eec99ecfa108b14afe886860b054e485608582d091af12543044875850a10e412988d70a6a4afc2a0851f267a288a28fc51f1c4a21d490a533d93d6082c89687d50fb61f0c39891a908ae09ba95fc53d11ad2f361a381890a5a18b434748d7979a235c99e8ba5144619e42a38347217e2e3c5d18649274244ca46bcbcd050a094c99e8ad911ae2e928b8d1710d012f3695f9343179a0a141298439267a290c4f8867904160eec34087ef0e621e1c136845926bf0ae49af53438a8e0624925862d0a594cf6129843924cd2f3695f82850a3e38940c881490272150c5e6533386860b6c1af833a979b492c3168bcd0a5a1a040bb93cca42b0d1c0c49214a57f0a140609333088200d413082a5257d4cce0738f1585a24ce246bc20b0cf2029c397cf2b04dd147e01880330e5d0a1628f8535068a0a1499e9343125a0dac316852d066a3c52142d333068a147c29a90bf0872235c9e3853d16ba47a47d683450a82289c9d8862f06720d342c18285201e4e662e789da850b1fd43ff87d30ebe175c1bb85e1057218341428ff70511235e999851f0872094c1a28535217e14f45ae88d723d315045124fad8a8228125aec5411445235e29a8541144e19142c1912d0faa1fdc3e1866b247613ac50884950af9147e1a280a12666147c9e488d7217e148419e833f05c20b6c7d691e91ba62d728f4d3c9278e0dca7d6c0d101ca11040108fe323d1235e1a293330a3e4f247d688d727322e945d186790c8a44cc9d08b8ea7334ccc46b83450a3e4f1c9c9843927a22d149d886290c56495c2f085e30b6e2cfa996c2b90c15491e90382e8a46f1f1c3e487490f364eec17448d7868a4ccc28f93c911ae3eb698f836d1e2b02842a1934b16bb11040148fef1c6a0a22507c5c3248d235e28f9333141e235c7d68a41148619e49b08f1491af4ccc1a2851f278e028421c8b5d11ae19e42a188af03160eec3f793990f363fbc99684770af93eb69998345279210e42a193b1115e18bc0c58339069a04e49e58bcb077619e434093990ebe3eb2507c3452666147c9e393cf27a2283c506858307764d3c91b84ef140d4f4633d8345276218bc19c834d1f494f3e33d83450a3e150c457817702721a049e6c709032d4f2e9b384eb09de13e42be8477092a126447391a6a793034c07382c708820a240108fe2a78f0b2c9e2c285051201647f180ff0c214f0e322864914614f0633d9132a6c70d449b153bf877604e49dec7ef274a0b9c3cd93bb8c4a131a9dcc5e11f4148de2c78f2d246d3c5634087ef0fba44cc3a4879b0fea185c3368f150b1a13029dbc79b09914ed62f19256a76711dc2418608a0cb41943ed53b18a8624b299cc47726714ebe256818d0a594eb61048910a7570d8499e86a70a4234fe31a8d3ea75311dc22053a78b8619a29ccc7ef0f0e11649afc48d0c21147e1299333068a10e49cc93a30a3e4924933935f17462e742c086470b863cbc1048a8aa6bf499c1dd935f14822cb409c9203274b1d1c3a4879b0d021874263535fa4ce49249ce935e96af385c5ab535fa4ce4d9c70b935ea4b70eec70b451f8c7e196494290bf0d460cc428f925aa7470da49cfc6610d4d4e66129834508724e649338ba5171e4e8c9cf93a189d613cc9d08b66a747193c33c9133273f4e7c5d153a1892a150c2be5399868a4e649cfc543217d4e6612993330872499c9cc939d179629045db867902720eec24e935ca73b13ac27784f90a8615f424a8b70a733499c9cc813926ce2f2c33c939b877624de49b84c8a6cf47cc9b35399948228b452186490cf244ca9cbc3bb23b54e5616d9188a7270e8c9c8c47f08814e3e217805508694cce2a381892665437e0c790dea63f4c7c353538d82ee14629c5c2db06ce0ce29c4c67b0b063d6c2c852b185aa4ac292bc67b0b06495a9a8d3510cd54e1e0508f1709a2134c1ce813f006d4e1632785530d3134ce0508037028634ca9c1c0e506e5457e275915ea70304640a148f1904623c2467c823119d4dfe1a89150a6fb00cc0108146a6f704ac1735379869a0bc2808c2d505d1273e4e7813709fa40429bbc13705cd038601480e0a05740ac3355011a3e640429bac5cf15554dce1948beea6e31894172536f8ca20d4434b40e181c2111a9b6c79b0f8d45a692a851a9ad3)) (q (ReplayFast.packedGroup 6 0x36dc0bb81b112b24d2a6dbc3bb1f2e360c09b89c692ff2b9c4bf8af315a20eec1e981371b6d273e7ad923e877b147c142900108ee1a242ef8445006a008410b839d071600cc69e81fd0d163dbc21c85e7139e19e4799853d029240741de93b713e13cce33c819126f2051c29b81b102ee3cca2f3c2850a3e1a2434585df200211dc9cc80e7088a00d4130803309060394050843927660cbc0c88e250bcd4ece0ed818f1f220e0c3075399a00211dc21c853d0afa13ac33d9399274f127c9cb53a18f721db29cec2310b814e6633d93d915dd4e2609b84c2a6f32bac5e08a35041619142a5857d09d6270c09b9350939f2f0c5e58537139d3c4e3a48f12a6a71e0c4fa51f18f861d728b7c17704a60cfa86fc49f23b540267128aec9e2b0b543f58fae9c530eec8b74d8b840e3cba6c3c13726cd361601a8260877b082c3b18d871b0a360c6c58f8b0f2e119c03483bd05d2189416c82d709861ab426e876724f12d7678a9000915f00847a5478384164e2228fc28527664002197c18f21be0cf2142c439050a1a0c34485df0f060cbc92493a327aa33e4457851f13d628844fc8a250416160c9d048af95b22e7458a8ba304161d3632a90088a3f4e9c33d92490a824fbc56b939d15610cbe3c182850bbe1a2c344851f065e2e945ae867914462b64053820b0f221fbc396870704de094c457817703310cbe14285df0a3e1e0c3a68a27065e289421c85df13d6082c2c1933514220edc2ca87bf0f921f443a493b10bae4f7c51085e11c510cbe2c185df13d6082c322832e9c534fec4fc49ef8e5a1e143eb827108b64f342eb474d93de19ec1428783087238a433d93930bbe1a2c21c8add15b615043ee926724ae4fc43a682530bc24d642df93fb0c72086c558833905aa19449bc49ef8f060a1433d843913de38a61058541014e1e4492b872d0f0a4f8a710c4950c1d37863ea87c3122127be2ef867b15ba15049f44783850a177c3448683087247c492493d519f227bc3c18a4124b628ea3c1d3990f062bd24f7c28523e21a2434193d51bc227bc21c8e2499f31a2467c8e29090638824f7d2490bbe10e44f789f315e214f467c825326a527be92485df087214f41dd92671c2e094c65b89eea7af4acc2ef868b01421aa498f84830bf2030407453d58cb24a146e986a3088249641d4852d066618f299ec2532259378629f867b050a1a2c34484390fde1c1c09c853f24ce094c6f051f1850a177c21c851f23e24f5452189f10cf2082c29e933ca7ab177c9ea47838a7e1e0a9ead3b7027214fc9eb53b7827214fc9ea51f1887219ec9db853d27b113268f884c8a8030b5496182e4a7ff04e429f923723514ef61298922a76f0a142ef851f277a27d421c85e6a16f4edc3e345e7877614f433d92570f22499c2f387c50f0a4bcc22e8459041a462c07890b6a77b04e41dd853d0cf64ef26f0cde1115d4ff61048a58a7bb007c80d4e258a7a4f72294c66301424ccc49185291c4a07ec9ca80368a3f1a2428f8cf8a66b1a2499a53fba726177c2df93fb1f02248a9fdc6632726177c2db85bf075608bc22080d508ee0b4430753f983160db429686330d4d44d689a85d6a7ef13ac92650078b02191c80353f585aa195435a53378b0a178c99b53f3841229329f8d3b515ad4f4690382eaa79f0b6c3318316a65b4cb43f753b9826e252a9d5c20b25634ac478c44bf8cd61fd43e08741235212fc175535f92660baa9a5c2eb248a1d1c4d48b75265b1e6c9874e67a3e24c3a6f0c177032d0cb62759132850b0a1421c832d24924e8c9a58e671bc227ac5118a2113f2082c2c293df0e8a1f143eb85910bae170c2f08a2525cf19643514de1850a0cb49a58e67274610e46f08ad916ba2c5410580a727be1d14396878526bd37869a58de1274610e49968fad15822bec10580a705aa4b9c3a282e4a65b10e499653a78a824e9a973c5830f0a1f5c973845aa74f19ec92b87630bc23e2c3518659162e4f8456d532d8cf6150492b85e10d520d349968f38a7431954803539d8caa170c80c4e67850a0cb49a593a32492399c9ce89f1147627f41dd820b0b020b549508594a73b10e429e93a0a697151c1a3934b1c51399e19693a3050a399c9ce523388ba48cc2ca539d827214fc21c83bb274a480c9eb8ab8a73304e429f93988f070eec0538782a7334e749b34e678872399a973d3b90bad419632c8e698a163e4a733c53f274137861a193aa90eb191c9d3432d90ea32dc733828525ce14f451389eb16ba14d42c1820b065a248c1a190bf13f22894328832fa7323cba196c28510ea32dc973853d1cce27ac1058a2716ba14d49c98439140a39a4512863f217e3c54220803500420ea41d582170a5a2874196832f0c7a19746f089f89cd3160c3228f2f0b9a41945084e678a824b9a6f0d11306a2378473484e31ccd419624a90a10c120ae42f090650bad4b9e43a8cb7050a4b9c9e78a2713d610e451186790f221f5c9d88a210ec61f0c9c985830416495c2c885e127324f4451253cf850a4b9c9e78ad9014e2e9421c820b0cf21a043f787310f0e4d7e138935f08b54fae322867922664f9e275842ea79f4b9c142843927d64f3c9f353e5814e09c29e7c4390cf61e443eb93b127ca4e4c21c8adb15ae495c32d85e10c124f3c2db53eba7ce4fac9f7c67b27cb1fbc3c386810e62) (q (ReplayFast.packedGroup 6 0x4c417549f184d60baa4aac7410f411e8e3d187ae90af215c309861f242107f6807818b9e5e1fd431192ae825f186495040e1814204bc320818b01c1066e9a393de831704bc25285450316141c455857d10921254500418b825e19042a292b3094a14b40c581771d7e07f46db924b1c7616ec0cd89f1148228b44aa8a171e3a17341db92ad0fe9066e51f84eb03362bdc98b8af4833728fc275820b0a82029c919921903354c5e33c86450a8244ca919c6410a8a492c2ef84a5087248d457b80a70416066c09584d7075a117491987850c361e420cdc19b0e0a1c247c586810c3e0ba2959c5df1259486609889cca35b1c143848f8b0d02187c17341fd825e07f42a485070afa11dc2218441094a0e7442449f5841627d2722c13126c534ce2fa85bf054e182a0fec12f0c8202840fe80e181c21524800844501ce039401a803300420ea41ce8e451a66135c1a3819f0d1e177c130904f1f22437431a9102a3572bb49f08b28a2c7082c8b845898cc6162431e51518416082452b513d89422eca864cf8106710cb631b86330659413e19f833b1f5f0abc1304e458a92076c6994de18d121822579c1530416377a55ec345065d2ade2e68a7a914f082c52845298c922eba196c22d0b8107f60fe812f1b6e229c320854524963afc2c185df13e6082c252852d031638ec52292b3275e10e42dd8a19076e165451787c9065a1d2451e852927be27fa453c1fd025e12942a28db70c82492c2ef867b087215042c18ab70ec6499c129892315760b5452b8209114d2ade2a0843927dd27d63b188a79f161f0c1748b9d0b290ec616a8131114e066a196c64f0b06178c9d883d30b8a1f543e685a483fb36dc0fe812f0c82151492585df1d7e0ec44fa86450b060cb484a89d2865b151425289f50b06191433d820b0ec61f0c2ca83ad065a13424fac4a50a8a14b40c58641249638ec2ef8ebf26a6179e2e789e6876336dc0fe812f0bce0ec235ccf2d0ccd179e320854524964acc2ef84a5275e19ec21c86450bce1ae4294858327de425452346b98cf6190492585e70f221f5c9d885df24ce094c49193ef156d179e3b18f8b0c8a480c2f39132876312942a2852d031619049258e3b2566177c9d78439076214a42c1843927de2af4325909514b10ec6320924b0bbe19ec3b187f727de21d457941fd825e12942a2852d031619049258e3b256607f42ef93af1d7e10e42a085bb0d7214a44fa8645147e13ac1d88fae947f151425284d1112228061ce805f078d27d64fa8a1b1402160c10585cd0c963cba35ccebf087228fc2c18de104161ae44f493b122ee48ea6f0c5830c8a10e46f08a150b9a3cba51fca3f13ea160c32385c31c89402609592028b7712542dd4e3b86c24f5a6f0c5c31bc24ec242bd1330ec6186499543b18b06151425287c10e821f4c71d912d0bae080c105820d053a215c4f482550b9a1c8491f83ad0762135c357812b05b20b9a71dc545094a38ea7e6d3d1235138ee3e0874123522e741754db7825e3afc25285450a5a062c9d78db7088200d401480211a6536de06a81de973b0eb409584d696bb48241754a4985b60d9419c45e7825613ac269428582ee458a097c12f0bce292456c8285172e14e422283ab075219f41058b9d17462d748b88b14973b179c0978285088a40045cb8539073a11dc33e8f6f0ec61fdc43a8b9d24922e9480793eb0b9a2d9a3c1c2bb1e71179e2f3812f050a40042228477090600d40108db71ce2085c7b79001088a00cc1d4839d09060eac9ac8b5d01ce00d411c80d508ee00849a28e710686374c07280a1087238ec3c190091f9a0d347c881db031d1e0e3c193b5151217445b250098a722e5271dcadd16322dac5d08a8f076e082c1108e3a8f0719ec80493d30f062b5a7e6c5e327623f348de50098f062b7273ac53917352d7631f82db0cba18f22f3cdb70bce04bc1428f6f0872400422280e708ee120c01a8033075639c4130892316ba2e645d3853924ae178c9ad8b9e96bb11dc2418e710872039c49180e5068619ec0ed818f067e0b4c31a939d1cea2d7429c87631f16082c1724f3389422b4a5aecadd16ba2b5a73acb9b16ba2e52738c5df227936de14284432002039c06a84831a7b1824960860e96bb19142e1931727612d5e16d834092ff0d448644769a35648fa1dec4a1172104be09782850ed234f409785e7274649241429001088a039c07284770906440c01a80330d5218d41a6897f04c236dc2be84eb16ae111401a900101ce098421c8b5d0d160cfc0bb8e71178214dc1de4e71a35a45441058ab896af2d6c1dd8b569c8b082c7974d3d825e34f414287689bc748643e34d3d850a110c0979001088a039c01a8a4904c234f26dbc68d0a96063c19f4d43893a2eb269ec4832206190c31a84390c121a24345857d067e13ac0bb853d27820ef48044a49850a25fe80084830886177c30447699ba640022f3c28506c2413c354451f8416082452443bd87763e5a097c2851ede147c344868b0bbe07f469e9001088a039c072846108ee120c01a803300420e7410b82610afa13ac1de9335028e05842f3897f077604bc1058aeb12f62b8c09b85531b7d04be6c18e451ce239ac6a18de31cde39d40978137053a03c40de84e30ed125fe2228021006a085c29e8445075640042418f6f26b20e7421c897f0416) (ReplayFast.packedGroup 6 0x2f0c29b8ba4a907196c7345429902e1a5a3f0ccf90fc250a4a34c5390a7a2e62a14ccf90a7214f432c8e6928524e9aa13c583215950461a3836d03060cea90dc3b724354e9e5cb8ad516222d8c10582d5076e527290dc5d11c1d46ae1b585f90d493cce594948323552c9e2b286a88fc32c9c79983bd0cfa0d1c8b785830ec63e5c1de867d17221f849da92ad162d45be9cb8ba29e6719f41a3942922de3ccc90d939715b1486e799867d0b063e5c558948515a545bea14867d068e1a043a4916f274e4f8458a4b2799f22c9c9eb8b991ef750445d64b2799f250a45938aeb28d22ad456a8adf0b060b5432b849d24352c9ea14942717562e5c59393e107761d1c3cd8f7aa84f082ca14867b0b061e443e2924d0b2a142c1db9426a79b455c3514f33893e3cca1dec49f077935461b593cd067133e62a585611aa233e45e654a98a9a134a9cec553273917662c285d8a94f2c9c9d58aeaa27f44fc3a482e5041651a4a5152478416491c8d450958c8a425452652558942293a28cc5d724aa14629dac67b0a724ed25cec5cd09fe1da45ce9210825f04bc2c852e18b0e4b829cec4a10fde4e143d9834d273a145aa47c67b04161d8c7c587c3291d4f6e3b18f8b0f864f6aa52c20b09714de61d69378a947468455c54a1a92647345714ae78cfa524c55993c1239a2b9a559c67d239a46845594f15840e3c526c5c5831b151fee3fd8590a54b2b5455a8adf093a12fa8afc20b254a126c105864b05aa0b943a287490f8a1ffc2ca915f0cd5527e1d6949da54246a2a4dc20b0ec651e63e18f8b05d60b94095862328f2135a856c20b05aa42b2864c6490c962c6a806c161169a40341a690c8a933081c5474d8b8b9e362aa4bc7290eb54f6e10593c927b64f52a4ad46923422ad2a49c20b27a952462f892490c16436430447fb8f8a1feaa46c5cf14b93c562e7948c897f192c78a44b9897e12e425d8fcc8c4f195c313548fa35212f4175548d8cce3cb48ff545d8cae517280fc379203e3c72a45d1ef098d51760a9945ca9134db4979545da8ba145aa43d36d2351411e82387be9bc7378c979495585ce255427453d98cf64f62952c2d52549403632784a10aa640343a153eb868e00c49f5542d868e50b2856c657215a4f7aa42c7e10ec5520e32b82d52159520618f9222a6ef0b549bb53fd84164ff2453c209114d1f8616a86570fc150dea1b904ea8ff1dcc3e3547da226058c01882e3209d51ee1a6817705a60cea9ecc43b27b137de0b48df6a8f30eb42ca54778f8246a2a3ac64f0d2951ce3f28fa39f464f7aa38c5830bb151b6104946ca3a7474c82749cf8cf6273aa37c20b255609bc39887c8a84f26845838b7916c60b5433d9426a8db4f7ca35d20723fd51a633e867b15d5519e1059465a54247fa97fd2ff04a14c061109300a3c71e442c191e2926724cc17354638e821bcaa30c2210b4d517e7cd8489250951763d184e8a8b7120c9308446a8b349542eb428780e20a1aa2bc4c726da48faa2ac5c5122150ce9038594a3db15340c491ec88b310ec22c533d826e4c928b7c43b0cfa2014933916f28653e5e21d83bb1e023e5c3cc81770fae4cf419f54538cb24672a08c3bb28215146105944aa89f0eec71d544d874e0faaa19cf950fa250ca2cbc3bb1e024db42cb544b8cf63d6c9795437803e00c4a1b5269856a49a2a24c67b0fdd511e3358f210d2d51162f0854f25cd510e2409000a88305dca0b543f9fa21d9aa1ecf950a2d50ee00f8031028d50e62208021286f051c8245435a092016c0d8543388763ca428c86210a9e175c2f092e6a8633e04a17c2fd067150b60e2917f867e45fc19d542b8c9a2dba733c1371ccd50a61b49346a84f04dc7ac46958fba205c34a4f9186c23e42a12c6790cf62f2aa11c481088150861da8f7ca83f0794357872104a946be0f891ae9b0f13f46c351458c9245129c6c54f27195076088817928371bf43595419826e269a824d0490361505e24f8f28a82b007c01a83c4a3b7185c8ed52af8cf64aba9ead13f0e924f541724ec18cfa19ec5cb4eb985aa192c17840459d82357475c80450da1504e15d8376a82312748ed540f904620e2a06c09d0046500a7cbc5371f2d50169f48338a7df50149f7540b813a00b48274fd79bfe3a746658ec31b5e3b3c14f82ef02d203cc7eb540982c20c42a03d0010902120c973540581be0982a01c33b067a027c9f453fb813a027c19e53f18c96192458f843b16354fbe1a393e9006e4fae0c2904ea7830d1c9198185068e48cc9e0818302c14fa617082e3006d4f8e04e809b03613e4619e833b013e18d47c84d3f9a7e4eda9ebc67d0cf62f0289fc7ff227d4f5630f861922653e461b08f91067a4f3615886a4a7830b6c1b486612193432418d4f8586723e1431e53b786c21a9a9dac8051f2a3ca29d9c53923414ec61ce8440a30b16142f1918523794ebe27584d8a697126c312934aa73b05dc19d5291a5221a5a929c35f05b6494a9ccc20505c94de624d84d0a6c7154c95b535b8b7a16e49acc4871ec54d5e2078458a6a74dbc1a89290a6974dec26b53478cba0b6c50bc347142d4d163ae837ca6574d5c39552298c4648a2957c6790cfa2f0a956c17724670b6c1b4833aa4330b6c1b48338a1bf08149ef4e3b8cfa437a6dbc75b06f9285e19d8339030606147c092529403))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6426b83ad15b22bcc0bb8abb293a2bd45e0853929352aee1058ae515da2be455d897d0aa6128429c945c95e7152c1a3833d174a06c256cc189225d1b6602281a505c20d1c0cf857b1bbe0cf21c7c5711d7d01160d282e10c7614a42838323068e51f42a580471dda0cc419981d50ae2460475f80e105520adc159838f032205040d38217008a2b620d2c347008e14a42828507034a36140c49425167a33e4579833928160c8ca3e88f103b215ec2b881a10db2007c6efc26105620a9430746d98a96022c7cb8f1727de098410b84d707360a3c1588d411afe39846ef8e5d1caa320472c8e6501e206fc23a806502d2138c1fd86d89f2f00d40f883c71a82397422a8e5695e706240c18323066a0dcc07382b720021b461088af2834b0d1c36885290a0e0c8c1a38047285a060c0c4833506e6039c15482b7056640040d28cf8871f0e3c0d84eed81a603441b94e3384162bc267cd42517822f2c9b88bb6967b082c5728aed26e22be21c7d10f09ad06960c881a5042201165798b3d0089011e294854b068e011c1c78cf90c7618d417084d3235609840cf833c99f3152c1a3838f067633e4319819f09a533e61a38339281646ac35382610aca009c8a7438f8c82152c1a3868f06d20db4a29838f0c7618d417183311ef618040b3856503a640046f1438f8a9619041c784d3033e0db41b5854b068e413c8e980270d3e2bdc2be438f871e152c1b4836d27d6059c67c83470c82514c3478633094e1334300844503a6361419a8de3864637fc7768ee51d7617545968bb702a627326c2c54b068e413c00f9048871f152c1b4836d27d6059c67c84d109b218cc2538445233a0c8c6ff8ee51db202641c7819f00ca0d1c0c88f77209e38cc72f81e121760454026941a8c0315f430086a2978715f434ec565229d011e34e86350a521414283854b11e20d1c02393e327e5011e34e82e10c6a46ac13085290c82141c2a593c10646141447883470d1e050426782170ae2064492493cd0d4608e404d88b70c06082c023469d8a52141c28288f1068e502c34e857122b52e9602d910f078e034c6c246d1833e0cea34ed411068e502c29485050a0e23c41b58af70da21a7259ec43b114d2bce7218e650baa396a34ec36b0a0a152c9f98571229e18cc32f869d01c2122c7de84d68da3141428388f115e5011674c81e30089011e71c8e4b1a82390c72b81e9008e1b4257bc4930932469a579c36b068e502c9f9819f0af615c48a7865f0d3a413c070848b006a0f9a56ccaf5165a2edc57989cc8baf160c2eb4ab38a723e924f7cb5516be14e480647e1892a10d2313c5530fc114a60ed8ab30a520b6c1698627286e529c89f853713dd2ace559852905b6189ca1b8ad90416512c29e949495b314f49ea4ab38a520b6c3138ab3286e2b6456a4ab38cf643249d98ab08a53189c5598529167a378c57b853d24692bde5e18af6967b2e946f189ef246914a655983470c4e2cf46f185291f2e2bbc3229235114e12e2294c627167a19ec294853727b514a63138ab3167a378c33d85290c8a52949054b458a9e1f92294c20b27aa14a425c4b3d8b062acc3138de3167a2d1484a8adc968b189c5a290c9841614e49ea4b458b062e6c1058645246a19ac3fd87f50fee17343e087d3268a2d8c8d482b9092a183c2f0844f0bad2cf66f18b45167a3e0e29c923495b34eac5884ab38c4e33e48b78ad91566529c33e85372926528a559d16f19f23e0c29b8ab30a6e19ec9ed4f838b0619ec95294930416432425c4ad9a2de189c7c18ad927562c527c1cf8322df19841b48a169f07189c67c858322de14e43138cf90b060d1c8b78ec11f0545be56a820b0ff64ac42e18b11172a422e1b48fb69f074684a2487630f221ecc3fb87d70876283c8968b1304a649249c6833e9e67082c9b286230ff52bdea498af693df14e45cb47e189423e0a313c7e1289e0b6c169863b0c4e5094a1b946922de3ccc2c19451093e27bc57c908b15755146a288aeca2df2b6c8b18b168c4f3dec9eb946928ee189c799caf517822cb41dd916e8c4f160c799849f13de2b943138aba93df082c1dd89ee9e672eb424e8f32a8ef4f5c5c88adb17462c5c5cc94278942509aa39c1db063d513e0ed82db0c6a50e618f86728c4f0eec313543785c618ec2a5834703124584298855f28714fce2b893cca73b006c0a393e2a72f082c9f9516fa7c247bc7804f7b8ac245824f7d4871e011f863f089ef284a0d1c9cb8de328d23dec1de94251f2e45ba9cbd425068e2e445d38de328d24e745cc4de3868e152c0c4943693df076c1a3948503124abc4f78de3272e512e29b944ea72f2e945c793718a724e726f1d2af17564d1c5cb49efa90a06249578177068e378c4f78f9715a614e41058681276a1d249b849efa90a05dc9cb89eea74f197473453978aa6128429c85170f6651224f7c4a1290a06240bb83471f2e27ba6f1cde317162b7c1058f0b8a7a512a6f1d2af1bc63c2c9a3c49d266b14f49cb4f0b868e152c85f8ad5167a082c785865d268e2a1c734834d05762d8c1bb83b728ee1d6a785cad504162c449d38f0b28e5378e5778b9b077614f424e820b1bc53c2e2a7933493df160c56e8e75293210ec79487af0f621f0c8d483ad076e2dac4f7850b092a11542178f6f1e1552161a3854b286d50f6a1e88049787) (ReplayFast.packedGroup 6 0x3b0c31c831a83f70ac40fd928099f316cc67c515d836e4572111c067044515460328550901f0a8c4074feb80ca3faa8d0c23d253d4606203804100fd27c63ee87630eb63e2c4f8837ca2fb161c7b1516f80a2022a2fec65f0bfa1a928afc53d28410f1602f83c4a00b04248024d518d4a0ac46a8833d024a063a8aac5f722a9456e2b29102a27f0aac8db4ccb9b5e332c0b48dfea25f0274050853095cf371c66f8ae719f543be2fa860ea19318cc31a8128a12b0d1c04e809f01ae036486e940c81f303e40594e3b8a6e38ea806c6f90d852bce3228af28b6316c431e4fd9893e131a761c6630b793af601b8185280526c697889b09d7706949724d619cc635841348ebc9d67027404f833e9c870d34a094d4f9d66353c7214d5f9d763b0c1338d5e9f472e743074f0781423c1a7cbc05301113e0e06680d905a13c5e0738f169eef01540444f3381c63f62796cb9d21dd3c5e06a82d09e0f0e7401b4eeb821e055a772c2cb05193a0e99983249d03124c6a14e7599963b0c1208e9c9ccb0d1c4514e618c6e14c2579d2f115e5350e15b85fe830306040e1812895cf0fcc67441878a8e12b40c381a50a8e2b9c2968441030e3d721dec3bd1a862e6272fc823167a22026f1c6631bc618f272ec03d00fd2cf659e8c81251238e272cc3171cab048c31e4de385ba378a5cec0d301aa17fa59ecb9d1679378e16f80369bbf17fc3074d859046220267cc2b5046532ce322944684af0a8412b4c0780ce3c1a30bc61709812e9658085e315fd2e76123823b19291a767c98f450cba0c7a313c69d0c4d2d7e6678ec504823a825aec54d1e2e00dc09f84d2967b3a2c9448cb2966f017c0a34b078a9642fa08dc11b023a18f24cdc99b1d1609146594ae78a8e14aa4f7cfa326dd26de29c93849363191c5da499b8486093464a48b189de484a451c54b0d1d227656f8ac909ea25da3d1c89d0f4613ec2768992913b2cec59784f5132120ce29e8e748c4f189c5a1469d8d3a13bc34e84fd1325111622284ef09fa26da3d1c98f09e22cc236cc20b16b91b4624284348a5314a427784fd13751a7659d84f7132111164d684f717150e3e222838f09f613c45b94627969a13c44cd44f989f213fc4d546018c96457a2ddc5bb09de13f44ba45bb95a613dc4b94529971e13dc4d8444b893e14dca1e4445972226cc27a8b68871f269c27689bc85c32b6c57284f112f901160ed8044808f195c250843b0a72154c31387a30a29011629486410a960d1c0228665008e18ec169863505c20b6c1c784d309a2050419182171cbe082c2dd83c7089600a41ce84450d1e2b9c8d5869d0c0116ee2948045008e152c31d838f09a2134c33282db06460b840a082e3077e3d742208ee5092a3b9c0d3844d1abd112e44e8833114622c43258b9c871f011c16d82d3008a14a4282838f0896529c29c913e88971b642e6866d1e5a1772023c44b13de14a402286410da207542a583470d1e011c2dd856b090a12540ec8a17886a4e3c7a5444b93de14a4022916f0cca0c8c3688eeb068e19941918c070a96190434785cd0db216ec24a85651dce400477293f1089644ca4f7c529008a14144f780478da24abc50b866d0fea011c3ee85391e662baa55bc53916f1011e33687f50f82160c8ff820b008e48ec7c18ac8942f1b4450b85cf156d2b9e95786d90b9a19b43fa87f70f821774a538ad98a721d8a36cc6d9142f14e450b4abba9262b3250bd23515cd27be50b80450a5245bc36889ef0cda1fd43e085dd294e19f429c94a0942f01142e689efa2de1a4429485050da2011436c853915cd1b6656493ab160d17762c1923a83fb082c0fe4047a4762b42022c5290a960114023863b05a618d417082db09a613440958141075a467410b83231cbe22cc9c38ee5088a17741058af48bbb10ec9238aec888b06242984047808e14a436892af27d6152c1a3804503aa1b6467c8583167a1774222884309b2361431983ad02ee285c2ca834d0f921d7c1bc89ee888b07541a381a7033e3ddc19d904f1a8e0d94013803515ee1114741844d1d01177632086d127d607540b0854b068e1a3c2ee83231086136472f84a700c211141e382170b7607c42b584891bc51b6602380450a52152c96590410bb91b461a384a50312413c01a86d88bbb0d1c0ea819f22fd122e80a8430808b011c294854b068e141ca12804505b62aec6c28177031233e42c18b3d09160ce450b82530c66198c26b9479075a1f5440c949d0bba1894368918508762ef2559c53913891b469da8bc489170d1c02282db0a522aec6c2818306ca141428388f115ee0cd41a68047284a062467c8b3d02ee4faca05854b0ae2453c24584d728f20eb43ae949d0c320de459b8b4d16aa2d7c2a98ad8891703841a6942505b633e459e86330c6e129c4f7848b06f20bf43ad87590e823c7c172861915661a5c2f086d095672acc5e2448b85b633e4a1289ef06f21d6c3e087d30fba46a49ad83e70916178422785d69577011c2948045033e2aea579c64d17652b663a188170f820edc8d44abb89960d1c16d940b0c82141ca1285050676413c19f91d306ce0d94013803504a64bb457b86d919f21114283854b068e15c48a7848b0bc251c43ea8b3d28f11b662a58ebf034b45f429840458a9614a432083470d1e011c28394250a0a069431d82d3008a)) (q (ReplayFast.packedGroup 6 0x31a4077829d052231b462d80a118c6026c612817d889a181463240ef8142318c1c9809d18a611c4289809b184a1664048817d087a114407794f518bd05f60dc8471184e31943bb8ffb07ba13742bd8c6681df196c0508c6301363094017801b08a2317c1e3867107950296619859917a601a4050809b012200bc00d809f013a237466391eb185e200c6ea80ef18a6309462c8c6918c6144c14d84710726309c63280a50f1631b422894eb18be109c1e340a58536144c3bd87790efa1c8c37e86df222e05f405280111ee9309e03480f12119200e67280a1013e02742a185310c760d02077ccc723d630bc2cc809b0056027c04e80ef187231e4658829b10061d9c7f686f9231642ec64681910326410c6274803814233cc1c9846b005e006c1eb83ed07e60f1c67040ef8cb61664050802f0036027c23884e301de32bc14d880307ba0f6c1c683ed19b652941e44803813a028463a809f195e026c61a87671fda1be48c590bb190e06443f68c4881df166404d809d10061d9c37c8c7301de309c08a911698e7027c04e8c71022a32a2077c59910063fec23881bb00d2024404e829b19a23ffc07780f118e631dc90f8cfc985f028466b809b185e196c017801b290652941e4845119a5334608a8c7c91bb2374663c09d013e2d5a46ec8dd19560c8246ecc331282027c04e8b57119632e465588dc99730d446604cab813e02746554c3398663eda655c343067930ce61992231276028404f8cab198e17c42ea8cd09953027c04e8c7118b232c463ec80320c6445a61bc09b18fa30b407b857b186d31f607780f10af632e2619c5f101b200b47f285be985730ac63e826b19512f4ea778bd3186624ea672c0db01ae15aa656c0d901ae027c04e82fd259130ce0508ce529e253d447983b719b12f4e04d8bd301b2035c00d809f005a3fe47d58215190a30cc95482829867026c619809f195a09a47c18877049232d27fcc59901b200b41188c9b003653b404f8cad047e4b547fc870aa5ab027c656809b25aa30caa77d4ef0b8e1714a788882a9eb00bc00d83cb087653ce8fc8928a9e300bc00d8495086a530421954ef9126036400d802d0466326c11f94ed842a3212a75c0db01b2493484d85fe8e371c6c17454e98bbe42faa73c67b0a821f72998d23f0ed21f2430c93308d731ae491f54e58b9e3a426f0cde10af9538e1dd923ea9c31904a6fc9830272251a81fd03f05891cd6325873527bd533631182e4a9973f743d24b91a99a2e4431f81db06523032833d067270d2e4632094cb172213f40988a1ca9bb1b0403e54db8b024fd2a6cc58123c9535e07a9180a9ab07c47834b918c7e19045c88139145d534e09b8a24a9a318fc3208139173d3d4634286831ea1533e72086089ea312547a890a0a99b5334a6894cea99b18fc32094cd1721534631f85cf026e26f2a67c63f0c82259454284fd152d533632085cf1509532e3209169929e04e44d545db8cc60c6a28cc5190876176c31091688a3310ec29c8518a8c31954a3054c99d42380c1778ed09f0b071c0e08d3e866f0cdc2928f84a7330b5432a82212732169c3e5873ea98f14fc7ac54c58cf6160c70d54c38c820d2c8854523840e47fa1d4c3a90a46111a72cc313062e073c72c8160a27f0d841c445c1841604ba0fcc63d0b8207e41598307860e08c2748c209025d3906244913e997f390465f8c8e9c833904120823d1ca5390672082471d2153061e58505078d07f632281fca97f19042a2868ea97b4b9c86c8f9a81f3013c07c50478a6e127c2c183bb0b1e10ec82354bb80be13428fdc4a123f552e608c811d0a5952de2a684d6a96b3b2c2cf8e92a9672ecc4e484f1173d52c614f82289ad711cc6b554af81da0202a56c47907d13b16a568e631d8a08ec75054ada95a092411f8e8aa95b392c1218e38a45f0edc2c7481d903a48baa55c1090af9529e29f87dca94b141c7c954a38042022a90ed21d01d151de01f9476a94309340425499807e01faa4ac23704660c0c0fc5493807602a2a43c11502ad521608a817a83db12040f64dc99b9e0fec6e442bfa07e0afaa3ec3c70066050aa3bc24700f951762708500a8a7106c1f15451807601faa27c64b0c922c12a25c4772761511e053897ca86f007401983c69f8f025c14882651f8d50b674b82ef1d9510b6082842ca84307d41568230a83708dc071816480a301440a3541188fe0e8c1f5540da2520f5ca05c00f002a08629f9c39d28454fc6032806705e942662ef9098a7df150c2b0852c83170ad411b412f83161854097418b831619a23dac1390a7e4d9a2ddc549092a4c621d5c6370a5a14c41d5942285c316ec17045598ab205ec37c87b49ce3178473853eb8a824c6a783c0611e0d4f8e2ef924aa09b018c826500d82f6403403f53db9d6a0faca268035060608d29d9c1bd09be3baa9d5c47124f14e3e23284e124f14e3604f82ad01d14e1e235839307a9433620d90cc8dc700f43715371836a055a85ec1bd21791dc63ca8770a6cb3a741778ecea68b03cc04051a7869a469a978c63b067544c631a8633031245841a39130a5970624952c34706754a7e41188e6a51304e490144e7893a139a91dc3f51df535de038806f1d2e138c74f4c3b9ae201b40358d77048a30ea8eed1dd0ccd484e2ef82cb0c15474e1299470a34f01c4037806d0cc6) (q (ReplayFast.packedGroup 6 0x1014203883717b122c61f6864107860fb460c8413106e2f42449c641078517ae14e85ea847f08fc7318ea1047a333a11fc893048a08fc64048939c72092c64a488d92a604dc510488793362d7a183c42d014904566d1811518a209046cc4115860e090c61f40a5997e221c0528114910f32fc124824b047e324a441c64f285521fe1fd83ef19c521de41b861090e3040c04748378206023240ec13927763d62301c64911610dee24e84ef0985085e09c94c681af04c442b402381ae033443881df068e027c04e833d01ae033443881df0a9600ac9ce809f01b2027486e834d042e1904451860321d6006c8ef881d209204ac15c802310063acc16986350d4615c441b893306f5207604d809f21b5085e00d802d103a483410b481d81ae033443881df0046199444181a9103a200c191481d90e2027c04d8283110604ac449881d013621fc446888710ed224e2e78022910f19f429c820b13e23502441c09f01360a0c06b80cd10e2077c2a58023005e006c04e90490d16428430883c70af6136444988870ba6220a449d0270045221e04f809b0506220c4178877110e13ec6af4871803600b404e91e703b6085c4498cab26660e0443848ad8a0a210a438c0d9019a006c0168f4b04622cf443848838046173c441489383b6479c01183870b9e21c600d802b0286026c42a882f10ee04c40538d0c906f035c01581670142026c46988371a6222e240ec81d01ae03340ef809d0142150c298863b11b92076017801b03b647f484a4695903a1f92257c43b28b21452197c02f005612ba183c245049a363a06dc26904ce35f2011c02301b600bc1838f6329060faa183c02301b600bc34a83071252150c8978f630c7612548868eb2860f224c46288b70d2a22b4183809f1276036406b802f0056006c287843b11d24254438832f11e6125488648e9927619ec077891b284e232a456c0d9005a027499988dd0c6a18e44564695860e1a5246ec3431d650c1e29e8539060d1a5644985f10bc21a5449d4871805e006c84a8871014e51243c3845b080a117234ac9410cf6246c327869520fa24a234ac0a1013a150c297854f0d292316449893b0cf6008c050809d23ce177c462894111ba178447491f90a8614bc483891b0a9e14f4a3a48e981b2035c017802b0036027c84a8abc91bb177c011802f0c12125486548c581b600bc2f88609092a3d8a456c2310b71224e01180db005e0faa433c6350c7216da3bec1691b491de62008c608047008c3be877901ae0334433882505ee3acc1a381de90cf331c3bec77d0ef20c7a3bec0d701b21de404f809d24460dcc339863506811de606b80d91f56027c04e8cab06c24b2431a8778814b0914126824b1c6d008e05288990496093412280d9019a006c04f802d013a219c0118b570efa0b441078e3705fa392a011c0a511320914125886701b6036406b8023019a006c016921d0642085471c4867813a4ccc655836111960d344a082d50ca23c8a430c4a10a2d212e2bd8f9290070b6c75947b78b3e33ba3bec09f013a0b6c7b4477b8a7a4cb23bcc3810ce51dde615877718520994616477784ce09a463f443d8c6a4be21accd050b1a34420bcc5430a6102960bc80a4860f53cc483417da58218220bcc0cd00363d2a077c09f013a0da45ab40a581de029404f809d05b63da40bc8bd30b3e006c0168217014a171c06c802d046621dc1058c7a82f3006c016809f013a0b6c7b482171246036406688ad041608cc44982d1022b218463d40ef814a2f4c06b802b003600b408a80ef0b3e23144258167112608540be8153047e3152077c0d901b617fc06c802d0472028464e809f01dd045606c802d0472028404f811502f23274077c0ef194e166c49741798d22035c050802b013e167c462817d02ce05e4425815318b2318c636829908d60e4c2ea85ef2742461a0bec59f1225045608a859f1226167c46280d70142026c015809f02ce05e44258153184a3164631846b07260f5c3b68fcf0e16090c0be8c5a822b0364016823901ae00ac08a88c51226059c62b8153109505e62e88892822b00ac06b80d9005a08e408a816718ad045606c802d04721a441838ca30d42045427085711941045604f8c91013a31bc64b829b036a04540508c9d0d22035c066843d07da4e1c3b3876b0df21d4c0bc835903220dd40ef443d8b8a23a2183c09d18de06d40508c9d072611ac017801b09c6144c2ae87b71ff60f541f683f3078e3262077cc910baa329a052c0d901ae027c04e8c33014a03bc31a8663259103be3bc877701de02941a68c330b322f4c06c80d7019a006c04f802d013a0c1c31c92c9255e10f484d8fab0ce6085486e8cad1ed20b4461b877b09c6234c433890d0a763e923bdc0a1012202746798c79191a328c65e846b036a3be221ec0a1125224ec48d84e3087633ca183c0a501b200b42de83070b7a0294619843c8ef3029461980a1013a150c29886330c6e18ec2de843d995a53c433988990ba223ca077c0a1013600bc00d80ef087a3094631877723f2114462f94f107911dde6198ce4887b029461980db01ae0284015809d02ce15ac18585431cc23b0a077c0a50142027c04e80ef18e232bc62c8cb10a261dda077c43d01dd1dde06b802b02ce028404e866305fe0c2c76186370a6619cc494443d81ae00ac0b040ef97a6) (ReplayFast.packedGroup 6 0x340262fc11f02c131666808c539c62340a627c3ef1a2201541f6808898930f5c61cc59f1a3924ce0de81b91266340261bc1012336308c6148247007e30b2619c1671a0130be0e292a8985b03d404043cf82020f3c24684eb185a10bc0464c2d80aa3d32615c0f7091d30a61fd83f707de308c613cd191e923442612c2b10906110480080350a424acc1304c1f84ca408a60dc3011a1930569ee808a982718ec3198bdb0b32166ca268d12875312041d44c0fa842302617e8d0c980b3d5c6894c03883e023a198c33106563c22600c09725ad2ff61218d1c97f703dc150824107f635aa5fcc1c71a352fde92f8d1497db16741218bd917d3025c04a8be59a122f8619a8d0297b30a4c03382190e6607840f482631f5e3422369c59d17a21b4a5eac1bf036e346c2938d0297a7345c2cc829317a21b54232846908ce344c68f8b5f1a352f46001800d1fa52d7e2cc81c7090a01c42d98d071a3a0a4c12180230bea447c0748d170202308c2098b911a2a2d7c7ab4b918132118c36a4b5f820215c421b839b28452af6680919f20b127c6680830b02cd251668e873d8e7a09341248c230ecb421c682473d8b360fe407b84650e7a1d941eb473d81ee0fe4232873d0f1a123a39ec38d1a220054004829701ee1cf416182630b360fe4362870f0102089c6118d0700aa424468282651f02342239ec3f901ee1194879873c928311cc92c8d1e9267444c681492f83660592486c5a3071a11cc1ee48e991d2337c1fd8ef691d30fbc1fa8cf491a7234c13482651a4d234e69082671bb922c65a181391419224e4ac89b490032004098813713d520064b9813912890f2625084ae830346946dd40a98152372c2288d16815311542248d1480a30b2c05488e90c7e0b2c0c0832100a220044894051859618fc0c0832120762fa40288be500d62e4427084df17fa30240e383c8830318fc16583290596060460288019e9210b40438abd13e21154601418180a22f940358181172240cc314862f17d20c5427084df038a2ff460483c9890a0f22028c18100a11b3e2438cf90b6600d41f540518c820142054c63f05960ca40548275013622c40c08641058e0b2c449890d17ee40cc5f488d30d9e125440046cf82d200fc3428c0301ea1b3c602857d11e646dc232807117f9234e0b4803f08c2124c60180f511e63014367c0630ae2302423388d30d821b3a469cc09037a043c04b86e70f7a3bac77a829b05320a746bb8bfd17f2303c2438fe89127069c4a948018c8230341e1858d17f51b3e320949923020fb41e18bfa81530b2c55e889301520b3416582631002064431f864106520514469890c815324bc07a8893116200fc31f82cd0596098c1948abd126602a436786c50102092c60649338c7e0ca4320819103be0514486816903862fa2497c893116200fc31f86410596098c4978329157a300c0768c0d049652bc36186cd015206440a28bd1121924be449863f0c820b34165826306522af44008191125e0514486492f97c220040c888d383264ca45f648b191620b2c55e8933116224bc13988d30596250422a89f18c7e2d7a499c8b1125e09cc4698641126627c25e8c16f179f15ec60249f191620b2c4f88abd8c7e0ca45f049f1916224bc13988d30c7e0b2c4f88abd08a22d7e1948bfa957b18fc1948c0093e318fc9d483291805254e02b814892831904499c061079524be16586e291630b2c13d86e38c7e4dca369c2a1048a1b521e4c687059a177c7f7905d013647820c0c63f05960ca40c088b1003a0b341e480ed214a2f821e4c02500561b8c7f78181116244645f7803f04c600cc00e84610c820514884819117c2124c0548c030da61e3c24783ed080e0f245fd46e3916244645f7803f0302045c5f48025005600c4314862f0c820b1c13180e5028a06447f481a7062a2fe45f0823101da02a45fa86cf047a0bbc38792e88303009401580310c5218bc31f862d059a0b1c1658329121a2504499812917d21b8c074818103960c545fc823129c20bbc5fa46e3859618fc194911917de1b8c602857b00660074320892f07922fec2c68c0c9267047c0e1802500563fbc23082cb0c7e0ca45f688b10dc630142bd8c0301ea018c08686850c521a1c16682c71265250645882cb0c7e0ca448686e3180a15ec60180f500c60434012802b0d0a18a434382cd058e05a45f4811f2126070c5f684611267077c2b88191279a06c413a8bf721ba3f6c5fc492f916201cc019801d0c82177c49783cb086524be2438608922718fc8e3490d8c7e0ca45f246e391624464012802b0c5e18fc320862d059a0b1c16586e3092603a40c08329181a2fbc5f2824b02de241e4b1813912851b8e275810d00660074342857d038e1b8a479c0f521ed1b8e31f86410652077c6018be5032203d40b786e307962fea458c01d059a0b2c45848c5890e0faa45ccbb30b9e2a4a458cf4b11d1224e16683ed116223cc45c8893183e305460d8401011e2f52449c8f31172224c60c8c1307fa100460b842d17a1224e1f68892917322e447988b107da19041e18c14917322e447983ed118a0f8c5e848c5920e105445882cb1189241e47983ed0c820f0c60c48f38c7e0b2c19488f3081a3032479c2cb117223a631f8329179d234e01a80212381231631f8329180a15ec60148b987da20da458c3ed1162)))) (q (q (ReplayFast.packedGroup 6 0x1dc0b0473384824d12004c7151fbe1dbc36083d70012020a182c15f1a19056604b82650e650536082808c81a33f3c92e407780ee308c0a683ed060a344c07280d117f101de0a680771a2e0c1468980e50822101c7d78d18829b01dc68b814d060a344c2318cfc829b01dc68b8425029a056468381b3079e07040e28c231a06343c04a829f0daa1d5e1228d1c884b03d4669414d8b320c14689814d1846109420f8d11060a344ca088077015110961828d1301ca0fa20a6c599060a344c03b8d1701ca10940a683e522f60e6c2aad1a51a2910960ac8d271a0d05362cc81591a0e109468c814d1a3a091479180031c6d10961828d1302b2341c0d9841d1a3a34441228041209a02646ea43058eae01dc68b846502b2341c1e781c1038e07146118d031a36343c07a84e3100d01de6698d1d02b2341c12281c3038207146808d031a1e0bbc03b84250aaa1bbc7af80071f9e1b1c4078599296101de18280f31a1601dc3028d1e860b39540ac8d07048a06cc1828d130b3e1004a068d27853e0714687430582b2341c1228e5503662f6c7308d1501323da46938077029a347c0e28d0f1abe34049ac8033060a34326afc29f05de20342cc91b09a4f398468a809902b2341c12281c71a3639540d980e51a4e347c7918d191abe40f47d7ce091a21357e0ac8d0700ce06cc3608d5f23893c8e0ac8d07048a071c68d84151e453da67308d15013205646838245038e346c72a83ed084234640a68f23810a1b0436286e7231e343c0e781cb1a02340c26f919126e139860ac8d07048a39540d98f5707da108420d8d1100821b4c68f8e371abf0a4c6af4e37829a0564683806703663f1404a8d030392072c71b46d3848a0a843694e5581ca071c68d847108da344c68a83a3088138de55e8d0e9bab504468a4dcb8d12184267cc0f319a70f3c61142c5852e0b12407c07d010603d420684011a2e344479f8d12884b070c0e08d011fc2340a0acc15901c6334c6864159879e05620fbcc091a1d05660fb8d1f1a02308c03b815883ef340407181f7046233e41768d13079e308c68681c1038e07148c88d1b1a1e42f437486f11fda1dbc21281e103de07d46828d091eea098c13291cb1a1510961198cf90b32344c68e8471080237720acc1c51a1e071c68d81c11a06109407181f7046608c40ac859905da347c7f086ef0f72203a0fbc1c5038207dc0fa834097f33c3c0454425884a340406880e317f2308c7a5801f183608c25fcc4251a02038c6868dcb06024c52212c0e317f20bb41e78c23084a01dc03d8d1f1b9607040e381ef239e464468d8cf90b32344c85e84e308e21bc43b783da97f303440718231003e07bc7a58dcb1845109668e8c230366038c5ed81c70496346c6828d0d262a0c0417e82f905da0c0c6808d0f0382340c8c88fe10dd21bbc37c8755222e05fc8258d150a1e516c68f415981c608cc68e8cf91a2608c41768599036603445fc8425184610040e38d1b08e2306c68084e31bba3d840ac4425884a34725fccd1917f233e468984dd12c9372e682824b1a3905360e1919e80ef347468680e3029a341c03b8d0119a70c046694c1388e611a42378d131a2e34542108f56829b1674122814d0eaf070c680414d8542071c0e28d1b1a1e0bbc11487150eae203a03bc1c51a1e071c68d869308ea34340a6919f0bc201946ea80f500f2345c68e86a91826372c3ef8ffb1bba01dc54184211a25377627183da9bab071468782a3038e346c34984750382340c04a81b301c6032c36f87530eae17b42cc823723b20bb48ae8d089b97071468782a3038e346c34984750bda304e07280e317b6166460994949b47003c68483dd0b3247626ccd421012e34226afc6051a1534c617682309a4f018c150859d04321ef400394dc998f01c401180e923260a3c15982a91a12341c68581e9198e089c38a875721a2175467ed3931a2933ce23084791a2e104c07a848e99df03d48264ce59e96308a670c5b31189335e0838d0a981f008c66b8d0f19c2303c6844cd7852a0a8c66b4ce185220a7466bcd0b1a3e042c23e905a99a708c40188162984f041c84943cf9a3a04041e78d13011a421c20f8358879f34746138d19079e345c409908706b1309e68e8101084b10b404690871a2e10946828d130b1a0f3c6134cd187da10341f2839b1a21331e011859f0b3a344c83f8d1e997f16646588d17055a34241538d0b056a347c032828f23a21ee42f68693197b15cc68d4cb1855a342404b82a71a160ad468f8065051e039c07180f708d21b7c36b87570df217a42f685d50d221a4c68a8d1b0ad6143c2938d03232205fa008c1bb00ca0bbc6578fff20061c3c008822a995f002c0069296995b0a3c15382a91a0e343c0f482ef195308ac376926484af11bc12b4ca39a020c2c6874c9d852209941614c9782423952649c37f03a53246148826504a932362718c3299033f746048f271e22344c2cc83db0802347263fc4691a2d31ee6868fe71a0931e679d8d1698ef008c68e4c7580d6040c0744c7387f60ffc68b856f1a3131c604b829b1ffd31be05e80c708ca118c23384691a26345468d8d1f014250447208b5f1a1531b614982991a1641846844c69817a031c8cd810708ca118c23384691a16344c68a8d1b1a3e2d7ca084c6587463cea1d0c3a12319318e6868c618602) (ReplayFast.packedGroup 6 0x346c68f875320950c060338d0105de07a41098d0b0376025c03280bf00660094015807704ae1c843a88fff04b20d742f28d1f055641aa109c0671a0206ec04b8065017e00cc1808d150426341c177830f04ae3ffc231846d197a345a187c461090a121c8e88d1b0aa2347a109c2131a06049c09280671a0206ec032803117b616b418780e708c21214243823923a2346c68f82ed0aa31d54825430f97b6084c6818125024e16b436a43018426340c093812500662f6c23f830f0602341a187c47f0426340c0338d010376025c03280bf021a00cc0f482ef04ae1c843a88fff04aa0d5c1ae82bb24be3f2468d87110aae3d7c90042578e1e42cc92e421380ce34040dd810d042605fc28785b5021a019c68081bb042605fc05f80970a1e1c4c1878d0705de154468d806500660fac2cc825716be347a389c48508fe346c2898d14861f02fc0338d010376019418791d10f7200cc3898d1f0daa16647b78d150baa17a2632d003189f0bb411a430f8066118418787138b660faa187cd1f08de16d2109c0671a0206ec04b8065017e1bec37e86c50196030c683830f04251c3661186ffa2363472187c2b51a3e11a468b8c1308c2019c0198d1d1e763d8c61183ed233e5282109c46100660094015807701d20fac2d98d1f08d2466a061c6ff0eaa1c8c37d870f03d20bbc7ba82250576427a033c0330426347c3898c4f0186084c68f82b51a0e019c1588d09003a034c1558d0b0e1a3f24176830e8e1b090467240678186084c68f82b51a0e019c08f8d030556342c67c8c7301ce025405f810d00661c3438786f91cc23ffa389c0c30426347c15a8d07056234240f482ab1a1633e415b8d0f01ce047c6818123024202fc5ed85990b52344c68e82431e121c4c11342138186084c685811f05520a9409083408dab00cc1f543018b5a0faa109c2131a0e3434180830e84272ff467c82131a3611d436a476599f2168c77c87648da71b4c68e4359810a0fb47b1421399f202fc00e80311ad611a4239846f1a2e344c68a90cd18ca34446118d1d22360d64364873b04260b0a6b5ccf90dab334c639811f1a06025405f80c301ce00cc03b86d51a26168c87c880c8dab0fac7b1859907da1b52639c0c301ce034c08f8d03017e009401580bb018e06e40db8d1b1a1e3d3c1e78fe90566347c6118d0b1a0e09046138d1318e635aa613c07705ff331c68e40c3804a00ac03b82ff01d2030c68f8109184e4fb46854f239a2a1664a084e3782fe24be28784468b6330a46b58c22818724bc17f85b11a1e048c090803317b6350c2cc85a91a26030c2208d14818738dc015802500ee0bfc07480eb0186341c05f846b079e466c61486ab184524be015802500ee0bfc07480eb0b62343c0618d0700ce047c6818095017e043401986a11a3606e42208d1508da24ba71bc02b05fe030c6838c6d9c6e3472497c0cb0dfa445a17fc2ff01aa16c468780c31a0e047c09184251836345c23d84770a6624bc68184251a2e11dc68a847b1a36144c23c8d1f0b7e341c2128d1708f2344c2d18a9a925f1d5c6118fcb1a190bfe2d88d0f18da343417f892e98db31b424080e098db047c6818095017e11840618d0700ce032c37e8c6d1a3e3ffc7fd80d5021a007468a91171a36121423d8d131a2e168c1c9905307ae308c1f6808a98db0434244848318da346a784c1b7017e04340198c011cc305fc235850f1cab111c68a4e3780ee090c1228d0b18ea308a636d1171a29313e4628d129893466c0744c1b804a00ac03b80eb084a03a423e8d1696af167468e45b1823e0d3409080310b620d022dacf6f1a2916c693e82608187306c06145ad8b5a16d431e430f80ee059214dc0310465030e0188230817f02fc1478031046202fc0618d1f054607da0fdc29b02b5030e05f828f021a00c4061847d090e12242418d171a26346c68a85b104720bb461481fb1a02138c85e829b9ec24e1a0fdc031017e0a3c2d8823917b6047c091830f0616343c0fd829a8b63030c2438d13090634541c984891a3611f468b80bf01920434019801d004a00ac5ed85991a3a0fe41eb87670df24fa488b832b024e340a061c02b051e009405f8033003a00c45ed93e9018608cc195c5ab0b61030e019802b004a00749f480bf051e04340188077024612b40938d01088e340c68a80c30b3216cc689829918fa42c468d4299a4fa3e041a040c3847217fc1b4928116ad02fe1478025005600c403b8d0705260a646858d09017e3fbc13040bf9a0e0a8468f84831a2a121c68983930912346c0128c6d1a2e0a6468482931a160a7c68780c9018602fc0868033003a00ac9f483350656340c88b86fb1ff63c2468281e30d5e00fc6118c4f189131b61508d1f00ee11f46364c59837a06e462c4dd582c23402679c59d0542091411387150f1e33ca6afc5d51a11349e0188077186611a42128599006a01946938d5f1a0e07d46848097053a402c3dc85e90baa4e4468a4d5f9a4e00b401380771abe025c04c8d091a2a0a9423f906a9abf0a840328469084a078403b8fff20161c3c3dc822b05de343468782a91839349e0168027037a06ec68d8d0f090a3fa2196c2dd065a1622654c2a109c6168c6544cfd88d211cc2378d171a26345405087e885370a6c6844c53882634725fcc46905463ffa407cd0f037634040db8c52900f)) (q (ReplayFast.packedGroup 6 0x2fc04a806506b21b7c3dd8033173a1a442ae850f0a2639521ebc02b004a49bc074435980ce34041148d0704560bbc6878d0b018604a468f808b1a260094015807708c211c4074926f1a3508ae68581eb818633e424b808b1a260094015807706b1030e67c81291a3e08a468380671a0206d40458d13017e043401980e7056e0ac46878d0905de030c7308496825308a468380671a0206d404a808b1a2602fc2d18473025208ac6858cf90eca07ac61182ef0bde343a115c1290116344c1148d070b46019c68082a50552342468781e9195a0bbc65484e103d6346c68c84250ade345a094c08b1a2608a468385a300ce34040868025005601dc09480eb084a03a468b847b08ee346c63e8d148253022c68984730452341c2d180671a0206d404a8065017e402c36f8fcf0ede07ac0948d0b17fa1d944448c23002a001c1ee81531f8904a60338d010452341c0f58d0d05de343c0458d1308e606d405f809500ca402c3dc81290b4601dc60e41eb8116344c23980671a0206d405f809500ca1b7c3b7900b1f9e08a468385a3021a3fac406822b17fa00540f18d0b07ae34141f6807b1e86308a094c08b1a2611cc1148d070b46019c0bb8d01036a025403280bf021a0094015807717ba0bb416f812909361b5480586df1fd6400c4068fcf0ede138c2728bfd0456346c685801503c607ac83d83d70e2e345c03d83f904a11b560458d1300ce34040868025005601dc075842501d2345c23d84771a36447468a4229806208a436a8cf92526342a36ac2290daa00c462784968dab022c6898025005601dc23984651a3e345c15a9004845300c411482b3181208c22a8c6a1211d125e0458d1300ce340404a81b5021a02fc80184e106bb346427183318ae2346a114cd0f02ee022c6898067004a00ac03b8229056a0cc41acc46108ca3122198c067011605dc11482b5183616ac68081b5012a344c03280bf021a00cc00e8025005600c403b8bdb2016032c3aa8f5f0aa242f468d848906ba1a442b584ad1bc608c2114d0c910ce16dc31b8128842711e468b408b879e308c11485990116019c68080bf0066009401582131a0e0bbc6878331017606f40da814f1a36340c24283351fd2342468581e90482089c7ef86c106b10cc61098d07079e308c3ab802b00ce340404582ef1a1e02fc1148599092e0f3c61185ef00ee1b5468587e91a2e10946008d09066a340c04a821903c60cc468246d5817e33e424b82290b320f3c6118241180234240338d0101160bbc6878bd9012a2f822f7c2a9055e342c6848cf904823002109c08b05da00c480d94210462342c68482b319f2084c6874497892e17bc6874497892e308c06382290b32022c17680671a0200cc01882ef1a0e08c46588c788bdf125c6118461006600940158077020203a415b8d1f1e7631fa24bc46101160bb40338d01004a00ac01880770bde125c8cf8c131a3e38bc68382ef1a1e0adc63480e88bdf118404582ed005600c403b85ef01a6347412682451a16416c68345ef84621d5c6834497892e02f4230803306b1125e012849718de345a24bc03308c2043406380671a021b0437381571ec6022c2108d191a3a137c68d810b1a16093424b86c11fbe02f42308025005601dc07485ef1a0e0acc9c68d0f042634222f7c2290b32022c0338d01004a01dc177870b0b6b343c8c98d088217019c6808025005601dc0854229806608a41f5410ba1b2042c687905b05de341a17fc44917ed095e19a8d088453022c17680671a0200cc01880e708c2121423c84870472346c68b8d1f1a0e06f421283e707da0f3c3698c228117019c68080bf021a00cc1148461090a11fc23c8d1b1a2a345c0de8099084a400c26f8d1901160f9c20e91a2811708a42428d1b00ce340423081bd08f2345c21280bf08fe345404c80650dbe1e3c06a801d07be022c61190451a3908a60198f6300ce0fb41148f5f0d8e0f3c61182ff1a0e095c68585b5233e10742f2c6ff1a2116d667c94a11a3916ce210841b233e347481e8d1084af00c403b8257054e16d217fc3cf184608a47af86c70dde3f3c1f680bf06020bfc68580bd04ad0bfe1f680bf0eae0bfc040430184821ccc17fc007044908a61f680671a0200cc03b8bdb0bca343c2d980bb018e06d412b8d031a160f3c092812718460c04683824107d608a42d4919b05fe347a114c0bf00660fac2cc822921e61c52180c2b3060116ce2f28d0f07da019c68080bf021a00cc012802b02aa0f3c1f58c230b32467c2108d171a3a3fa42128c6f0b6517961f680671a0202fc0868033004a06ec0aa83eb0b320f3c611919f0842345c68e8c6f084a095c2d9c30f1a0e108e2d9860e861f09145e8880c84af019c6808065017e0434019830f05560a9c15482a51a3e341c6878d090376025c12b8fff084a345c7b184211a3a167492e8fcf08461bbc611919f222116b6376925c861f0094015807720d50c06015802500ee03a40338d0100622f6c0de81b51a36340c89081250b5a08ca109c02b00ee084c68583011a0e0c3c83445b599fa347c2d982328aaf0a9c2a8c0311a610c3e1098d0b0602341c15380671a0206ec04b8065017e00c4230848508fe121c065900b1a36345468f87530f721754825869305da17bc2cc82388603019c68081bb012e019405f82ef0602118424284870196) (q (ReplayFast.packedGroup 6 0x475c682429b80ee0aac5ed92f51a19092602a8f4a8457120c1558c74845311941f790a882b3347c2448d1b00d2109423081ef03ea3414684829102b207dc49942199a1633e4243847f1a3e345411981ef03ea34146848249233107de0de81bf1945056e0ad8d1b08ce10948eb8d05007e3474209824b031b43d4040415b890a0fac094c39b07461552093c07720d10496007807709c227c2086c241052633e400780770d8a1c3c0428301233e0bb40b3410b891a090467c8bd281a334040dd8abc8117343c1ba835a80cf019c680802319f2342c2128d1700ee01cc00487e91a2610042b98d1b09c62104792899e80cf10940458d168013308c67c8d0b084a345c05e800f00ee0aac15382a51a3e341c684859d048a1c2c0338d13080200240b0808a80cf308c03380bf801e201a033c4251a2e3404033808b8af6467a033ccf91a160a9c68382a91a1e0bbc12282ab1a3e16741528d090e163f7c36087111ebe109468b80bb02aa001404183ed081a0f8c68840158802461a008c07700de4e3468486c90e761b043b08063004603a482d82b50566342c68f8d0f19f209342379127058a0d542f5400f8066022c68980151a06003c230847108d6063468d400f804a00ac03b800f1a3603440088d1f091203a48cd810b01a2004468f8129001e346c0928229024e341c0458d1300ce340403280bf004a00ac1e78e411852308c68590c3021a1db43b78fcf0d960c040a78084821b022c6898c290022347c0078d1b0452122400a8d0300664e1c0c6410b8022347c0938d07001e346c012802b079e390461182411a15004608680d1001e346c01280151a06042c68590971a2e08a40338d01024e341c09280bf0116344c2d180111a1e00ac1e791b7070630a461184811e2e415c11e8d150eda34143dc82731abe17a2086c0d1001e346c01280151a06042c68590971a2e022c68981271a0e049405f83cf0b61042e0458d13024e341c0078d1b01a2009401583cf223e308c5fd8d1681a308a40938d070116344c0338d01017e07dc06882191a3e168c0088d0f05520abc6858d0917fa25143858d170e2a1dbc8e4890d1a2a10fc68840d181ce08a40938d07001e346c0458d1300ce340408680bb084a33e468b8d0b02160aac152815b1a3e342437785a301a1086611481271a0e019c68080bf021a0adc1588d0f1a1206ec177906c83ef08a40938d07001e346c00a8d0300ce340405f810d0a4e345404c81f70432347c15b8d0f0376415210cc1f7002a340c0078d1b0a4e34542878229024e341c0458d1300ce340405f85a30022417c68785d5055e34220fbc0e70452003c68d80671a02043405d842519f2345c685810b05560a940ad8d1f1a121ba43ba8218831b063468a4127824e07dc1538d0b19f2019c68082b31a1e06ec65f4219802a340c0458d130a1e149c3c58d1483ef019c680800f1a36022c6898219024e0a9c6858cf900ce34041598d0f03760ab46848097017e04340188c64824f08a4093808b1a26019c680810d00620f3c61183fb053616641ed876b1ebe08c4176920103ed08a60078d1b0116344c0338d01043313842b88d1883d712040c6c527088d049e0078d1b004a00ac88f8d16824b0094015807701d61094074847b1a2d003e018818d1a0e003c1598d31031a341c00782b300ce34040de808b1a26138c00a8d03017e04340929003012e095a092c0310249003e0c68d070062343c0f5800f19f2342c15381258daa1664119400f9a1e049c0458d13021a019c68081eb217a1bc43b786eb031a341c0de84e3002a340c0928065017e00c48018c71001e34241ee82ad0b3204a411c8d1f062a19843498920824f022c689810d00ce34040f590bd0de21dbc375818d1a0e06f42718065017e049c8018c711b45049e00a8d03024e2f6c67c8d0b054e52542cc86d483d7063468385571a1633e417680671a0206f40188235197e08c20c6c0671a02063417782291a1d06360c68d0b0116344c0f58d1f0b4608640338d01037a138c05f810d0daa32bc8014229831a342c0458d1303d6347c2d182190a9e01dc1768d0d06fe0dcc97383268433022c68980671a02043415282a91a12343c17785ad217907ae0c68d0b00ce34040de808b1a26138c00a8d03017e043403b82ab183604a480182ef1a1e0e0c083818503bd04a600a8d03006602640948d14831b334c67c80671a0206f40458d1309c602fc12080c39872030a094c483031a111a061d12928160f7200ac08b1a26019c6808065017e02540da82291a0e0f5c685822b19f216640618d1b09c611c436f876f1bba0f741f68015071a086468882411eee308a061c3d7045608a403381772192022c68980c308d634544a085bc818704a468f81eb1a1e1a8401583d71a16030c012807719f20d6407480671a0206d404a8065017e043436b86f902fe143c84741eb87ae342c1148d0700ce340417781ea87af04a468f8025005601dc1558c1b20d60d660948d1f00ce34040da80950116344c03280bf08c2120c244847d0dbe345468d8d170ede0f5a115c1291a3e019c68081b5012a022c6898065017e342c67c83590dbe1dbc1158483091211f468a8d1b1a2e0f5e1c984e318520f52115c08b1a26019c68080770252347c68580c3045608a468382ef1a1e0f5c68d84e3005600940748cf9036a) (ReplayFast.packedGroup 6 0x90467c806300ee11e40458d1d004603a41588d09012e042c7ff8c010d8a166488d8f3f1a21042e04580d91a2601c423c80771a3a008c07482b7101d022e09380d91a26056c0858d151a3e0364689847900ee01c40af808b232634242ea80051a0e03440048293079e308c12082bd0e15057e0858d1501320364689847901a201c400480051a0e0a4c1e78c23048233e403b815f180200442da415f81b2344c093815b8b3252b2008c0d1001200146838293079e308c1208cf9001e01dc008880c8117022c68741279a3e0364689847901a200240028d0705260f3c611824119f201dc1f68421021a1b4c68e87370fbe167466382c50bda0d54687410b800a036468980091a3e042c68780d11a0e0f3c6118cf9024e0fb43698bd51edd049e06c8c0482170364689847901a20f3c6118009000a341c1208c2681a303646898071001200146838293079e308c1208cf900ee118405f810b01a2467c68791931a12049c68b815b02be347c79f8d11008201f43608d1d1fbe16743854127824e346c00480051a0e0a4c67c83cf1846090405f810b01a2343c06c8d1300e211a42318d1f1a2a02847a7415f80ee0364689807102b6347c2378d1508c200240028d07052633e41e78c23048202fc08580d11a1e464c68485990e163d5c7ef86c10b65056e0938d1b00120014683829319f20f3c6118241017e042c0688d0f01b2344c0388c771e9d049e00480051a0e0a4c67c83cf1846090405f810b01a2343c06c8d1300e201dc233847508da345c68f8d15056e3fc2085c0d91a2601c403b8c131a3e042c68d846708da345c68a84211fe217d48bd410b9826347c06380d91a26002467c93231a22042c68b842116be46c2085c3cf1846031c06c8d13001200146838463080e3454085941081b3049c06380d8829f0bb40078077029e30ca0acc00f00ee05446ea4127800a341c61c83cf18460024120829319f20d6468e40d981b2345c00480051a0e0a4c1e78c23048233e409385991a3a0d642388cbc824f036468b8009000a341c1e78c231a3a167c1e688091979036600480051a0e0a4c1e78c23048233e41fd846518721aaa033c0630f7a3ffc82690c30d821c3c003808502a60892008c2ef1ba9001600282b500124d840028009079e308c0088127051e0ab468482b31a1e0fb467c83cf1846003c03380d90d820214686857b02be467a06cc09719f20f3c61180630f7a022e0df8cbc80cf0ad468f84751979004600282ad1a120ad468f800919f20f3c6118d1d049a0044682871f193a175439b8d150d8a512c88d8d10802300240028d1d079e308c126828f01ce01bc67c800f03de00447838d1122361b2439d82c304c63cf4220401183de00241e78c23049a00141568d09056a347c14780e701b201bc0078d150baa004488d8d1100c200dc1cd8d13080229fa002c06f00ee001468b8ff11a2a022c0338d12824f093468e408b800a345c037807708f2022a033c0051a2e01bc03b80671a3611ec045cc7701d1019e0028d1700de347400483cf184601dc01180e908fa347c2cd829718b2202a002c06f00120ae41e78c2300ee3474011824d082603a403382191a261cf468f81590912120c11c8d1b1a2a0bb40fb8c6309c607ec9c380050ede1b2c01c40679a3a002424682b900ce108c68940678b3211841e78c230826002439e8d1f090634548298ffb0f1a30aa004cd0b0012347201cc3fb18590056208818c80130f3c611800f00ee008c0048599054a0054683812723ae0c14682803f0072344c2cd84011a3e020424184890d82345468d8fdd270e34342718c61191900e61e78c2302b6084a00ac009004601dc2ce859f1a3e344c155828680130f3c611800900de341c122888f001201c4037806d087a0054331831701be01dc5ed92f4802b3434004801500e201bc2df80df00ee324c1bf924906e500561e78c2300de341c12280711a2601b40338d0f053e03441ac84650af6345a004c3cf184601dc5ed8009048a341c68682a725e9002614d8d1f00460f3c611807706b6005468385bf05420c9c82e80e91a12002415480970e16343c3878fdf0d8200e404280bf1a02467c0dd82ef18260c3a01cc3cf1846103420a8d111a324c8c609918f1a3500561ad829b1a3e008c1e78c23001e01dc82d84610072344c43382291a2e11dc23d8c0f1a2a346c00a8fc11a0a0f5c0b38066802b0f3c6118393002a1dac3a9809908020a9c03b8bdb05da07dc35880670616022c9544229879e308c2008023001e2f6c21283d71a0a3f040f786630742344411480410ede1b2c616403988c20a9c011800f00ee1fa41f08d1707ba00e47ae822d1a4d0f761e78c23054e008c03b87e91a2e104c212818c86b7008c1e78c2300ee0d6c6838127054e475c682830507ae344c3f4815b1a2d0c161e78c23001e0c1403343d7879e308c200803f08c2003c03b91250102345436084811fba346c1ed8ddd18c632321adc29b1a3e008c1e78c2300ee0a84193905d01d23424004870b1fbe1b041ad8d1308e60d621adc3cf184633441e78c23010a020402080bf1a22467c1cd841d07c90c9e1508023079e308c03b80e708c20c9c1ac8d130fd2121423f8d171a3634542098b9119e606e40df81e91a06095c687435988021aaa193c3cf184602fc03342a5879e308c122824b1a0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c175415f86c2517a0acd33312460d7c08f91d9063505562ef82cb0c21042ea72810a829f481c2c9412984122a82075c53f01d5049e7c085da824b4b6c19c410d8bbe1842085c649152103ae099914c81b300cc010814281a304dc0988a1e819b028424091b4800b00146ac8d4904ca354a064cdfd1b5a05a466440c39996030c6b9816f18b9030e0b6816b18850306319863b062902fe1658388811723a42038ce8810b38c418a4081894a191444884d709d60eb435c407d814e150439740778bc2484a033c583097d0046277849d077614f4260400f8bbe52fa006c3470c82442a005c67d0895002631c86310625001e15b91b8800b001475b82691ca5001613582671c91000e0018005020e342c14a8d0f0522342414b8d1f0526341c06480bf1a020f3c61180071a2600243608c81024a0d72004c005020e342c0038d1300060a5468782931a0e30dc63d400780060a5468782911a120a5c68f82931a0e30247934003800a033c0018c6f2335000e0018d070016343417e90a680070f3c61180031a0a078c00280eb0016004400386c11fbe0894004871d00ce342c6488d09044e02fc6808be9066a088c0da8d028013000c68281e30022001c3608fdf044a002c00280eb079e308c031814f17d21ef2003c0031a0a0f3c611803f002202fc00280eb01aa01f48cf919b021600e40068d108007004400280cf079e308c0078003233601dc360810b1a22001c38a870f1f9e1dbc004809701323424a6a8d1480130f3c6118005017e34048cd810b1a22467c07580631ffe498c0ac8d1b2646344c1fd90c10071001e0088005017e34041e78c230006466c03b86c1021634440308007020e342c005919f01d6089c1128599029e054c0048d1d1a262fb4094841d24e2347a003c3cf1846042c6888005019e033400781e1000e00dc01c839b1a2501de00583cf184602fc68080030022001407580631fbe2fa43de814f036a3f245f240038022001407580671a1602141ba903f0022001407583cf184601f4040800300ed02160338d0b0022002c05f8d01000a0f3c6118be900ee06d40de8d031a36466c04086c11fbe02146898bfb1a3e074c1768fc904ad021600280bf1a02466c0de8d1b036a340c00880d5019e0334007808505fe3442042c061073600dc0f082270b3242e2040c005017e34048cd81bd1a3603ac1e78c23230202146888c290822344c9918d1880ef019c6858011017e340400280eb01aa0f3c61180630f7a3ffc7e28c070d821c3c0038085044e0fb41e9859907d2344a008c00501aa034c0668c6c801b3824689400b800a335c00583cf184600341238241018234140f78d06801b001407583cf1846018c05f8d011a1e06ec0068fff0e1e1ef436080d500ee34440088d0705de4aec40683010116166403a80392172344a008c00b079e308c008803f1a0a07bc00280d30461004600580bf1a02343c0dd83cf1846018c00280eb001a1ef436080d323364c540408d04801b002c68780bf1a02001406980cf001e025c04c800d1a1234540088d0503e23c1c68880c100ee1b047ef80c3262a341a061c2ef0449030600280d3079e308c12082311a0d01de00283cf1846042c8cd4011801602fc6808d0f079e308c12380111a0e0bbc43d40119b32002e68780050022341c03b80c11a22466c00780971a1207d404c8d15000a033c7838d050016000c17680bf1a0206ec07580d5079e308c0338d0b0186467c04086c10dce382468990bd066102061e78c23048e00140758c530101030e0aa8fd528ed03060028cd700ee026468a80971a12001407583cf1846030c364873b1a3a093416182630181030e1e7870c80ef02fc68081bb000a03ac1e78c2300c61ef4360808b00ce01dc2f28d0a8117466c0024077817e34040dd83cf1846001407580cf019a003c5ed80671a16343417c830300ee341401f824718a6413203bc1ef0741019e0838004802302fc6808d0f0376001407583cf184600443ab92ba80230bb405f8d011a1e06ec00280eb01aa0f3c611919f2336041c6858241002234447048d1307f6019c001800d21fe1cca008c0410216101c82686c1001a3f7c1124009800a03ac061400581b2344c0088005090a316468d400580220f3c61180bf1a0206f468d80050ae2467a002c0d91a260f3c6118009000a341c1208011017e34040dd8d0f00ee01c48c98d09052633e404586c10d923f7c39d870b0586307c2cc82631a0a3cf41f5408b8116345c06c8d13079e308c00480051a0e090467c810b010a34441f690c68023022c68b80d101b2344c00480051a0e0a4c1e78c23048233e40088d110082101c8268bd101323c8a008c1271a12027c06880d91a2601c400480051a0e0a4c1e78c23048233e40318077073600447ff80991a2a11fc07482b11a3e04342cc8bd102b70fb47ab410d800a341c5ab83cc80230364689810d1ec6043406880d91a260f3c6118009000a341c1208cf908fe345404c83e70b3200445ec8d0e824f022c68b80d101b2344c00480051a0e0a4c1e78c23048233e4031809703d230048e88fff0b321c8c362810b1a220e6c086917b24e2345468f85d504b104361e78c230012001468382410116345c362810b1a22036468983ed083a0432085c041080e30b2045c0d101b2344c0388009000a341c14983cf1846) (ReplayFast.packedGroup 6 0x245a2f5c64100de01b418885eb069a0de43ae9479256622ca460c73d01be0374176835106e62812355c73d12122c8c06f80dd00de01b428286ab05da0dcc46093651bfd230606f80dd0d560bb41b9873d09ee01b4035891f19720d440b68df88d57037406781df00da01ac59185050186067c0d4812b0d562334322917f05a6484427b88c08d5701b4591850500de0c442f5834d10924f3c1d686ab16ae13dc70b890e96af454c39e490980de01b403580250032051c48480c30c8a13ac335937f0ffe22f43af914106212c8e47a88f110461cf4a078b5711760bfc78c87ff0ebe4ac41be81ff05722c8a5abc06d00de0c441a68823203e239a502c06d140a37e42708ece91eb209447a4a0580e201bc0368a04964701bc0358e5e91eb19dc06f80dd24460dcc47a873c940b50b470348f5a44601c40378823117623d41a88a050ce6196ca5a88ec8e7b1cf443ec019004e085239ec73d00de01ac11f887c961f12543064af38a924c6255ec5490af92816037806d2991233e1238ca08e7b0ca4467849500d6142c39e41c9823e444c0e492528e2f1c5c2e385d117011c5e54085c5154918e638b8cf724763c0a2dec6390c6a18ec2de926910cd1c5e7b6871719d927c68ec9310937f4e94173861f0c4a4d724d8c54d09b1263691f8959a2ee175a4a2c6830c11027604e932692831a142be426584ca3502499c093013234ea239c47307b524361a283388aab19242aa48e98bbe4282469c5051127152426c44ad80d211cc7fe44ab895a12ac01b42a19a560a8469684551c29223e0e3857c89171254245488d8d4e04242be4889a1a610c23bec77d198121fe29f813925b10496092834090f7120c220409f813e34d2435c4df0bdd164e2c082090b25203e1b0880d86860ce2405cf191e424dba404c0e10dbd201e40389e50b862782403c5c70b9e28f23f4c67922e11f7e2a0853d14211f3602a83ca8f7b14f48f447b98f721ef44c684ef13091ef627884fd16411ee64c18b0f09ee2c5a06dc0db00051e363528e410d4d0a4604b82911ffd1e2e9d282e68eeb18d431c85b88ee3036469c476d8ac249223b2c4ed1efa1dc420b476181aa03940ef47578b8a160491745fd86de17f22c9c5c70b251d564ac88930262289a3a8c0330042052239ec071086a233a39dc0d1027226b239bd4ab03bd1cce0ba807b153d112e29f8139235a112a397c72f0262534a397c9b30272255a390cf1f2379135ea1b84d68e3f4964295471da3de0ba22aac64b0c8a2c8a084c1090aa9056616f81588e2f0fe443f47158a7247ea0c3c031030d1ac63588fb68e2714fc8a447118482470a2dac5490b69040e0818c1484570284115470f81da5142386c2cb21311c2e01d94ae8dff05ac9d946ef89ba4eaa376c69115e5006e017801a8d57199435543e58bbe0f9236fc545228507a60cf81e88dbb03fc6eb46d79cea3f5a36ac36b1aa11b4e33e8d688d930d1c75e46bd8a6e4f6235cc53f22f1061e00e81868d634a1ca48401b80364252355c64513610f961a48ee4871f0f941c7458986863e422b4c56927f10b7616e85888d33151c5e6469387360e9426b464381f6375a30bc0fb25b917ee0a1814500be4c1a2f7c1b5290d099e13394928bdb016c1ce83c68bd718cc97b41bf837e1a4c36e408b811623a41ff83f707e23372045c08b0bd6102c2018ce68bd73bbc2088cd88117022c77845e98a92141c2be42b3856608da2f2c5df29850bc63a782f08607177c16583031dc9176621b90b90869175698291f1204116d628384d28b671f042bf858e8b630c4c18a9369053116b6330923305b60da49b5455d8a7a38a22abc58128c1155623e800689f317142c08f5b245d0dee29f81330d7a0dea272c64110d5125e2c085c50b4911ee2e582211d5911be2b381dd22a9022e0458efe88c7158497340bf869202fa225c1390a7e065a21ec0a70a823cac1384425892a1432211cb9309fa26fa1f2c3e509e613e21f2c3e509ee13f45b043e5933a13bc4cf43a1a99e184214dc29b11a6349210dca4b07ca1cfc3a583a1155e0b544b8821b1f26426c3218acb158e08840a982f484370e841f2873f0e96086c798842309d619bc02294a50289108e1a18673244208fc31a9421046e0acc19c421b87422abc16a8abf1e620c7c911823f15a2086c7bf43e58742402455743e380be133c7bc814687c31d248b243dd868e062482743d7a7a224421e7c65d29490e86525865d0256082417587450f8a2b348d483bb294a2b121bfc5071e890d76325901886b708241984359868644fa1aac7cd28c10cc63c886810f8a1d24198433584161f043a08331a99a1642193c5d114dd0c3e2f185d8861700242dc4305894a51e2181c211042a177c81a43018a7a1a6217fc4f711cd0b162448d42858704c409b8a04857b197c2b285fb0d450ab62e186471f610a9666e844d19b50a866958e0c8537028c4698ddb04d637d2149c0a304ce353a143c3a71ec5096606990ec84af0eec8ea4231911a04e409889ae845303ec05a42278c2e19aa112c47109ba0f54111d4cb0a0102f63b386c307aa02f403f4219853e08f4677421380ba01640d841fb8ec6186c2c741f78776515a0fad0891a860ce2007c349001d07be08c818e83d304640e0818e83c704c40b89463240507862e78a8283a7120c936414f8412)) (q (ReplayFast.packedGroup 6 0xe562ef86b0826720e4099882d028a0f0c09c853f077620ec1b493a31f6e1584a0387e1072a36e424e881f106a131a41dc1390a7e196409a919d09d624da41cc133105a14f4509894b026e208410489d8872b2ddc1ca8b7e906b4db42c9482d8c7e4fdc113d137008904ce113853d0266269c4a581391f6a267a099c133044f152c1a39217104e089c41689a724b6268a416c53d10522dec09b849f026a051c9ae48298a7a361a413c0190ac244c49e642278032152c32f92492356159c83c850d0e7904ce29e81350fde1d8c383879b0fee089c0a38a190266131c0cb849b093e05dc9f78b7a844f14f427e83bb044d208e2b093a290434b44987481fa0de29fa3f0cb71072a2db23cfc20b10fd1cf600c8bc28e6f006433093cc8dbf08242c086b785aa4fd49aa4569a9ca29da255c5cf0b8629f2219c43b13190e5621d85390776127c92684eb1e021e643c987d71f2a175ca228514826b19e433d8135170d0b462b88890826b04d433d8b670cfe187c5b88e671349051e1dd8b68826b04d40a388910a0e19ec5c281350a8a051c44884eb0c8219fc9598aba828f04d40a382a58cb2151428382a4828f04ac09a8545094a051c33f82d11eae15847bd93ef0ad24e8c718873709d60c8c5ff8c0b17d6138c42b8b7285a304d42b086de854b00642b091fd111a08f212ecb0514264a245b0423d8ac21a8a0a3c67b0cfa051c2b08b78841f0d847db414780e204d633d867d16f101c69db86290c660d843548343263e34fc2a18c250a5501be00c8cb722c20974255406d8cfa3cd2035c1c1033e077a014c383185d009e64b8160804b0a94618401990fa00a4013806f00da01ac1ca831d00322104a07882d29064a3c012807109c2376462b824b1be501c60138029072a0c7400c940f29064a3c416843310fa01bc0358ca11c7e092c758402590fa01c4037806b1c7a326c1258eac803310cc0138029072a0c7401280191f26196c09a8147041e08f494c813705a104d60148433004e3e4c3198025003204d4421423d8866009c0148395063a21f4037806d00d6009400c84b109e2051c11e81db014a20a443c8d7488670e54411802700520c74037806d004a00642858507107223846c2929f1176051c09b815318750e5621980290a0e0e52219c0290cee208c2198838872b3d14014423d804e01b40358387018504ee309861d23b900a611e80290af60e52014c6b7047a00a409d84eb0a0a221429e9367026e20b235bc029112908f66c28029805201bc035832510fa08fa014c6b7005201bc036873d0622009c43e802500321e7c42f814302620e1c11e479f83b6009a39ec35f004d1ade014940e847b01bc03586b7047a30fc11d8c40847b08f41238d8e8daf04c47d946b780de01ac6bc8c3d048235f2355cd8f188208f46be45eba26e02ca256c15305aa2552219d2cf1046239c038806d00d6009400c8147018604dc2b884ac841f23f447b820f11790b46037929b1b2d083e013806f00da009400c81531be24a6c09ac1db028500a60358071092a10cc1ca80290032530206fc54522d503766fb8da0819f315c11d8c54804f009c00c80dd026a01bc03580cf01be0b4410780a48b43529428386331085037606f85a101ba014495445a1826a01bc0358019004e085405244e9868e4b1a17fc34d259504d64118881026a0bfc285889485ff13a441182ff250e168217fc4e90bd6226c2748823072a23c4a0788ed05fe01bc03885bf0bc2208c39e880b1966469c45d45eb9046426c2d0c39511d913a6274924d1136037c06e84e9249a3e4c32e837310461cf4038806f00da0e54a0788bb11ce0d440a98deb1c0e167c70544e9826a225226dc2d51ccd04d68138134853f19f456c42198b02053a09dc07100d610d209acb2300e204d409d883b0a0a086424588d2843323d409a884f075a385c4239287026a2c8c09d883b10821414037806d10a623049e78834827704d459188f50e7a086409d812b07da01bc036829f09d6213c4208649259a12743ff875f09d2153c2d086ab09b635dc6f444db903e01c403685eb08e237ec26d83788d5703cc81545eb80fe1b148c783788b4301c4036806b18ba138c66244e989d64b343ff875f0fe61e7c32484e906f2136c2b88d76853f213c14f884089b701bc036834d05de0c4441a429f8c9213bc96687ff0ebe01bc036806b20560de415c834d0dad0866258813511ea009400c8219053e21040a384ef1b5d0a7e47a8135109d08662758219109d04d647a807100da01ac0128019026a12c40a380c30ae20a7c48b8137095b35cc6d484e31b610a7e036806b003200942588147018613ac09b82198a7a4d9a09acb2307da1cf4038806f00da01ac0128019053e12b40a38821018613ac2bd80c911ee3c743fa87ff0e821d7c1bc834d062222f490192b102a60d3c09a8dfb18ba37a42328218895b2c8c2828b23072b01c403587e0853f17ac59188f51206141447a8917053e4a2c463429f81ba033c036806b03be030c0d3812b11ea209c59183ed0e7a01c403780290032009c16a92030cae054c39f8beb1bf631746f48dff1a521d2c26d84dd01da00ec17986b51c020a7c1a783950b4215cc2568dfd1c0a119435b887b042a086472d45eb964623d439e80dd019e01b403586ab120624f428280c303be06ac2f588c71182) (ReplayFast.packedGroup 6 0x14f42a08539143d0c0e1a48302824f0b6c1af812685bb17cc2db42cd83ba0e0c416860e824f4ccc4919369024d05763318313062a08bc0ae90748183173c4b740118c82129431e4009802200242f880c1059a008c2f981c70cc60b742b5439f80421102166c0230cc6030400880090be617d416643178046211c08642cda49220ec38e42998b9e2a3a0e7c68b0c1506961b2836701d1048e34186108023030400481230d9e00442b884950046226c21a842f0f9a0e7c9ca4011804600242f985f5018220ec09185ab045a199419485f10bc2198c16d81a500220d9c344868d0d0a150c07490a10c7a0b3478d904e80230d3424a80110af9069616d829882470b6c3328329001217d42f985f10bc2198c0118313062e38c40e790fd02c200cc0918a050aa2150c0d24a05869a2814008c4eb1966004240bc5cf14dd004631592cd0b9e1fd454787950021002606088d70bbe12543078f33128a002411792a88c57173c54c40098182199419484950c1e251433185b900120c2c01441d187364d62060ca3f0cca030419481d105b617c40f084eb0bc232cc1a6866306260c542d586410386009a0e8c6630c5608bc0e880d5092634f20e8ca3f0a921904331862b045e4acc7c08af716164e2a060ca3f16be2c8c06085f103c1030651f8b5f16ee2c8c2f985e10cca03042a7854900461a4495b88170e82074431d82d326f6134a0e8c6410cc60cac252908f0ad620b40e84b778cc64d6c5bb8ec29647198c315822f0b6e2c8c5bbc4a7073621225afc5490c6e161c50783c7109103062a48663004628142be849316be17d4084883b21260ca418a80c105be283c0a184d296bf15242be8493140a198c011862b045e03a484981c506520c54060886728a621225aec2db26220a66042829896af16fc2dc848522f92c9e2e685cf14f213bc53b4b23a1962c8c7b1462b8b7e1dd42dc862b0b0e0a1c86580e71647035469e4a3f8cca0e3c2868a3e96171a2c95f41e18b9a078257bc02301d21264954860e95b31a242ba86089577539c14f8a1e947f0f0c33283291db2173c12b4a0fa976134a502c1070932372ca554423884627de27784f713691c7624a8af30e3a40ba4f4c5cd1661263623c828685bb0b7438e434185b60da49d1831b0ace38c40b0834100624a02185c66306151c762a186410a0a22442fd81190756046a185c2a905560c2a16ec50505ba0efc98342dd8a0a1904252871d05ba050444049559c620c6a38ec641094a0b74a5b83c1077e061c01b44c3893a04e438e84c2927b15044fb491f8a8227a2168c2d11d7d209e4138a108ee31dc4a1148e782a609340b941d185b607440e68299063507be9b4831a816b02d40f785898cb2529219bc3610686198491e833706c507be0c180b511ce07ba19bc3371245135e103900683df152403885891f0a076c78d818f03de135a473c0b5030620261a187378bbe13920c1c183134e060ca728960859f158440441838306150405a8549030619049598737159e0b3c09882eb0e8e1c1c9e547378e6e2cc455f84f70c92082c09882eb0e921ffc33385cf14d521d63d5851a8e6f04d43ee8fa50fea0d3478e88751f6e2dba0c1c1830e6e247c50c4737816a190447282270a72239a300c5830c01060e09a818305da24f450c8a13289e1cda49ec0b50c82089c3209137026a0b5449e84f7159e4f8439f874b05e60d344728fb711ce24245c0493d826a458c5634183826a060c50c8a130c921cde27b9132830702d43208347044e13ac49b866101de48cc8d581830e6d24de58584f716091cde39b8835906a15a2099c361195611bc2b3865906861b54099491fa9ca276248bc3ad02564eba487c7bf0fa251c2484c4a129b5240ea5c85fa91fb23f422684491ab523f676a84551ab900960128cf10892115461a48f78ace1a9a47ac3ad136123c651f91ec91db0eb49a584be91cf2dec4d084f716d923962528f7a911b082c52544ad8cae12b2237c659111a4b9a167c20b159d02d605a836119560b3c7cd846f250923860ee8894919b04e49dc42cf816a0b3c1b08fb703b6056419242cf86c232ac1ac82c9859e0b240eb8895164e03a20acc0710cc24ccc91e81590ace063a463c5df1e820552075c49d01d5209e50c84ef142504ce0ee80e880e3158403840b5816a13ac92681328ad3152c39e4133826615a45b440b5904e18fc113813314ee18fc5b38583016a15842a1846324924e8c95985e116ca2c0c56285c7273102d60998a1116ce29dc1048b2f0cb2456c5b190010876231c5628211014e0aec6a28e4d01fa02d2463c13311ca0d142ef86b116ca29dc104809f0b8e51943df946d0c4a3e5458192ad1e51209e0998b69118e1fdc3fa88e5026a1f7414f87df104e2d8a463cf19141e2c0c8458b64813f171c9d640198032027a04ec0190139223600c888c8f1b00643c6410980320422237c01908dd0e8600c83a0819b006406648c180324b82003c019000d22f600c8de291770064a5e48b38032501244dc0191ea1225600c9154910b006472046c980321b22440c01916b921f600c93cc90f7006457b48798032500a42fc0192471214e00c905c909f00647f4484780323fba420c0191c6920ee00c914e907300648ab4835803241e2416c0191e9d207e00c8f8881d3006407447e180323c9201bc019006d))) (q (q (ReplayFast.packedGroup 6 0x224414c861c8713150429c89de86f714f42b542dd8a8214f451142cd8a9e1c5214cc1190bf5035e16a871e8183159c579406781ae0d1439b806680bb0f0402e84d8806f061401b406781ae019c14c8051226e030214cc10d01ad019e24a80668183035c2ef802301821ac403381090712035c2ef80230d620b7403388e9057200240e5902a82130b2c47440c181ae177c03380090cca042406088e911ae0ae4028892d0bc2150c14c862726a61ee214cd14b19661fd43f98f1f05320d441664299a69e205c9b194e716a503062f382990c560dec06041098012042406b42cd928a1ed433f417981c214ba07cc62f0b79035e0bc80f901ae019c011849515e6141416685d90ace040480a889501d222b4307863305521e320bcc0d702f211d22d5c5670d5111d606b85f4859b12542b285f7100e1aa20e5c647126d03e606b85b701f2072c06b8067092a2bcc0ed854f08ea0b3434a85aa859b002492784f7059911d602280f8859b170c58e41cb81f2035c0bcc389008903e606b85b7059a035c033849502f22bcc282854f01f20024332832105ba1a540e54179859a035c33c80670012199419082dd08ea13ac07c81cb06a20de43ad875d0eb21f743a78f1f0a7a05e42b543898b86173c54484fd12d10b3603380d70bea1254579802307421a2c0ee85490a0a223c16680090cca285c1928485103e0e222b5c541144111d623a867912790b762e185cf14e5072e55181ca82f30d449b7859d1d71035e033802301ae27a42a681790cbe46ac24a85050e7905e603380d713d2153424a8af30a0a0b7444781d9033e141450b901507be4e4c21b856b099a05e24f4c0d700ce008c4f4853513ee17c47db84950c1e0aa439e84eb008927de4f4853501ae019c55b84eb092a15f40ed854f001219943dc86270d2a27da55bc04501ad2a9e192838893d3019c24a89e90be2201c7db49e981ae2a9c0ed80090cca27a43dc862711ee27de4fb862a954f27a449e4a058a8214f4513480b8a7a3eb2403d1010c1d11d62e784b8837f11d40df467f8012173c4ea42dd912212545798549111e22b48178fb90c6618dc16e46018a7a15044fc44b98a7a201a06bc0d70972173c2a089d28973173c4058a050c9614d433f820b0c0212e44034a058a82278a405c0090a82275206bc0d70b9e072c32589d314aa531416a867b1016085c7ac84eb02562934448925514a1072e00485cf148d035e00481cb0cca0c8403380d709d603e45518211140a458a551c2110012173c4ea820b014e350206bc21101ae192c8998a0584162fc206bc00901ad24f600492352266192c5028a688397072c49e91628f170b5409c83bb0f1524f610789e8839724f400481cb01af28144ea80d712b9072e33d87630f863e2c00484eb291e25142e781ca947f0cfc0bb93b4839719ec4ea820b0b0601f4172859505d6094c16983ad02560d0c19f833909aa4c1c0e54a0584124f5207cd12301f127a633c867b26e92516004948c927b00242e78a64926f19243258b1c901719aca7387f48c63150c318471f8a7e04e426446318c621c7a084c6650211019e4058067118f177c45cc34509c9226e2a4924a9017173409a8067001219942a4889b118e13ac40588f1126e22e455b86010a722b2249bc937130122e605a81350d0222e43a488f727c22b4247bc3511f49231e02288c69137076c405c5cd1016173c44d854113b1231e2e688c70c9619ac3fa85cf13b2539c53f48c7801202d409a8b0d127a482a45cc13522c62afa44dc13522c6292a405c5cf11350cce2b083330d4d1de62a492b28ee31de48a38cd9080a339a30ec549094a4b942a8c5310abe1dc2260c3511505097629c8b1083c318742604109864a04220e5c1cb1e35019e03385cd0169019e59385cf0b9a29dc0f08551117200242e685cf14b6177c2aa866b0fea1d0412e80671016178489b80510c15019e2e6813513d22cd424e806684bb1734004813504ba1f7c8e648b98aa2042400490288aa317342e780450012155409a8a770aa2276429f9144872b008c1ca489b8012173452d471f8c6e158438f823c905b14f429c8ad486df0dbc2fc926a900f15044ed45ff94ea29b42ff8a6e8f9b039c1f5471d88020fe462546cf8692231a342c487142d180e0698fe28213008c9098155021202fa2ffc67b0c05046e7c3811a86e319841b888f68b5719042e18997169213dc11340f9a45a03e421b43c987922e3427b89ae879313f427789b884c310ec9e94009801209841b493a324d6153c2b085e10b86173c2d58aa3153614e42c183c8866f150c3474261801216dc255849504c2170c2e789690bfe1a1419b82268d0b251409180511e5917fe2e185cf12d219944039317066f13dc2d5426183b6248c004933306be12ac8ec85ff056212540aa833701ca1224241826100624ad40c7913924a50cde004892326660d7c25585ff092a075c19b45ff892a47643078e31070e0c4219bc15512460ac49998023103e048c19b85fe8beb170c2e78a8912d213f433285c30b9e201c4b4854101ad16de2e185cf154d16ae33285c3117112ae2e684aa8aa32b1c5b88f1514f10026004866305b60d7c99989230aa216aa166c023059a2bca2d5d33312460d7c16d866302aa16aa2a8c499092615442d5cf8112a9154601192130bea0c560eb80e88627) (ReplayFast.packedGroup 6 0x2caa32bc6550cae2eca2aec55d0a7614fc5434913974614fc52046d18da21762476c541147923a61e985a4828f0edc0a346d388761b4a16ec4830d4500fe16e853d0fea1fdc55d4039807e00e2467c0db1af523062a084f88fd71fac19d48bd9b923142459c6790cfa2f12414c5491092283c7fa42a1970a10ec5bd40eb89e203aa012c0a9004a05a4150423981ce08e214dc29b02d21dda40ed1b1295a182236dc6db1e8641c240bc3bb1421201e1dd899c8fff14dc29f8a288d2f039c9c145a58b02169447f859085e3194434b82f11031125e47f84968efb19e433e8b9a8bf717ec5cc853b14491dc63be8df88e6b0fd473c47178ee21c5a2facdd10bea33ea359c7e3218a10462088735082a10242078cdc83032b9c6e38f050d6502a605481811b7108ee61e823b187d104639a84110816100c67b441199c6104477d47fd9c32384463347358e6a1ff4202840719f51ff667a840d1e191fee80094432205189e4b6862714cd1fae71883108ecb1d9464a47b98a923d9a3dbce9d02da37a23dacc9b07e232622cdc59b0b3a167c770459b9d2e166c75147198e32326c2cd8ca68ee31dc464f840b1d4d1dc6208840319311d9674b83fb1d351cd677e8ef70826337a391c7232546322c1208e508e473a3c4678e3e81bb1c8c12080dc8e47365c0b48df08e3316743db471799423aa42038eae8dcb328475483f51d5509ce13991ae8daf321464483ef19051ad64ac91fe8c731dc431c46b39b8e4a0a325d0cf23624b9a313c153152d05ce03d81728c3b29740a98a848c030ee485b92408bff193c99b45fb8a7e14dc51b42518e3209422dbc3b50ec9122e2a484d9092a16ec245888f1f7115764ef853713b5044e2528113073a14c22aad189118222f200ac4670029097629e825c83f719a43fa87f70f8207ea263c621098d12fe2c285e328c110ce2ef920e872310ec1aed13b0bae44b414e941e866712849fa42e1866618f20e5c67b0b06163c9bc86b48227129475d4017802e044c0e5898b09ee2c7a0e5c1130396005c294864b00ce19a43fa87410fee13ac901812b11220a7c4e141cb802e13f427b81130c9613ac0338665171e15ac33487f50e820c8c901816b1c05044e00b866502261ee408981cb002e13ac03389850c920b844a3867b0ed240641d6853b0e2d0b860e58113002e2614324867b09d6019c3b482e10a720eb438b41cb86ba005c27b811300ce2bf427b89fb0a8219ec80c8fa5039648942aa435d802e044c33287b9002e044c27b867b09d6019c170853916362244983812b075a4cc2170c5b7258a0eb409589b08227192c03386690fea1d0433d801706ba044c25d920282270e4400b80670226199417084330c9619a43fa874121be258a219c0170c96044c1c884f709fa2b4c6c58a8485eb0eec2194203929a13bc4a74113802e019c101864b0cd21fd43a092030e6a1fcc3a582d527e2539c08942038406005c033839109ee13f432582f514390e4600b84eb00ce152432586690fea1d043b483ad2012136217ac2d50dad080e033801705ea192c33487f50e82480c0c882d527be1fcc3a593f10227012433487f50fa619ec2c1913b0ed2080c3f5811307221b9402542f580ce005c25f85e509fa13dc32586690ffe1d7c3f9874b0fea1d0416a93df240605ac17a837d04762a1225fc0170cca1794313401780ce005c2ae8a65160212fc2ee8ab8897f019c00b855d13162994580866d0ffe1d7c3fe86f50fea1d042fd84bf13f917ee00b855d131617944148b148abb005c2fd896b00ce192c333855d0fe917ee2fd801700ce192c33387f50e8248149ef820913c517ee02280670c96199c3fa874126ee005c2f28511151515763a0851184124f7a25fc37d026214441754017897e005c2ae45dd8cda1ffc3af90208abb019c33687f50f82157410491fe8abb170452344bf918e019c25f80170cf6180480b4511848e05d225fc01700ce12fc33687f50f8217742ae8a5b14ba14142ff44bf8b0608243fd44a38a9224b2161d349058626420c5d3030316183200bc067002e17ec033864b0cce1fd43a087c123fe08242518963240a276a00bc51100ce187432586670fea1f048ff923f0fa6160c3f9874b0e8219ec899820927c212fc251801726fe126c2508a8f1ef62a1a288c0670c96199c3fa87410a221f048ff861d0412480c161895e8c3b019c2fdc5fb0a6a18722fdc0670cf6405a288c0670c96199c3fa87c10a2217ea2ffc913226d17ee28f91fe8a23192c2ef834b00ce199c3fa87c123fe139410485fe89473c643f9867b0c960b542fd9132802f013489d85830cf6192c16a9203040612fc9f883910226005c3598723094614442eb912d053a09523acc3b90989096612c88408e7b02d45b54717a60e261a060c49501810c2e153830a80df34bc03744ab89561c5a133c0ed04cd0cce31a8332830f00cc0c34715812a24ca36ac53f10391aa60318fc4802b03d400a469581c61b522acc1b90ab119fe33d91e285270ae414944af8a7212ba1e4c3c92965146629c85188c574fec459461d8cda1fd43a087c10cf6160c476923e89e713fc27989ba8277019c80b813b1d810cce31d833327dd17ee2c18769096a1ad22fac1691c39179e50e853b171516f62a08539146916de3b190190f8618542c7456b82c6404c254884288eb)) (q (ReplayFast.packedGroup 6 0x7f600481fc84e72b1c05a8b7504e62cc419581fd060d0cae2e783079f562dca139cac70416539415d8b73213613ac4cf8045142604c49af837c849b14f4a528b60845f019c98d417d94f209345b88583041202d45ba830716e618fc33182731f5608bc2dc85bf0eea161c7b18fbf131a039c06a817d01490c1e03392fc845f093411786630c7e3eac84d867305f20bf426583070c16073c19544cba21a1824195c3390bbe3e02183d21515b24aca139c24d0cc608442de85df29ca2dcc30586090ce609cc86588670b7e3f9c486424d911a2dcc32d909b287213ac582820916e20b549098ac704224f84a3387450e5a011450993e5057209343079123060e10b4a108776856b0da43524245863e19741944243848a0ad4676824319350ad612682411d5909167638cb5048a3a3207cc2b5292a0cac17c80f884d701a404c846b1ffd08b606980d5020a05667c986591bbd0506033888d0cc602062f28141025e056433d81fb0a72229c040895527f907ee0fd862d202d0566a72826a828306a409f8141111a19040ac84cd0aa905664468665099608b40ac85e5042108b62a684d1094e18ec0a08641065218dc1168eb31101132e320888d028204fc265855590061552446c5b3002d1dfe104888c8e1b0eec97981ff02aa484c38683e5091a178412980a328e21dfc22f46d587761b520afc53902bd2bde10590e8842709fc109493d82de46840b68d7091770aec49e46058c0a22ea579d26127512b9e3b083e895a704542fa8ad302d605bc62d824318ad2b4e06e8ca1048632ea2fac5f502d605bc6354ac9a8424c0c14144d5a612135255fc22102a635c255dc3e907ce0354a5146758cba19d2349c69307cd0b7e16f8f8e956f082c4be46378c6618da238ce9708e23a7a555cdad1b4e0fbc6d44aa7857610f2376c54f0dd92a8e29e8b68952f2e045d9915f173d16162c284ae810b0b6c042833a8e4312543904a5993ca171c51e4313a1160c4a52aca4102722e8a521cb9f027228f251dcadb027227ca518c0b51671288e53683b914d509ae1058a5481b7000c06d826b1b3524761dd89628e87082c104895a8d2703643494027804e3e1c0b046ed8dda1d0a484c141078252da3f0c20b0fc1180609b86008c6f18dc31d8e5891d352249e347e18b8a23a2390c3a10b7518c61e186388c2b39ac73783fb0dad155616d85548c270f4c73e42dd8c5e228a0c2c185067d033606682dc8b7b00d499f45b383b6060a245c21102b10c9633e8908817f0c9405f43b3875a0b821c8c8a7025d0b86282848a84df244439087be8307019c00881ff025d04ee2a192b2825b154c16440df840e09ba01fc0a72461004601f861300220da406f85390cc20024170810b24d616f41c886690bc2160c227913481bf00fc30980110012056433281fb075a0edc0c189030256234a01fc613002204ec30980090b825394008869103f60eb41dd8ab7149a0b6c1b4890d04b649f4077866100120dc441187e1031e49ac01f81ef006633849f340118c260b6c00480df0a8214e4511812d00220e462de810b0ed1004670b80090c2a00245218a3b201e198c3fa85b3002104b630980090b8214e42a083ad076e04b43208535256504b64f6930b123d037e318861300124c6c2e0812f120607ec106812b075a0ecc06f92af2032201432487d1146224745dc8baf025a0e42318c61300124c6ca7281fb07762a3a30ad3c30ed10b8632084a50c620b82309c159002d07ee0fd86150c2647923c5c5410f15288616d8010940b19e43b149d38a7a15044a64807876e201a48bc2d50cf23d62481d2c50c26187c7d948758416029c6a4482189a6283ca3e84d08aaf04dc41042618b8e155a089c5450225057616f815c82bf19ec130413382be04ca151c53b10e906fe15181be8103151404044c38a7e130a014c2a900511cee0c8873a91eb1514481889082b3076c0ac48098a92245a1acc0a704a64c720fbc5650ace207c0e78aa682b319940ac81f685931284257415986c23edc655815905920c941ac41f780ce07da316c4eb11e90f861dd93fe83ef076c4e988090c5a539450289e7151e2aac09c94e303ee0f843e4462d83b6274c38683e50596177c332825b14420c94999861703820774420801d1f4e4ce40c792b30abe18b42954a21817e075c420834d092639c43fc49d39442274c00485c129ca29624e9ca210012076c0fe94e527d6274a510c06714422a8c0ed8a969573481c9554a218cca08245104ab787760edc39e4aa38b82296254bd00f0fea1d0419a895b13a64814523448ba60e122a52bd20528011d36104874c946b082c4004a23a9ca12e24f8c20b14a525568fe856110f9210e16d89550675199e2a2892c862719841a2836913e248620f0c1e10fea199c30991da83c31e540f0413b90460c4a01fc66d007e04ec80b867d0cf64d3476047eb9086283c9c045db85b60d0c1af89231f021faa0e4cf810392176a510c3251cc527f609c948b251123860eb88e088fb11f4244857c93ef150422e41e183c21f720f7c1ef24f927a68ec942e8b1708fc7b98ec4805f029c690402d805a00bc2c5498b8be2235a4acc08721060a224a3c43b138925164f280a714ad24f613694972825243e48791fe8427084c824493788762e8a499c5410a7228da1aec3b306b9195e32b8b210ca6) (q (ReplayFast.packedGroup 6 0x3a64155859b0b7e19dc0244555a06236446a585171d2a169420e841f0aaa3a722d2cf5708bd15560b78c9485570aac241909286fb104c750403b9d4203ec28b8e95049232547458d4b133600ec209837d0d961e3c2aa85711d3e119c61545559e8a019c540403b87da3a2c28b8e951a9632544cd803b185a15543658571083a1e3c2388c2a8aab325428cce9d0f6e05bc8188d908a2f11546a5446988d2119c75188851d3d133607d8f4a898f021c6a5448781f60232217c121206503ee24c8e9b01f6352c217845f889a3a62217c4991d36035422a93b11d290e5e8188de88073325459e80391c710df6388870a869f05bc6c843059d363a5c1fc8ea085bb3a5c2008ea0858b389c7188de885130d1c16d818909d20cfc1a68253117507d632d850c83cf276c0988962817f05dc93f404983ea2a9457880bf16b20aec1be8af1040a02fc5ac82bb009228f43ad872927c901b62758226809301245e482c505ba2ef489e80bf16b20d1c1a6835116560b6c0364049858a0b745de867d068e2ecc2508289009248cc9d181770a9e50f2024c2c505ba2ef41a68bb309420d1c024806d867605dc9da8bc680930b1405f8b5916560d3c1a6865705ba2ef45d984a1032224c41e686350d4e153c14482d50cfa386c34088051eb201b41cb87491f2a0b9428b81e70092507216ec34d017e2d6496584e90c762cac7bd835117910b1616280bf16b2131c7d242c5858a14e45de42c583ea152c7198289179214f41628b9f060a2062162c5390a7a2ef45cf86ed1d7d0a2629c853d177a23945cf41f58bbe02fc5ac81f5069a0a242f0834509ca2e7c1628bc906a22cac16d8bc70672094c29e867e858b0b145958bc70bbe0d142728b9f03ea0d3416e86a70c6a18a419d9137066e05dc51e8bbd282e4d0494442dd9766177c1a284e5173e12745e3854f0ac23cdc5de42c585122f1c1a285e103ea0d34411927f273e48645de81770a9e094c28c41f58512231c5cf81f5147a14fc22f82c50d424e8c5e38b2b027219ec99242c588be0b145e481f5147a0d142ef85e1118e0b74275842f00290b765cf82dd066e2ef49758e3a85bb19e429f94d123e6529ca1441f5868a177c4638b9f126a0b7441c8bc90cf207d434c8bbd0a6e121a217c495085d07d61a2848903e9121e05f8fa516b1117e2ef845f11722e7a22fc4871702117c51e84b1027213340a28be6899b0d1409c853f0bbe0cdc5de849f076a27f47ec8b2b0f2649fc7ca9441178d121e22f8a3d118e2e7c29f80bf16b2177c85082b900a20d1419b8bbd0cfa3ce222fc45f170244dc32083c3076e304222fc5df2142014489b42898bbe02fc1a284e5173e0a2406a84930c1a01443478337114614d45de8a3d093e121c5e4915b0aca2f1c33080e1148610ec595832113fa3b8c6d583ad21c623f2144c5df068a13945cf8935051201444238337177a127c22f8bc9090f2f1c79b85531765117e1b685aa8513177c1a284e5173e24d43068ff3091a12545c0853d076a10bc5e48a970f321e743c2874908be028c144828d04b607fc07493df06e22caa217c679173e14f43b18797152d02fe05f848706c205547409212817f121c21780be898f19ec5e342e985d248dc3a3859509831e6c263448795e22f1c33d81db085e2cac47687631f16437c552442fa6662a940ed89c902ee28f4476824b8262065c3828f8b04120baa083c137248901862608a5a802b0184125857d0a96005455e8107028a10ba083c0150cca041c55e838e885f019c6e840618afa041c2a5801500223e5c55e842f00c21aca217c1070afa152c00a80111f2e1042125cabd0afa152c083820d919a2844098899c802b092c55e8107028e00540ff857d0a9614d4397820c851727fc09c8b16841b45d410693c70c4248dc2ca420da7a246a45d14015957a15f42a581070496051c1e185430a6a1a3434485e1002a083410483291cad083654689e5153e04e424f8f9d278e028c4a2879905161f5c8e98aa8802b15f42a58abd03ba0514397808d1b0636fc6dd8dbd188a08241068014849715f434486111f263d1432e9084820f15f434490a10afa150c55e854b099a092c2178f6f090e05140088107086e428c7a580210fe21cbc0544487890e10ba125c24b01aa1a12125c57d0d1242842be854b0c862af40a284cd002225041558107142e0e6c20f87f10e5e092c95480e910a64bd408480231ac222da125c1d703860ca40618d7f1b66310c125896c899b15f43468941099a041c2aa8061210610d41cd82ab090e027401488788aab13348418436899b15f434490a0899724bc0bd429b87da2aec7de83e7295a00cc0b187fc81b70a6c06d88ce8657007c87d4307812e439a139c6811e26406212ac55302f90936179874f0eba0de210fc7410f2a0b9c3129388843b0b6c4f4884282fb05f405a8b7511062dbc2c08b710bc629e410485c70b22243c35a85a50f7e1f2412993870f961d7c3b384bf0b4e3fb4582821f043a248c12a9021166105f613980b516ea05f42f08b71049a2dcc3228067111a1fe4334834d0fea1f4ca38825305b62432126c17d16e209cc2ef85e10c7e196c126925708762db453c82091e16199c5b04273816a2dd40be85e1026a2b1c1058273160a27bc59885b316e6196c84d84eb133e01145098131049a4c92139c27314f1) (ReplayFast.packedGroup 6 0x3c40328e951d4212f40218de90ae63a7c26e86ef0ece1dac7e887a722b2140c71380092225010e74b838d0076364425e80690086024c01480fb021e13840a48e9f038e052c93c83d9018e166c775828100321bc416b8e890f5207941568502829712f411141498dfe3d8437740ed992a03b408ece9d1d3200ec6c88c95007a00a408e81611d35047623b8c9527623a7401d8d91007a00a474a840b00fe1b047ee86ef047e3a5a08bc39d25be3dba078ce9b023a3a6c22f8149073603c474e8e9b007636440218029022e3a7c23388f3192a3dbc02a841f25bd045e0a4815b073603ec13380a100521c3c7b781eb0a1e045c713414981e200ec6c880431d363a5c2328e9d005203ec4798249192903c674d80f1023b115474a40f181e203ec215808e81e33a6c0788029192a115474a811d0e1e1b2c226878f1d32052474b8465091d052620e8f56823b3a6c1be8c94822f00ec6c8819302221b0436186f70d9a05ec01d8d91032603ec0dc81b71d3e3a4c240885f109e08aa062c39f1fc502de7b78e9680cb0e7402a842919d5015e377943f009501061858009016d00ee1cb803b1d2a09fc74e80570052031408c8e27022e047464a804100ca3a6c0d686c10dce21ac109411780763a5413f8e9d08123a82062c03b1d2a09fc74e80fb018a0fb420581a6818b00ec74a8057018a3a7c2b981ab1d3503160628e2704fe3a7401480fb09be21ac3788f5f0f521b1c28084b10296015c014870f12a6352a062c03b04fe015c0f493070289019601d80651d2900ee01d8e9b018a3a5c13f8e9d102632541ff827f00763a6c4098c9500ae1b746a580c51d2e017c74e80290e1e1b0436386e70f4e05742588149022e04646f48e2709c217ba0aec27f1d3a00a4a2e83968077031401d815d04fe123408e84350789057602b8750807712c474b827f1d3a0fdc232802902ba05f428086770f4a3a847ee803b07b5031606294531d3503161488d4b089a0312148c0fb00ae438a13fc27f0af63a6c0328e95099e019474a805701f6375c1e28d4b073a117a13fc0570a0a0512032c1ab00af2fd40328d4b01f6015c2f5426798063252115ce8904ce3a2a032d01500ca3a540c8819f1c4e0e5c01481b5045615cc2bd8e9f1d3a21ac37486f9290a143c289843f1d3108ae64a8e9b04563a8213ec6f7217508ae0da80ed0052104c387844d0d821b2c74c86f70f1e5214287926d08c2123a032c22b1d3a1154032422b84560e5a13bc527088508ae11584e104ed08fe24a8f56845708fc3b5822b04ef3a5c22880c4847f00a47af85ef033e389a115d38f0dde3a6c109c5731d3d075e2e38b48835b325401480830e1e221c11f80af1a95055e24480e880273f7437383d50026055a0d5c0fb08aa438c6a541a7a2de32520c6cf8d0329058623388f282bb13742708e9f207237a20a5c8111929047607d8810818b4e4c74c40bba996140a05bc88712d902ce1ff84e10137419c387403b8b8626f2014c03b192a146401480658af63a6a01dc0291d36204c01cce951d42421c2c68e38805705140a1811d09a100a60158029010e3252014c039005200ac07d85771d3a438c1a74039805200ac05990a3192a026c07d80290166077c03280bb018a0dd45fa802b214600ec74b826324ee09fc13e8e8b167a0afc01c40b38056021c01d8e97038637a40e38e9f09c600a42468c950eca1edc0b48d91028a14140be4065805200ac0eb90a3192a019404dcfc3016e364400e816902c237a2032cbf501f600ac01481d72146325407a837500763a5c232806904fe49dc71c827704fa3a2c59e8fc71d1100a601581a71b22026c64a816f1d3a03d40d08e27035a06bc01d8e9708ca01a407d8bf50ae23a7c34781b900523a5402d8f5522ce02cc01c8e8b04ee1b141488e88805300ac0d38d910136325401e803b091a1d9474b814b00ca00ac0d78bf5035a1a3c04d8c9501ea069c6c881a11c4e04440c8803b1d2e119403488a104263a2459e8fdb00523a4a0a5c0f508ca063204dc087005500ee0158087005600ec18c8d908077325401d8e9501365044032409b992a05a46f481c302ca00ec74a842f2066052c5fa86370056026c24680fb07be05742d481a9909e183a0a5cf5700cb112474c403b80562fd41cd83191b2205a40b78de91d3a070c20e932302ca38c431b8f5725da3a7c71385331d32144c7508009082619cc5bd402b8a2e3a54015814b01ca08ac64a87b71c12352c0a581c71d3e08ac0158de90a2e3a5464a87b702d2364426781c51d2600ec03280f101262fd475084cd028a06a40d585ae8457145c74a80fb0491052e0158de90076145c74a8d4b091a03ec188814b1d3a1edc0b58c951b223cc475083ed083e08ac74982a907060dcc15581de84573a5c270802300ca03c404981bb04563a7c4428ea30b362fe47fd8472845703c404984cd0456117a266cea30b3606fa0a5c5171d2a00ec0158de91a9603ec5fa8f49192a05a46c8805f0052052c0ef806b0352113474c839d10f1052e28b8e95005637a47a48c9502d23644267805f03b6052a188cbf500520c42155c56900463a82015c03b099a16942aa848d0eca352c0e181610056059407d8ea10012113474c82ab0b3616fc4128b80899b070c0b0801d099916962aa8d4b0076070c0b0802b02ca03ec7508009089a))))) (q (q (q (ReplayFast.packedGroup 6 0x8241058a4680ff29044ff946d13c901a68a88bee80cb1a1c317833e80b7019c3b4405986d20b6c092405784420002025ca2f07a62862021c65b287101061a68842807b0aec1a89290807724443e4874905ca187c19840398a960042014c83b0027158411e82b70d4d00060098e950002015c20d8e9b00823a642268d4b0c860e6c02d8029007232541f6803b1b2200f407a807f0d863f440c886171c4e044409e84b10795004e02b83ed0076364401c8c95007a010474c802917ea112474d8ea10b1a38e400986c30e1e020c0d68d4b110e01640504013807636440098e9d0052010474c8ea10b1a38e407d8fd108a2352c85781910342010c025401380ae00040208e99084210740098e9a80af01a474d800100ca3d8c01080571d2a010474c80fb17ea114404e8d4a80d3010474c80570025019602b8e950002010474c847908923a6a02bc00107363d8c2428e9f28a63a6c9ac8fbd007232540208e9900522fd402b8e3120ee18dc71385330a263a8420989a080af00042428e9f00723254a298e9b01ea3a8c230803b1b2200f40208e99013200a46f481bd00ae3a2c14b88870d51015e7518001090a3a7c01c8c9501ea166403180411d32026402b81bf1d25015e1c19249279e1a5a01cc00100ca00e2009c4491d29000601d8d910052004c02b800100d2204c74a842d1d3a26c425e89aa80d3325416e803b1b2200f400080570026010474c8e97072601a404c802917ea026c9c380bd1a961dbc0d086cb1c4e020c72e811101e61ab474582011eca38e402c8d5680030c140788d4b1d36000405b80f5016502de0208e9900263a5c9c3876f0d9603c46a58001007636440148e5d016741cc64a40138026015e00081c301f6077c0b28e312665004e00080411d3200ec6c880290322004c64a803d00ae02dc7188e270ae215ec74f8e9b0eca06e428980f52019015e74e8001038600ec5fa805702ca18dc33a94a9071d015e74b8e9d09ba3a7c00985730869004e8828001807636446f4810f00823a6474b846b0052000474d80571d2a11446a580132456031c10940138076364408780411d3211ac014804f2146185c7a981911c4e3a740da83f109c2012c00986e080af37a40008e9b1d2e02ec6a585731d3e06f40598c951e923a74270803b1b22010474c80291dd61bc43b78057270d02ce0208e99005215ec0598e9c817737a40008e9b00823a6474b846b007636440148bf50dba068471381b501763a2c4098c95007a03cc062857b1d3903161ff84e100fe004c36040bb8dba016c050cd571ec9000601d8d91021e010474c8e97072601a404c802901f611342248d4b1d2a016c321910f0c2e064471381b5014203d407b8c951d163d2413a827b1d3a3a2471c84e10002079414040a1836a00ec6c8810f1d2e010474c80a10dd21bac37c826b02f60a3c2898e9f038e21042448ea3052e0a7474582751d1102860da848d0076364474b80291dd6138474e8f49192a1d9401e807f04fa1b0204ed1071fc638b4451405787fa3a82021c1111c4d0106021857b00ae3a54050802901f63a6c0768c9529ae1b0437b80b701763a5c23f83a3008203a404e81b31c6e389a020c0fb0052028474d80ed01763a5c23f94111d4201046f480571d2a3254a6b86c501c63a6c64a80f500c603ec0628e93037643bc234885318e23a22062c2b7035101060e181652126488402040bb8052015c74a80ed192a535c36280f500c602ec6a58043022e37a48198e31038600747138095023a06e4062411d88ca028407d8fff051e03a42418ea3060e0a5c74491bf1d15045e02180b70052015c74a80ed192a535c36086e71dea031205bc03b016e3642076c0bb098d031e77a84e30de21dbc86a405780ae352c05dc0bb01e103162b88e9e817715ec0214057873a010c01d8d91005203ec02d8fe30322015c64a803d0bda0fb42138e9b01ea01fc3618fd1079612c409e80b7821e0444162405780b603ec7a380438076010c6a580bb009e015c05b8e95083e045a05bc0c70322015c1d1847f016e389c0628e9f037200ec6c881111d3a00a402586e10dee132a063c0431a9602ec02780fb1fc5015e0218d4b0176013c07d8fe3018a3a7c74e8e9709ba11c401d8d91016e389c08880290322015c74a85590a1e3a840e9859b0b7e26e205dc0c51d3e010c6a58e9d08722fd464a811d018e03cc74d8e8b2726435c74b83ff21ca137401d8d9100521b740088e95097a02ec37740c5818a0084a1140c5a7e63a541d484810076364405b8e270222010c6a58e9d005203ec5fa8fe30322012c37086f7035e40040c383ab0a1e05ec0da81b71bd23a4c1848162816f010c6a580fb01da3a7c05b8191222a391a05bc0c51d363a740768e9f0902149c9368e9500763644014811f1bd2043c02586e11fba4e3c05b411f81da3a7c0e68481014203ec08f90f1034a5022076c0431a9606840218d4b0872031474d90a3018f325407a811c818b010c6a580fb08ee031c0c880c4818f031c290803b112203ec0218d4b1d3a364407691230dba42bc74a8011097a28940a4c34529d103b602181a11a95031e13b8e9f08ee3a7401d8d91005249b47b784471d2a3a5c1c584bd07e20892021c043087203b474f857301e1010e02183a31e7603c2032c0fb1805010e2438e971d3a00ec6c8802907da) (ReplayFast.packedGroup 6 0x115c22985d70bc212547108437210235b20e5c04d09d606cc0c141bd807a13dc0be404d8a72019c08581e503ce016c33487f50f8247fc02684eb0a6a1fcc0e587d3037a13dc48585c103d106f63e091ff009a1f4c0de884503d30b64227835c83cf2eac27b89c283cb14e422241e18ffe179a0efc5490b7622b4282847d094a40ba0e6c891146d033e0e9893d039a05ac06741d38d5608ec12382411af1073649e929c83871a048288749299906fe09b89be83430b5440a920282b7056c0d08760837b148c07a41bb8256240a0dbc0732601061e2c085110412171c904402b8056136208ec11d12f6160c01e80f50e8617442c887c70f36061c4ba803d22be25cc283882921360e941f34187823a25ec2c1803d01ea17443a185910f8e1e6c108897522be25cc283909b0c2625e20b2c209042239f2050c5770141047631f87790c7e44dc07a803d023a0f0c1db85df0c7e08242e88165106e39cc76d85bd04f2091485f8f9315b235349ac863882cb00f42e8811d07860edc2ef86111db60914425411d807a03d42e8863f0bbe0d2419b92ef05960edc9f18165029e254408e84eb014105960668fab1305053e09c80f784120bac0a784c10e8d00f64d2803d0bc205942ef81b7016a26a42f189a30c12426c07b863f1a9905964b8803d01ea06dc10380b51352178c4d1865b02ca3eac4c082d5037a52720b2c1b7007a02d44d485e31346426c275897101ea081c02281ba81ef00f42f081b70c7e1a2c3468345016a26a42f189a30cb648843058609070a485478b82a71a661dd4143403d807a06dc31f92b30a6a0d142ef833701ee495a01ec0b5135203d40db897102ca00f47d5898105aa061ca4e89a30cb606f6a528806807b03d40b28971016a26a44c7803d130206ec14489a101ee14e492b41bb81ea263c15d8135087a252a0dcc20901e906de4d394e501e906ce0c48028835b04dc0f3412d94d22984531858114ca178c096415d904218cca52413fa74e51cc1bf40f5827e057407a8507213606cc4b4415d82ba03d209fc0f5027e057629e896281eb06dc07a896302ba25b4277896482bb03d448e8963137e06dc275924d12de19e440280f512c612cc84d8f9312d219742c093f512b903d607a813f92da04fc0a089690b8617943a1812e827f060c4b640f5836e13ac84d8969035a19c40ae8965249a18cc4ae80f52952242416a85e5027e49d43a183ad293a25aa0d6c1b709d6426c4b4882f00c217143ab87bf1f2a1f2c4b28549035a25ac2ff88f112de259c166846e835b06dc27581ac836f06e40db812b0376168448341bb837218fc11341b992da48d44b793d503fe00443a185e512c624740f08e17072a25a20dbc85712da06dc0dc909b12d206ec030815d249a257448b896e837713e43ab861f248506e628381b792c624744df41ad835a426c4b441ad92ca162407ac96b036e16044b7863f0bc603d40d683370686257a0dbc96f1286194c2c085df12d6256c3a185e307c21f8407a896300c2004c2858028836b18fc73241b38a6a14f42a0853912c6250c4b384a50a0e16d4983812b075a45cc4ad8743035f4f4457b41ad9286150433c84f9100a018478f850b274e125400a8b4512b9056e0e0815a807b194401e41aba5f62b220d4c53d278d069e29c8458834b19043dc4015802a3782087c121021d04ce330834080e301c409940eb85f227a2030c961016a03ac0d28a5b05aa05f40ed8a6b00c209320d2c1a5034e0da4541834d05b61974075817d026a152c4db8a7b035247b43bd8a76835303ac0c481a50c7e4984a118178834f069416d865d01d60d1c042821d09d24a9453d8177034e02d454141a782fa154c0d2800b035103ae4b080b51506069c53589d901d6391452d40eb81d629dc1e781a481d705f44ec813501d5069e4ec81a5034e29dc29f817d12c2136c7d58a5a834f069c0d28fa914b627644b092050e7e1d143e28135213629f42c093f5093606ac5258af7075a212412b41ab834a18fc1a485df066e29ec24f889b14ed06a684d8a77034f141c0d2c1351502019c0d289d9002215040ff8272834b29fc5408067016a2a0c2c186451e5e1da412b8641226e1dfa01bc3471d6600dc827419f8012403a0c7d119031d064e1598000830f171c98288ff097d05eea18884282cb081c4b8416183fe00420aec65d0ce1052e10482bb066a0942066c3b70ba2082496985108053044c98340139156141c14c40078eda47f42b08543000e052c0ec819f27de14bc3198013019a00a20a5c007059e0512070d2d10989001e41191fd0ac2150c070846f054a374c2858463250a192c2bd8007016a040431840e181c205740e28071002e47f42b085430bee0adc41c8895109e040419182cf02f208dc000872f1c62052a070c5610a86038411e415d8ac2150c35380e18c660384295415b834209620a5cd9d188635cc1208626827b160c82841259cd2091433b411f84f2182a08ec5d10412165a08bcadb147626fa088c139137d043e17d816281f7083411883d322d103de4d0843b134903d64b78967025a25aa079c53d23ee4a9c1da817c81e32dec12a8b8881db251c4e640c7938a2e6427d8b7a818b0b6c0f740bd8ade493205dd2150c1102de5898a8921be2b5a059c5410ec502862bc856d002a183204ed44712ad026e12f8a488107)) (q (ReplayFast.packedGroup 6 0x1dc11a847a80e33d14014802f029a05140098fa9070e022c97d807081173d140a28029005e05341c3808b002600c47d480cf284206ac06d880104124942050c029029a060401e408b9e8a05342468145002600c47d48ff701fe1b747f1801f046a033c01e89d307a6172c0dd822100ef16dc4c1402f9e8a051401480131f5200bc0438077011608341c380b103a608a203bc087028a50546eb823501fa01c2017c14500523ea40178f77282a08d403b8203007901de7a28f7700260e1c569402f9e8a0514014801300623ea4050802f2376022c06783870fbe50840d580db014500be7a28145002600c47d48f9725f6022c03b8abf070e2c0c278802e81472b1426d8aae814300a401e91bb011501de0d082310442054c6f68d2308aa37ba014cf4500521a241c380a0805300a40ee81fa80533d141c3948300263ea431f8077005200842de8f4d014900a6a41802907d612442be4077846e039c9ed40718486045456980fa805f00f410680dd189900a624287f080273ea401880a301ea01dc27a8061213a076c00980290ad600bc01880f500ee13d40848060805f03d41088a5704520e2439f802f13c20c944ef402f8e8e1c1c39f80f502a604c40ce80a714a6160403888a7005e2942038c67d066500a605181db08e9004e05181db00e2004c01440719f52028c01880f500ee15240ed84f500c24274038812c80ef076c06987ed00ee0c641f240d383c6043c07a803101b2043c07a8031026235d40a88f4501ea043c098807704c60dd41c083871b6a368414a83570ea61ce41604077821e03d40188fa901a641dc098807681b3054c0988d7481a7028c0ed80f500623ea4095901306561f9c0ac81531bca0364030909b01a5036619587e7202603d40a98de5213a27c480980f502a60cac84e82351be20364095813f0b3e167470988c51c3d05667d481db021e0cac3f38083148e3f0c0538d46821f076c0518549021e277c47a8013094a1542087c0a30a92043c09581db10aa3ea44ea80f500621284256854f0aa611bc4f3410f8b42028e7d48f450062076c0ac81bd01ea06b40a284b9261e1e4c3a580a313aa054c16a82f3068635d41a6810e814700c47d481db02b206f407a84b9261e1e743a48709035a051490182eb03fe028c00180a707ca291a051c0a30339078e7d49076837b03d44ed861d03c629720acc0f503b606b40188fa909ea13c403089db14ba480c16a87450e7e1cb43a582f3069a3e4c1a1863502120ce41ac8a4c821f444c087833a827f38748098dd081a707a44f84077842235d46c48153010500c601880f500ee2a147d48a5f152a0b541dd8137248e293c29e81bd0e1902be55c93e080ef01dc2a680311f52297c16a909b15262a5409f806122e6293c2e2946680ef00c47d48a5f01ea27740988f930cb22a642a0891680bb481c95e4031a136084c7d48f4503b6034c0ff81590442017488c816325f61fb403b8031047a0e1c0f7403180ee034c10881db0fda02bc018894f02720c0c4d583c109a901de1098fa903b6034c0ff8159042240443a287cf00ee09820acc9850476056202ec05d0421084e069821100ba3d140ed80d30fda26e451581311f524bec1c3811482b3171c1eb40d381a605644088f71045905667a28fa903b6034c1958235045d034e7d48f4503b602bc83b80d3070208ac10485c7047227ec110815904263a1a11cc5c7041204c46c6422b94562c740988209000635bc6c080a705de2b840d58d7882b3171c12740d3929e26e42e383e510ea25d2057c1db1f5202bc11a822b046d02be0ed8239015e42bc7fb80d2819f0e1c06740d381a603540ac42399e8a021c117c3870149074e0e98235046e06ac115c01f0c0508967888eb5056620320f7c16f01b90686a6f8131026e27e2018cf451f5205f41128031130a1954110822b034208bc11c8abb1f7a07ba11ccfa91e8a00c44c282250caa088411581a1045e05f411f81bb1e62053411c422f869a08ba11fc0311f52261411592030e8a1f1411283ad0b2508ae0ed8031129e04ac09c85a1135500c60be82250b96076c7d4807b045608ec11091bb02563ea411e82350062058c2fa423d994205ac83b8c56847704c44fd42399b2a365c2018d92845f3c4475a880c845705f411285cb04563ea458f820928d60baa115c22505aa05f42e5807b0442082438d422582fa3ea40668b1c84473ddc79884d8842f14f410483bb05d1084e0b6816f1add033e067872284071f8c7de84108403021c855828c83f7125450b41efa95a1c5a0f4c15307a613d414d8e13202637120f3d119232d072e1a494e8837b4cbc3e441bb8dca1ed420583ff1d4904661f383e9006a08e2089c63f0d9d0176043805306050136427878c8057072c08981e70cfa0134033802b0c924062015c1cb09e606f408c811303ce19f42a4804d09d6019c0dd89bb00ce004451681ff00ba04c401582eb075a4b4a0f2c3ad0256224a0ddc1bb03f5072e08c804d09d6019c4e783ad0376224a08cc113009a019c222867d111a40641ad81190c9213f454241198cca20fc98d901908461864324864713560f2410b82bd0bfa20ec10141138226001c211804d045d044e2758891260e044c08c805f0286016e27581b2809b072c2758067009a001c211900f0fea1f4c3228665071e14a402d83ad089e) (q (ReplayFast.packedGroup 6 0x177c576820b01ca038c49480c1173251a41de883b0e5e23a204ccf0b1731025e0068091016a4194494872112521ac45cc946900922eb454f809f0f8e1e6c9878064812316cc048801700120e42048c0170cca0ca4189408b831e4cca006c08b178a0244006801301275294122837e812302445cd400d81162f14006850b16f9022e0338129025d0036550800d178a174c748400d801a196c04894a517350036550800d00f6271a006caa10412271c0498aef012e2efc00687450f8a1d5a006c63f125a14d40458b9b05d600340988a38812f177c5778093977e2a842e58093260a1f1c3b983b708320f4c5d74095826e087a049c9c709ea2eba048c4b11066022e5508209175e155c4e340819a9e0a4c1348e4a80fb329467685a319fd00661b88363247a248c0ee801880ef01140329469028e01dc03e8b69170a3894567407d89f62e8ca2489cf0f0e4d5a03bc2a109f624dc063406f84222fca032c077139a01bc2ef8065138a19f429c843b0f22495c3c285e10bca4d0c4d9407780de01944e2867d12ae14ec3b187970daa231c4d9406f939a01944e2867d156603b434087910e621e140378957013a116c246897d156e495c9f693e480df019455989cd12fa271433e8ab70b061af402292d920a220244d9406580ca001c4e840658cf201bc4be834500ca255c2a087630f2e1b5439b89b280cb21442a3818902f24acc2af806504b620ea037c679041601bc175812b041619e44e68f0b0a8626cc16884a528f202cc4ab406f8e923e2c18680b31366255c320805b044d01ae33c8aa6809f081c15d875f0e620ddc8c1826c800701bc03b87f50f02000c03e8900800701bc001804f06ea005c033809901261f043c0806b075a385c2c7845d079a15fc29c866314422492035c7ad00d61e043e0806f0006019c0278375002e02640498ef311de1d5c1db83cd13ee198c040886c80d701bc04a809909361294035892480df000c033913b0faa1fdc0374071801201ba027c071009d01f604c809322d901c62d98002809f000c00b804f10ba000c04a809911b2028489d889f0faa1f642f287f70f6623440cf912b00e101de001806700df00ac336404f800606440c1400380de013c418806f009e000c04a8093026206543828f8b261a0baa037c20b0006025404980d302620632001c00310b2013e037804f0a6a0522027c06f0c7e02e425180950132024438287031f163e54045806f00fa196403b863f000621a447d813924060d1446186950b5a48cc1b493a305b604cc29282b5009e16a407c409180ee000c04a8093012221a438988fa8123000c04a80930332218c41581371c5613c4432408ba256146c25088f880fb01f4001887300ee24ac04a80990126248425082a280fb022c03b932101221f643d980a30132025c03e409180ee024489d80a3812a0264492851d122902463d9913b00ee249429d87ee8117000c04587b10fae44ec436408b80ee000c434809501321474432407d8a82499a03bc06f0c7e04ea037c06f124e001c49f8679000621bc04b8077116a082c03e407780ee2414320806f0276249a03bc06f124e001c49f86790006022c437406f800621bc04a80930a761eac0544003800601bc39387d100ed01be001806f016222d2037c0950126033c0c4806f17be44da037c0030146033c49c913b0fae206c003893f068a236c04880ad015601bc2a7855f0ac61f9407488c904b62922067c003124e033c3d887d700ed033e00180a9812a026448c84a100d714e428d404f8cba0872001c54b22e6028c2a580a90a16033c05c80d50afa0764001806b06321c541d493f328463bcc9be40038a96142c0ec888f0afa1a2ca41800301b241240d88021009e222206cc15b01b2497c0f588af0861036604c80931aca114c6b140038d16142c2a58099012650d488781ed0006359c25d85a1107a05ac62f8d2c81ab125405440cf81520244285849507420052054c0a9068e2c1c05c80cf012a024c29e85390786229447188fb04160edc0c48e2303e634da067c0cf11e2024c04b931d0e561f0c29c88eb2436222a067c1b30a7222a2054c347160e02e428385710a7a2c1c05c854b0a7223ec0c481788147028c0098507012a024c054883d03b6218c7d588bf0a820ec2054c01309d602a406781db1055034e050884c819f004c27580a9019e1e743a4937703b63eac42d40cf802613ac09b850b01e502a629f80a90e0a3e2c3cb813924f502a604a80930e25028e054893922761f6406788b50146069448240cfa2761f6c39880b18162225a054c1db015221ba058c093012e037a054c5410171028e0ed886f012a024c38387128143024c04b93128117025404986b880ef44ec49c407191aa001c46f4057825604c4a5481cc8063226402b88ca805b00b431e402f8c2a1b5c20387348053071c0ab40258a4a1faa009c1db00261524014815c8027076c7d4907721360514014801300623ea40178fbf1eae433c1f481191f7a0f9ca56857d01aa008429a8fe300e2009401e87170442537c0544025828a0092038c145046201c403b808a805f0514014801300623ea4017823106f601c404591bb00ed022e5b284db161101de03d84f5189901c61bd8231007a26244d782d5076a13b4264402f8052004c0188fa9005e1234038803d13a602841e985cb282a) (ReplayFast.packedGroup 6 0x52745b583ad02fa42b424d850709a1001606980b500de4ff456880051462002c31f865d00c23e4c275803d044e286c01f813126550266098803c80df01bc03080d30efe08440028689026a1e443b1835b25b21cb47c585c702560b9431182d320a20eec05280990c0e3c5c05b8271087a11542288e7f0882400469c803507ba205a05bc0d3016e002a052c3bb01a60014030800b0b422b1415d80148133002c04c8e4f014a39342288271016f168456240a58d1218fc57984771a72196c32e80b681331a24246844908aa183c7268271090634e4562406f8a7214f403080d30efe00140378093001501be0028ac50fbe00545b182bb12fe0a245814005801600140308099002613ac344863f039608443bf822700de00f4275800b0a0e05f41e1820d028a360c40b82eb0e8a1d1c39686f50f364c3c5818ac511ce4f92002c09900161a240e5806104221dfc06a9221007a46ec1c38c8f014a3e040028d8d02d241dc6f3400580160c64002821a81ab002c04c8689039608443bf8e6300c246ec1c382250149034e345800b0d1253a204ccfab001501be00585070fbd002e005806f111900ae015804480df026401e402f8a7e0442005c00b16f604d40378acf0416034c50c853b005e4b62069c0b5001603c42a5806f159e002c5bd813501a62da45c285391e6e126ca4d40d380de2b3c105800b16f604d429b941925b101be0058b7b068a1cdc5b48537028e06fc032400b80162b3c069820b01aa051c1e1806f071e089a06ac64100da23c2069ca1900162b3c09a879f16d212942a285412935002e06981890a8e002c0bc40d3868a177c09a8a190a821d8c3cb86d509ca2da2005c17d0bbe0d142728b69093a02d45c4864f0a9e04d400583370c5e051c55193350602044417f8826801702d45c485df068a13945b4817d0a9e04d45bd8b850a6e127432785830d7e4e14a3d800a819722f438e8c46818b031406580710fea034c1b7807f22b60d2c219883a81a7002400387c10d22034c3ee867d0c3648bc02640d3866a20b2062c0110422032c07785df01960dbc03f915b06e2001c42380e91fe617c400891cf06d2031203fc0d90cb21984065807f01aa0824533407f8c5244dc32c86610196001c32f80490b024f5c1de80d327ea1cfc9448a5900fd036632c86610196197c0248581000e4f5c1de91510d6e035632c86610196001ca3480d31642155c03240d38cb2198432f80d300922c5c0c38a8c81a71984065c0cb002d02066a7808104ca3552065c48b24260d2421988e080fb1c6403e40bd80261a72055c0ab017a034c5c640bd879e02f45da800717522c7414f8f8b0a222a4a05ecb1d017a2d2433c80cb01aa0c343408b8d0a82179451540d586a23daa065cae1041602f45a480ab15260844065814b01aa05f403d89b881ab02f473180cfa74e0c7a065cae1017a2d2415d85d102fa36dc05587410a224e9c58e40bd819602f400980d3171a142406740d3937204dc02c8a92819f05f42e88a9281972a4c5d8820928ca02f416a8fab163902f62d98048815702ac02440bb84160cc205cc63b22fd00565368209002a2d0c05d8afb00e21fd43e080b9167e170c48840bb802a2d0c05c874d167d00565368209024a2cec4c880b9167e171c00a85df165e207403d83d31cfa1b6c67640159582082c5368211002a2cbc4c8807b078646ec1db8c82802b02ec5a18ac101722cfc9d3850b092a2bec00a81b70da102ee56080b9167e135c53640b981722d0c5a0801700ce01c43fa87c1017647fa05cc65b1cd229b410480b88177082453640b99682426c275863f165e089c1db82c31f9902ce7cb8e7a816302ec30540ad8cc64ccc1af81c9124502aea728a928153084400840038006032a051c0030d5d026604c820900c1026600480990fea01c204cc7c123fe0cd495c8acd026e0d1439b8b6680b30eec10482170c4618942ca936d035100be0988064805b1a4402683ed005a02641088059114e00ba02ccfb72442028c17e9480805f02b454d802d015a294404c80ab0d223e0c3028f331e2e013405482b907da196431f85810162244453087c906de1cc463a826d04a6192c02c802f1ef212a416f40ad81561a4404c802d1f06013405480b30c0a0fb4056816481671a4402683ed0c9502ae32c8f9309d61a4402680b90b8a02cc04c802d114e02ac3e48749017a01141758a090262265205ec02d114e1a4402680b90b8a02cc1088e5307da192c73e83d315220aec56f40b9816602e404c802d16a22ba4105821115360aec72940b98d22013405480b38cb23e4c92485f10ade183a058c20b24124f7a056ce85106e0fec64740aba3fe2eec5759305153902660098571013102a62e885c5153500b601686910226488c02683ed063e02a47db82fd014502a62ef83ed0cb2192c1f68611294a20dc31840a38cb249242f88b56805b02f4348804d0b124a1491180a3063e0dc417b82fd06de0fb432c863f005a26342f885be805b196431f849922b603a4197802c81471a4405181550ae64a12051c36100190276009919c812f13ec08340918a0e004a026c00d012202d404b9065009902661b09284809b177c344892917822bb4105809d092a026428285bb01461594026860f0be2225408085d8814718cc33084d109a62ca41d6812b01430b54923409d9782)))) (q (q (ReplayFast.packedGroup 6 0x1341e780090a0e426c001809d164a18cc2c085b524e604ac1d6943305d5013603c93e0805b018456f800d00c200b455a835105aa0934014402d80c200a4004865d1cd208440028a5100f6229c004889d237601ac645850715a90036006800880530024006802912ee19e40048003041603d415d897f130e0d1c16d804f0f920c3404f921b135a270484e80048053098c4bb8003069600244e180290a9a177c99d8671023900a60048029001b00b40064029935a14f433d800300123e941a68351130e49fc0d19172801301dc004804d0052191c2e486690fea1f043ab4077800600240068029018a179402685cd028217045744009810e00a400b800900c300f403b4009805201c43fa87c10012229c8ff8060810f076c0014029807a00a403bd1370005014e33c81c28053000c02980290d2201341f680768053014c5cc8aed116600341dd820b00522814914905080a700f4001822700ca021c04488b31782160c576820b0052014a044c03d00061a440444029807a000c0148089809a2eb403284f5044d00a601e802916520b5434894690a6a4acc5768bc10416527401bc3ad076e0b840024029807a000c0ea81d905b60194348834728d214d449492b315da2f0410580890b760b841d683bf078246a401b87bf01363c7c3e88fb9005246141968048811300f40018227010f001427a8bac80f30d4435d405387664142001c183000601944a8802d001a01e44c38053041615043f440538006014c0c18065024a047203cc003030601941e781830006019432e802d001a19e44a889ad0f3e39a408e40638772001201cc009025d000e0c18003000a00e40298124807324cc001804d00a62d5451b81311c8a2ca433c86810e1242d40438197069a02fc5764003807a00e42a492b3000601e4031813115da082c17587470e0e021e49993ca80f3018c098810b09fe05849a84075807a4aca01cc0630e76000c1f68039018e17ec5cc80950de61cca01cc03d00c61cec08584ff018a003433c914b26a21fd40ff80390b9a529c19a92b315a9018e0018a37021613fc33587f50f2a018c0688a1f242218943ac406393be00f42a48003146e014c50484ff0ba6177495989ec8007000c0318a2909ea014c1f6807515ce28cc1e985c513be01ec10480b319d901d6001909a80c7018c029809280c70514098800307da01d403d8063213613ec5ca802d0efa230203ac1450262000c1f68a8709f60ee41e18dbc80c746ec62640038a0e034427580031716078404a86f302ea01ec54840038a0e13ac043806300f601d403c80d100a629c44ef855d150e4c3c733809523e612743c9879d0c460b5c16c86f30eb61e843848171032e05440bf86fb0e021bf405187bb07a20ebc1cc84e708da156c001835306f1021e01e80530a0e051406880870cde13ac1f681750de61d0417382d301121d842bd8287019502261f691ba810f0fb43b0857b010e310c7a480891e1e2aaa043c3ed00e646cc863929480df0b6c2d8406183fa2baa029c053266601bc03080110382022a037cfab00a501860308a3700a600f4999817727c6019429a824b153d018651b805315da0184024892300322f04129800d153e0c3c10287d500ca3e2c5004061824e014e0298061030628dc594878b173101860c188c700a62ca416a8aed04162a7c03080cd000a0b84a4f8bc080c31a44066804c80a7004c2838051000a13ac0298b1b14522e2c16a83b90e3d014e009805109d6014c0308951130e0b54261820b02390186029801300a20014275806114c201ae104810680a7004c2838051000a13ac50f8b11135a1cec0a992050e8e014c5434061826e12749bb87470f361d62029c6f502e501462858012807b01843438683007a014c108821503e2256201ec03d00de026431f86410e5e18fc66a403d80c2405434180510d0e01ac146806f0c7e00f2037c09900c2040402886870c7e1a0c100848b065101ae0438061816a01bc052864107860014035806080df1254037409980de02645e7806e816b01bc31f864108490296037863f0c8202642128bd6813318fc3208495071d01be028812280d710542058c1880c3305c2068c2080a318fc816805100ce3032028c63f00c201448a8406180a2084403083870dc501a6901808280c318fc1088068807b45445f1400b840e01aa002c00b007a004c002863f0aee492a01ec03d00de002c32d813521365294275817d268e001400581b5142100f60308209007a0264175403d814a01bc3a3879b0016196ca52801502fa489c01e40a5826a00f4030813104120bac96c87410eb64084052406f816a002c03780051666034c5b280d5069a0d4458481b5142a0364565927f02ee112a06cc06f01a62d940058005036a285409a879e81ab01bc5998005001603540da8a1481ab01bc0698b65026a0de4a53875a81a702d4005806f01a619740be8b0905aa0d44126803c81a7529400540b580de0354005865b01a602d458682d500c2002ca52873d007a04dc10b40d5816a2e0a069c061001600f432e94a50e7a04dc02c406f80c2171c037813506b502de04f8209254101be03780a58a6a0014005863f256642fc1a3891e80df01840058535000a1e2485f83470a821754501400581a602d40378ad1000a2c349f087450f8a0b549fe8689001604d45c392f30b06) (ReplayFast.packedGroup 6 0x175c02487d50f2e00f401185c7107603b40d480a4807b10ec2eb87d50f8647fc17a803184120292008c007000602542a480310bc217e42f885f70092003c2c0843b0bae1f543e18757000a16ec282854f0d421a6c25782c90022126c06f803d141e20ec0a140318a92025400380030a7219f401885df001e160c02a85bb0a9e3cdc24d8625094227d40554055812a00c402a8007000614e433e8005012e197c27c8048812f025400387fb0006003c21d85df00c3084407f83291cb5015602a83610d4901561b180950c6a237402a80050b761a7c0fb4055812a197c0248635000e000c00785830eae1efc3e891f504a6203a018c095001e015400c803080ab001c001843b0a72025402a865f0092235c04b4055800e000c04a86a500aa01848808b0e80c3012421d8539012d015635280070ff6456c0018095131600141db843b042203fc73691a9218e1f1c0308e770f0e0f1c0d3805507f6321a018c00700060254007843b006200fc3524031800e000c29c80950cc2197c024809d092a16ec0608b0f0aca062c1908031108d02760248097800a3e848ca405b85c6061202cc0cb00b202d201fc1c5007e0b1c00c804e807f0064036810d0932438200cc5df0692076c8f382cb02aa484c9e2849309320ac418a400f801e231c04b400f80b603640628541001e035400c80e30d021cc401f809c80b7016c0018097018a0064054804509d614e414f8f8b04160bac0f2805280b7025c02d8044812f027c0628097004b0094001409f819a027c102809c819b034c29e800f01aa0064054810901a20d4406680c501c6042a084c0cd018a025c0018019001e0354071810909d20d34085c7830139042629e80d2819b025c03cc0790005025e00c80e301a614dc04b87630f861a043a480c50416533406280d304164f2404f8595097a011204bc0d30a6e006400780d50152038c04b88f701a1025e16d834501a614dc00c80a901c620147ca80cd0aa64e1414288608023004404b400980220022032c01100c900c6008803080af004402b41078022045a025c01100950406008828a8093004402440ff8022454207ec011126503e6008814681e300441de40ef80221ef2076c0110e5d03a600888b081c70044a1240df8022246a06ec01113c9036e00889f281b3004452040d580222d6a069c011174503460088b2c819b00445db40cb80222ab2063c01115b503160088af4817f004457c40b580222e9a059c011141902b60088a448157004457240a980222f2a053c01113fd02960088a8c81470044512400f83b60044520800f1266028c00c94250d021d24902806481470044596800f266605dc03281db148204c449991ad032d027e0088ba314820064a12887e804b150c03a400f8022003c012891314822e8c00c9425277d009603c8024801f003c012c01103b6290404e821115ea0814053809f000a028c28285bb0a9208a40128e831a81028e0088ba314aa016204fc011019a0edc2e88b2d277a51ba04ec011155101be2e2800480330044554801100de2d6c00c8b2d030e083c024406f813e0da4330809d000e01bc1ba8328813f0044596800700060274520853b27ae1a043a4819a813b152c03a8011127602741b6836b008a13ac41a836b06da152c1a3887d0c6a21ec2be409d8022001c0018bb709422bd49eb8fb70092160485693c1165900e6252800280570bfc0014011911a00440ff8038802300ac036801081374b94001402b805602a204cc3ad076e0a7c002930b0005025e2698891093618cc0018fb70d4e1a94024854f0bc2161203cc3450bbe01e204ad24d0ae2025432c86a724460e04a1c4095a5ce19643538095249a142c0028097013246ec31c4099a49a142c28383c2812f19649ac922305ee013204ac57b2499022e0d68906811318c4002402d8bbe00b2038c63900090186253858700c1005e038808b002e196c84d9483169652942758005012a0054300899280e3005c29a85410a7a14e4503801500061294455850709a204ac036909b075a2b0c0558067841606ba00bcb4d002e019c5a580710fea1f0404491fe8117022c5374095864e0012045c2090156022c5a682ad05aa2bf403887f50f82027a045c1d70156022c0018095012e00542839307075a086204bc059012b04ac4558015026e264a045c08b002a025409585a0812b075c10483d70155022e05582090116127c36f8afd0cba264c04b8e690009022e33c867d169e001c0014089841229ba01ec03d0235009e01e8026810f00f49f14079807a4a3203bc03d044d01b601e913680d700f41434061807a07e2027c03d2551013601e83a6805b00f4347400d85b602b2004c131145d000e006808714e200b4002899500f601345a880090006152c027850704462d1c27a83d319d2433ca5685e8809f0034538802d000a265400a84fb00d50136016800d000a002484d8a7109d626540358093002900b6004850b1e8a00242858013019d00a633c88f6801b00f40048003001a01b484d400d809e0024016820b001a00a4030804d0a16001404b945517290136014800d005a082c004804f00c219e402680770e921a0403c8097000a4e9c12e4079972a4c14543407780120bac09b90411621018600187bf0f923c7c3e8874905ca0bac1698137172a0d1c8c28b96809f0024016820b001a)) (q (ReplayFast.packedGroup 6 0x404c6fe816d202a3322030c16f02d6332481d8dfc80a33d140034047807e2a3c021c3bb0a7a06fc07a403f800a024c0034029800a0c7a00cc007012a00645478007000a004c04a80191632010c0c38ba0804b00140218006803300640098029000a001c00a8e4500860092014c005002a006425c8028804b001400a83510a221cfc3a58061135d00660038005002a004c52e80431626171c2ea8ab1003214d403a4013807e00445478679008e004c0458025272e4b62012c011151e009425085531e6e2a2a01fc005000e4e9c023805100f6005400980d1029604c401f4051800e02544da811d01a2043201fc007041200fc08e404793a6001c009813109724e9c104803f813e01ec7cc82ea802715040094019800a005433c802906b62972009c007012a2e4c33c8a851356082409892d8800b001c0288019002600140318096800b011c0688211007e076c0a280051b19004e0038067042200fc0ed8145063a004c0348d8d034202bc400406981a2011a009c00703b6019c18e801309d6020c04b80d72585011e00380f5008e04dc00984eb007e01441e1825701e61e743a4801903b6001c033803f028a0c7410880691b05011e01f8a8b000e00fc0338011151e0c7452e80f5002613ac0028051150a095c02380a100fe021c5264097807e4e5a033c007006e0144033409180c603da033c1db007e00140a2804880cb0f0c12b8ed680b73ef400740599d0a32240608e6e807f0244003400f807e331401f800f1dbd00de910800680433ef4a568ec901de3b32007c0df1db9002e05e80068013426c003c021000e00dc0078066800f0164005805b00220084007800900ca001c1d6809a80b302941058021000e016406880970cf2008c0e140978022032a02cc021000e004405d80970cf20162052c011001e002401080bf006f03fc33c8007001600dc0e140658022082c05f405982320192007c019000a003c07f800b006e3f32017c02329b1002e00580190022001407f802100b219e408b400b802200bc0058009018d002e008802f016a19e400580a4805f002c008802f004219e4003800b0022070c1058009020d00be017802101590296010820b0229002e010800a814714e403c400b8776019c0528011001602d2033c0110011002e06380150016028a01fc03f01ba0424664403f8222333a006c00d198603e4769400d821603bc6624009804a00fc00482db121a094c0338177001a003a004c06702ee003c071806d000e231c00486810e9245949da4067801e00fc0368007068a0cf412980668013001c08080e90052002405a409b801e038c09e40999d9203f4765409784160cc430d86d880af312c6e680a91b9d014e6258dcf01ba370a01cc0111f450086010801100a6082c03b800f01c613ac78580b5006e01947e68057038500862a5806d068e0114275809b010a00e404b863b00060264a11802126fa412204bc0850a960d1c759833b067e0abc0ea883b10f6025c2be409b801e19e402983470a7210ec3b1820b24ce3e2c17282530c4a0b4c51f40398072026c04c8849012e4ec2029c06d001e01dc2758011017e03fc78580c7006e01940298fcd00af14e402b401b83b6006a047d2f10005019e21d9266809336cc0248da71f7a36a406e8109188636b4082808e809303340628dad295a36a2004c139015900160ed8005001200640ed80050116034451a82110786008c739400980a203b2002c1db012204ac032800501b6234c28288ad0b76077425490370492030a002c09100ca019c24684950012027c01b80a7009212ac04e92bd28fe0012033c12b00ce036e04880650032152400480ff0422036c25580490d26027473e40a7812201940ed80a681b7024403280a78262029a033c067070e183a053c0910032036c007820b068600dca4e82d305aa029c33185db06be05ea08cc1310159045e00392d880af00e402b4115800e070a089c49509560244049411181f23ba2087c50d03ea19ca086c6790175001620b800482170fbc002410987f2001207ec3f5000903e61fd800481e30ffc00240ef880e001206fc41300090376200800481b3102c00240d587fa001203dc07b0009034e2e5800481a3174400240cd880a0012062c3f3000903062068004816713ec00240ab87e20012054c4150009027e27a8004813b0f4c00240038a5a000a04cc5310005025e2af8002810b0624001407f8a86000a033c01103bd018632a8f9e80b700441704055868e016a025c21d010900de0088036801b14e436940078a8203f407788c701b61294003853501ba081ca3c875d0132012c0538663001a0ca40598e4316b9012e16a949d001d001e07e800701de129402582e1115a0eb4095854100aa012403380da80970124030804b0bc6003a025c0050092018432685410eae012c24b406181fa001c2a080ac80ab231c077403d86a2297a018c65d085a3e4a011c3b700090046008807f012a001c0018539001e160c21d80f1007a1a8c2a785150f5e1ec43e187970f0a1f5c8fa8023000a03e43ab922f08ba069c8d48049081e09a41ca8f01018d008e0038003012a003c21d801101e214e403f803d0d46153c28a87af0f861fec8ad8023208e00c48ff4023892a159c04a8023062e183c40f8060807b02540038003001e004403f843b01e2456c2f085f90be2) (q (ReplayFast.packedGroup 6 0xf0c00a806300ee02ec0098019807e005406680d525c5004e2ef8005015e009430482db000e17cc0094005807e00540318001013602b4068814e8003008400c80290b8e082400080b705a6009c00e4001807e008400a8019000a00a410485c7003e16640158087016a0d14000804104dd00ae00c80290b8e19e4051835a805300fc0108019011e00a49cb807902be2a2a014c03f011e005400289ef14ba02d416d8027017e01ba013c005007609bc29c802a803300fc01080270b8e006400a806d00222b740c3814b163202d44da80bf00f5009e01f8011151d006600880188043008410485c70a7a00ea010c0f50042003409b8085012e01bc03192bd0f8e1e6c01386250989009e03184c50086132200fc00504420d449b782f11032188c1aa4007800e21da00cc03f0032289a00ec03f00060072005c03f010500162f186790bc2002c00680b500fe13ac0168005069a00a41b28367003e177c1a2887b0c11007e02290b513c500162f0800d000a166400f80b505b60c6c01383450095009e0648026803f178400680b50b32073c02540058b3200cc01b8005039e0002002c59923b20a9c119801f006a2434315868b000900b600685e30b3219e42f0809701a600e403d8209008e26ec04e8e7d005a14d401740398bc2178c005800d0b32025c01c80d3008e33b403e809d006600dc8ec814b121a2b8a01cc08d106e053401c402d8422177c08f802c8017002c2f180a48017178c053803d002e027406985990bc201ec005804719da10b441b860e808f52b41f4881d0c1e177c065403d812e00f42cc80c0808712dc25a805d05cd00f6176800c800303ac000403785fa0002019c2f9000100a617b8000804302d4006401d803227aa00dc0090af600242bb8075015e006c05f80c505b6013403593590196183a00dc0af007e02fc8dd8088802701ac038400d80520002001c0030086023a001c00104c6084406d80bf002600340018145057601ec1038d7d106e30f2009c0010052025c0008029002603d400180db0035004e009894c8037081417587450f8a02540318e0e801b000400180db002a003407a80a90a7e003c04a8090801f015c000400d8002000c00a826300520034055853f012e02cc06680d925c5003600080030052081404b80150166005c24e806301c1000e06a808b0006003405e80d1040a407433d89d306610036001901d01160aec13180bd146a01ec06892ff0a45000e11885d5011500060338051017200040b191190242007401b941b204a404c81d800f2226000c00880490b1603d4023800d254a04c44ea83510155003601b8ed1001a044c7bc400f800200dc00180012076003a001c3e707d200cc0728166800300dc00d8051017200440008abb07d2035c0108cc0800301440328003009e0684118801b0172000401e80fb1d9601540c9403d80a201940018145002200f43b8400180a20194001804f034208c405c805300020156110808a80a71c947888fbb020602041418800809f01440328003028a006c6d28011007b031c06f401b80a20194001814501720044024875503420d4406a400380a202e48dd8002801b0264660400380a215ec001800d00a2019405c810f00b50036030805100ca02e4006810f07d2014c07380e5009e221a001c05900c2000c008805100ca02e400d803d28764df4364805f001a00dc1f3403d8006014407a8011008e152c3b88571199a00f42a98072807b00f400b40038022011c33c805101ea01942b880d7018e0164030800310be01540348ccd0aa6297c5428537267901a6028806501724df459b8f63001901662bd805080a708d411b80350f9900c6034803100a601940a2854b09d6004479883e3019e079c02c93fd0cf2024c29e939a8063018406d807e800f00c40034005800a02c206fc00521c1037608e800681b7001412240d9800a288a06bc0050d2d035600282c2819f45cc00340cd800a147a065c0051e2d03260028f32818f001477640c5800e0014a1c40c3800a1e8a060c005174902fe7348006817b520c00340bb800a202a027c005009d02e62858006816b197400340af8cb6001a056c005141500560028014815700144eb40a9800a2522053c005133102960028a74814300144cb409f800a2bfa04dc00514e5025e9d3800680a7014c034c06100af0014067800680a7373c02980971b3e015c6dd80c1106e312a02bc053012e367c438806900ad014e6e1805301aa03146e68f491b75025e04b8dbb01823efc625409783a24d8204ac0071cd20342049c007012a018401493a7012e082406880930032253403d8cf71f2e3a1204bc007274e03d404f8077011d0256542809300322872049c00700c200a49d380d1041201b41088e84811f00644ed4087803227e2042c4eb00fd020e00c894c80ff3e4c0034017800a005a039c347010a023a001c0050a9615c41a380850006075405c4061800e19dc0308ee700fe01cc76e407f80fe020c55d8cc8810701fc0308ee701b23ef476b407f800e018484d407381e202ac6648f771dad01860348ed700ca0184403406987860196283800680c3001c0328cc9104a0182032c06500cf20940034065800e405481d91bb1b5a37f40b5850b1dcd0186039806120ee0322030c00700c2141c2858f31199201ec0324061800e3b9c33a80611b5a) (ReplayFast.packedGroup 3 0xf00360004009800d000a00040098011000e19e400180090412034403d814b0016028c19840138022000400989cb01ea06e433c80d10a7a0cc2009c0b300ee000a006c03f135d002e01f8ad6801300fc5444007807e2e82001c03f0786003401f80030016007404780230bbe034403d800719c5000e01f8003028a037401f8063026e370406884b9037d0016002803f002a000405e80970a7a005c04f84db0141001601f801500c6004c00f802101760064002800901aa00c42ba8074804301dc00fc03f0185004e01f80150002004c27580b300120282009c03f091a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34517 : (runProg 6 (evenMask 217) (s34517,get4 s34517 0) p34517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h50 h64 h76 h80 h84 h90 h93 h102 h107 h112 h116 h117 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u48 := (R u112 Z2454 112)
  have u114 := (R u50 Z2560 50)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u54 := (R u62 (R u50 (R u38 Z2789 38) 50) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34517 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u26 Z866 26),Z4965,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1828,(R Z6546 u28 28),Z1828,Z1828⟩,⟨(R u120 Z2907 120),(R Z7254 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z164,(R Z4142 u84 84),Z164,Z164⟩,⟨Z1121,(R Z5136 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2018 71),(R Z6796 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),Z7553,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4575 u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1375,(R Z5439 u117 117),Z1375,Z1375⟩,⟨(R Z2264 u48 48),Z6884,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3449,Z7824,Z3449,Z3449⟩⟩,⟨⟨Z626,(R Z4801 u76 76),Z626,Z626⟩,⟨(R u80 Z1638 80),Z5700,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z7086,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3935,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z5016,Z926,Z926⟩,⟨Z1849,(R Z6694 u116 116),Z1849,Z1849⟩,⟨(R u57 Z2945 57),Z7308,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4207,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5171 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z6814,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3257,(R (R Z7595 u28 28) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z427 65),(R Z4619 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5479 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2330,Z6903,Z2330,Z2330⟩,Z3521⟩,⟨⟨(R u80 Z680 80),(R Z4841 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1695 65),Z5782,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,Z7124,Z2629,Z2629⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4014 u76 76) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,(R Z5052 u117 117),Z976,Z976⟩,⟨(R (R Z1920 u102 102) u117 117),Z6737,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7499 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4334 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1204 u56 56),Z5237,(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R Z2157 u58 58),(R Z6839 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3351,(R Z7691 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z484,Z4732,Z484,Z484⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5613 u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6949 u28 28),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3564⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4878 u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1753,(R Z5833 u117 117),Z1753,Z1753⟩,⟨Z2665,(R Z7150 u116 116),Z2665,Z2665⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),(R Z5094 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,Z6757,Z1977,Z1977⟩,⟨(R u121 Z3057 121),(R Z7528 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4474,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5280 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2198,Z6860,Z2198,Z2198⟩,⟨Z3412,(R Z7753 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4756 u76 76) u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u93 Z1583 93),(R Z5663 u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u112 Z2430 112),(R (R Z6999 u28 28) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3620⟩,⟨⟨Z811,(R Z4916 u84 84),Z811,Z811⟩,⟨Z1803,(R Z6062 u28 28),Z1803,Z1803⟩,⟨Z2825,Z7206,Z2825,Z2825⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u50 (R u26 Z879 26) 50),Z4983,(R u50 (R u26 Z879 26) 50),(R u50 (R u26 Z879 26) 50)⟩,⟨Z1832,(R Z6558 u28 28),Z1832,Z1832⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7262,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4154 u84 84) u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1126,(R Z5152 u84 84),Z1126,Z1126⟩,⟨(R u71 Z2023 71),Z6801,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3207 126),(R Z7568 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4586,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1379,Z5449,Z1379,Z1379⟩,⟨Z2282,Z6889,Z2282,Z2282⟩,⟨Z3458,(R Z7830 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u93 Z635 93),(R Z4808 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1654 u128 128),Z5707,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2548 121),Z7091,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3974 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z942,(R Z5021 u107 107),Z942,Z942⟩,⟨Z1857,Z6717,Z1857,Z1857⟩,⟨(R u121 Z2949 121),Z7326,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z268,Z4223,Z268,Z268⟩,⟨(R u71 Z1163 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z6818,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7608,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z436,Z4644,Z436,Z436⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5486,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2339,(R Z6907 u28 28),Z2339,Z2339⟩,Z3528⟩,⟨⟨(R u80 Z690 80),(R Z4848 u76 76),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u65 Z1703 65),(R Z5791 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,(R Z7130 u28 28),Z2651,Z2651⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4031 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,(R Z5060 u84 84),Z983,Z983⟩,⟨(R u38 Z1925 38),Z6742,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z3021 57),(R Z7510 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4363,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1217 120),Z5250,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2162 u58 58),(R Z6843 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3357,(R Z7733 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z491 u90 90),(R Z4738 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1541 126),(R Z5620 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6957 u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3570⟩,⟨⟨(R u71 Z742 71),(R Z4896 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u114 114),Z5868,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2674,(R Z7156 u116 116),Z2674,Z2674⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4091,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5101 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z6761,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7536,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4480 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5287,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2212,Z6865,Z2212,Z2212⟩,⟨Z3424,(R (R Z7761 u28 28) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z548,(R (R Z4763 u76 76) u84 84),Z548,Z548⟩,⟨(R u93 Z1592 93),Z5670,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2443,(R Z7025 u116 116),Z2443,Z2443⟩,Z3645⟩,⟨⟨(R u1 Z823 1),Z4925,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),(R Z6194 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2848 u56 56),(R Z7217 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4992,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1836,Z6570,Z1836,Z1836⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z7268,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨Z194,(R Z4171 u84 84),Z194,Z194⟩,⟨(R u7 Z1132 7),(R (R Z5157 u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u112 Z2061 112),Z6806,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3211,(R Z7586 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),(R Z4603 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,Z5465,Z1388,Z1388⟩,⟨Z2300,Z6893,Z2300,Z2300⟩,Z3503⟩,⟨⟨Z652,(R Z4828 u76 76),Z652,Z652⟩,⟨(R u1 Z1668 1),(R Z5759 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R u50 Z2582 50) u54 54) u58 58),(R Z7097 u28 28),(R (R (R u50 Z2582 50) u54 54) u58 58),(R (R (R u50 Z2582 50) u54 54) u58 58)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3983 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R Z5028 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1866,Z6723,Z1866,Z1866⟩,⟨(R u121 Z2955 121),Z7338,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4240 u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1171 71),Z5212,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z6826,Z2136,Z2136⟩,⟨Z3322,(R Z7628 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u26 Z452 26),Z4701,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u93 Z1484 93),(R Z5589 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2346 u125 125),Z6913,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3534⟩,⟨⟨Z703,(R (R Z4864 u76 76) u117 117),Z703,Z703⟩,⟨(R u50 Z1715 50),(R (R Z5807 u107 107) u117 117),(R u50 Z1715 50),(R u50 Z1715 50)⟩,⟨Z2657,(R Z7134 u28 28),Z2657,Z2657⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4044 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z996 u28 28),(R Z5065 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u38 Z1931 38),(R Z6746 u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3031 57),Z7518,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4431,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),Z5257,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2183,(R Z6847 u28 28),Z2183,Z2183⟩,⟨Z3378,(R (R Z7739 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z500,(R Z4743 u76 76),Z500,Z500⟩,⟨Z1560,Z5627,Z1560,Z1560⟩,⟨Z2412,Z6976,Z2412,Z2412⟩,Z3609⟩,⟨⟨(R u71 Z749 71),(R Z4903 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1767,Z5998,Z1767,Z1767⟩,⟨(R u50 Z2682 50),(R Z7168 u116 116),(R u50 Z2682 50),(R u50 Z2682 50)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4116,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5119 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6767,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7543,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4506,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1363 u28 28),Z5305,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2246,Z6869,Z2246,Z2246⟩,⟨Z3430,Z7799,Z3430,Z3430⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4772 u76 76),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1598,(R (R Z5676 u107 107) u117 117),Z1598,Z1598⟩,⟨(R u112 (R u80 Z2487 80) 112),Z7040,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,Z3653⟩,⟨⟨(R u65 Z843 65),(R Z4933 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,(R Z6363 u28 28),Z1820,Z1820⟩,⟨(R u120 Z2856 120),Z7223,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5000,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1842,(R Z6622 u116 116),Z1842,Z1842⟩,⟨(R u57 Z2941 57),Z7283,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5164 u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6810,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R Z3234 u64 64),(R Z7591 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4615 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,Z5472,Z1392,Z1392⟩,⟨Z2319,Z6897,Z2319,Z2319⟩,Z3509⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4834 u76 76) u117 117),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1680,Z5766,Z1680,Z1680⟩,⟨Z2613,(R Z7105 u116 116),Z2613,Z2613⟩,Z3712⟩⟩,⟨⟨⟨Z35,(R Z4002 u76 76),Z35,Z35⟩,⟨Z969,Z5035,Z969,Z969⟩,⟨Z1871,Z6728,Z1871,Z1871⟩,⟨(R u121 Z2962 121),(R Z7491 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4320,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,(R Z5218 u117 117),Z1182,Z1182⟩,⟨Z2147,Z6834,Z2147,Z2147⟩,⟨Z3328,(R Z7646 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u26 Z459 26),(R Z4715 u117 117),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5597,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6925,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3548⟩,⟨⟨(R u7 Z720 7),(R (R Z4871 u76 76) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u50 Z1726 50),(R (R Z5813 u107 107) u117 117),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R Z2661 u116 116),Z7146,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4055,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1049 u29 29),(R Z5072 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R u38 Z1945 38) u54 54),Z6752,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u121 Z3045 121),(R Z7524 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4455 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5273 u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2188,Z6856,Z2188,Z2188⟩,⟨Z3385,(R Z7744 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z518,(R Z4750 u76 76),Z518,Z518⟩,⟨(R Z1577 u29 29),Z5645,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2423 u48 48),(R Z6990 u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3614⟩,⟨⟨(R u112 (R u80 Z799 80) 112),(R Z4909 u84 84),(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨Z1789,(R Z6022 u116 116),Z1789,Z1789⟩,⟨(R Z2741 u54 54),Z7202,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3808⟩⟩,⟨⟨⟨Z159,(R Z4130 u84 84),Z159,Z159⟩,⟨Z1113,(R (R Z5129 u84 84) u107 107),Z1113,Z1113⟩,⟨(R u71 Z2010 71),Z6776,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7547,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4555 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,Z5312,Z1369,Z1369⟩,⟨Z2256,Z6878,Z2256,Z2256⟩,⟨Z3443,Z7809,Z3443,Z3443⟩⟩,⟨⟨(R Z620 u29 29),(R Z4779 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5683 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u112 (R u80 Z2495 80) 112),Z7082,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,Z3666⟩,⟨⟨(R u65 Z853 65),Z4956,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,(R Z6534 u28 28),Z1824,Z1824⟩,⟨(R u120 Z2860 120),(R Z7248 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u50 (R u26 Z873 26) 50),Z4979,(R u50 (R u26 Z873 26) 50),(R u50 (R u26 Z873 26) 50)⟩,⟨Z1829,(R Z6550 u28 28),Z1829,Z1829⟩,⟨(R u120 Z2908 120),(R (R Z7255 u28 28) u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z165,(R Z4144 u84 84),Z165,Z165⟩,⟨Z1123,(R Z5137 u84 84),Z1123,Z1123⟩,⟨(R u71 Z2019 71),Z6798,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),Z7557,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4582,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1376,Z5444,Z1376,Z1376⟩,⟨Z2266,Z6885,Z2266,Z2266⟩,⟨Z3451,(R Z7825 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u93 Z628 93),(R Z4803 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u80 Z1640 80),Z5701,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z7087,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3939 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,(R Z5017 u117 117),Z935,Z935⟩,⟨Z1851,Z6713,Z1851,Z1851⟩,⟨(R u57 Z2946 57),Z7312,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,Z4208,Z247,Z247⟩,⟨(R u7 Z1149 7),(R (R Z5183 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2105,Z6815,Z2105,Z2105⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7596 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4631,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5480 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2332,Z6904,Z2332,Z2332⟩,Z3524⟩,⟨⟨(R u80 Z682 80),(R Z4844 u76 76),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1698 65),(R Z5784 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z7126 u116 116),Z2632,Z2632⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4016 u76 76) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z977,(R Z5053 u117 117),Z977,Z977⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z6738 u28 28),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3018,(R Z7502 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z312 7),Z4339,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1205 u56 56),(R Z5238 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2159 u58 58),(R Z6840 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3352,(R Z7693 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4733 u76 76) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5615,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6951,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3566⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4879 u76 76) u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5834 u117 117),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u50 Z2668 50),Z7153,(R u50 Z2668 50),(R u50 Z2668 50)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4083,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5097 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z6758,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),(R (R Z7529 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4475,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5281 u107 107) u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2207,(R Z6861 u116 116),Z2207,Z2207⟩,⟨Z3413,(R Z7754 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4758 u76 76) u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1586,Z5664,Z1586,Z1586⟩,⟨(R u112 Z2431 112),Z7010,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3621⟩,⟨⟨(R u1 Z814 1),(R (R Z4917 u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),Z6114,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2836,Z7207,Z2836,Z2836⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u50 (R u26 Z882 26) 50),Z4986,(R u50 (R u26 Z882 26) 50),(R u50 (R u26 Z882 26) 50)⟩,⟨Z1833,(R Z6559 u28 28),Z1833,Z1833⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7263 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4159 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1127,(R (R Z5153 u84 84) u117 117),Z1127,Z1127⟩,⟨Z2024,Z6802,Z2024,Z2024⟩,⟨(R u126 Z3208 126),(R Z7578 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4589 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1384,Z5452,Z1384,Z1384⟩,⟨(R u112 Z2285 112),Z6890,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3498,Z7833,Z3498,Z3498⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4809 u76 76) u117 117),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1659,(R Z5753 u107 107),Z1659,Z1659⟩,⟨(R (R Z2556 u114 114) u117 117),Z7092,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3975 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,(R Z5024 u107 107),Z943,Z943⟩,⟨Z1859,Z6719,Z1859,Z1859⟩,⟨(R u121 Z2951 121),Z7332,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z287,Z4235,Z287,Z287⟩,⟨(R u71 Z1165 71),(R (R Z5189 u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R Z6819 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,Z7614,Z3318,Z3318⟩⟩,⟨⟨Z440,Z4647,Z440,Z440⟩,⟨(R u93 Z1475 93),Z5501,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2342 u125 125),Z6909,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3530⟩,⟨⟨(R u80 Z691 80),(R (R Z4859 u76 76) u107 107),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1704 65),(R (R Z5792 u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z7131 u28 28),Z2652,Z2652⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4032 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,(R Z5061 u84 84),Z986,Z986⟩,⟨(R u38 Z1926 38),Z6743,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u57 Z3022 57),(R Z7512 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4364,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1223 120),Z5253,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2166,(R Z6844 u28 28),Z2166,Z2166⟩,⟨Z3359,(R Z7734 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4739 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),(R (R Z5621 u107 107) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6961 u28 28),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3572⟩,⟨⟨(R u71 Z745 71),(R Z4897 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5871 u117 117),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2676,Z7158,Z2676,Z2676⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4103,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R Z5115 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z6762 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7539,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z334,Z4483,Z334,Z334⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5288 u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2242,Z6866,Z2242,Z2242⟩,⟨Z3425,(R (R Z7764 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z550,(R (R (R Z4764 u76 76) u84 84) u117 117),Z550,Z550⟩,⟨(R u93 Z1594 93),Z5671,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2453 u107 107),Z7026,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3647⟩,⟨⟨(R u1 Z825 1),Z4927,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1817 u107 107),(R Z6195 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2849 u56 56),Z7218,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4993 u107 107),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1837,Z6602,Z1837,Z1837⟩,⟨(R u57 Z2938 57),Z7274,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5160 u84 84) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6807,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨Z3231,(R Z7588 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z396 1),(R Z4604 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1389,Z5468,Z1389,Z1389⟩,⟨Z2310,Z6894,Z2310,Z2310⟩,Z3505⟩,⟨⟨Z657,(R (R Z4829 u76 76) u107 107),Z657,Z657⟩,⟨(R u1 Z1672 1),(R Z5760 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u50 Z2584 50) u58 58),Z7099,(R (R u50 Z2584 50) u58 58),(R (R u50 Z2584 50) u58 58)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3984 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),Z5031,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1867 u116 116),Z6724,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2956 121),(R Z7358 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z296 u102 102),Z4246,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1172 71),(R Z5213 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2140,(R Z6829 u28 28),Z2140,Z2140⟩,⟨Z3323,(R Z7633 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z453,Z4703,Z453,Z453⟩,⟨(R u93 Z1485 93),Z5593,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2347 u125 125),Z6919,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3545⟩,⟨⟨Z705,(R Z4866 u76 76),Z705,Z705⟩,⟨(R u50 (R u38 Z1718 38) 50),(R Z5809 u107 107),(R u50 (R u38 Z1718 38) 50),(R u50 (R u38 Z1718 38) 50)⟩,⟨Z2658,(R (R Z7135 u28 28) u116 116),Z2658,Z2658⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4046 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R Z5068 u84 84),Z1023,Z1023⟩,⟨(R u38 Z1935 38),Z6748,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u57 Z3032 57),(R Z7520 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4436 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R Z5268 u107 107),Z1235,Z1235⟩,⟨Z2185,Z6848,Z2185,Z2185⟩,⟨Z3380,(R Z7741 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z503,(R Z4746 u76 76),Z503,Z503⟩,⟨Z1562,(R Z5628 u117 117),Z1562,Z1562⟩,⟨Z2413,(R Z6980 u116 116),Z2413,Z2413⟩,Z3610⟩,⟨⟨(R u71 Z751 71),(R Z4904 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,Z6002,Z1773,Z1773⟩,⟨Z2686,(R Z7170 u116 116),Z2686,Z2686⟩,Z3803⟩⟩,⟨⟨⟨Z141,Z4119,Z141,Z141⟩,⟨Z1103,(R Z5122 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z6768,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7544 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4508,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),Z5306,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2250,Z6871,Z2250,Z2250⟩,⟨Z3433,Z7800,Z3433,Z3433⟩⟩,⟨⟨(R Z570 u28 28),(R Z4774 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1604,(R Z5678 u107 107),Z1604,Z1604⟩,⟨(R u112 (R u80 Z2489 80) 112),(R Z7043 u28 28),(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,Z3658⟩,⟨⟨(R u65 Z845 65),Z4935,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,Z6370,Z1821,Z1821⟩,⟨(R u120 Z2857 120),(R Z7225 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z5001,Z917,Z917⟩,⟨Z1845,Z6634,Z1845,Z1845⟩,⟨(R u57 Z2942 57),(R Z7285 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4186 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5167 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z6811,Z2083,Z2083⟩,⟨Z3254,(R Z7592 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z421 65),(R Z4616 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,(R Z5473 u107 107),Z1393,Z1393⟩,⟨Z2320,Z6898,Z2320,Z2320⟩,Z3512⟩,⟨⟨(R Z677 u30 30),(R Z4836 u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1689 65),Z5767,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,Z7107,Z2619,Z2619⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4010 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R Z5047 u117 117),Z971,Z971⟩,⟨(R u38 Z1879 38),Z6731,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z2963 121),Z7493,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4322,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1193,Z5220,Z1193,Z1193⟩,⟨Z2149,Z6835,Z2149,Z2149⟩,⟨Z3333,(R Z7648 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u26 Z460 26),(R Z4716 u117 117),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5608 u107 107),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u62 Z2358 62),Z6926,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3550⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u50 (R u38 Z1729 38) 50),(R Z5828 u117 117),(R u50 (R u38 Z1729 38) 50),(R u50 (R u38 Z1729 38) 50)⟩,⟨(R Z2662 u116 116),Z7147,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4063,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1051 93),(R Z5090 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R u38 Z1948 38) u54 54),Z6753,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u121 Z3046 121),(R Z7525 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4463,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5275,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2191,Z6857,Z2191,Z2191⟩,⟨Z3386,(R (R Z7746 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z519,(R (R Z4751 u76 76) u84 84),Z519,Z519⟩,⟨Z1578,(R Z5648 u117 117),Z1578,Z1578⟩,⟨(R Z2425 u48 48),(R Z6993 u28 28),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3615⟩,⟨⟨(R u112 (R u80 Z800 80) 112),(R Z4911 u84 84),(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨Z1790,Z6030,Z1790,Z1790⟩,⟨(R Z2743 u54 54),Z7203,(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3809⟩⟩,⟨⟨⟨Z161,(R Z4131 u84 84),Z161,Z161⟩,⟨Z1114,(R Z5130 u84 84),Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z6793,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7548,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4559,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1370,Z5433,Z1370,Z1370⟩,⟨Z2257,(R Z6879 u116 116),Z2257,Z2257⟩,⟨Z3445,(R Z7810 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z621,(R (R Z4780 u76 76) u117 117),Z621,Z621⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5685,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u112 (R u80 Z2498 80) 112),Z7083,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,Z3668⟩,⟨⟨(R u65 Z854 65),(R Z4957 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R Z6538 u28 28),Z1825,Z1825⟩,⟨Z2868,(R Z7250 u28 28),Z2868,Z2868⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z875 26),Z4981,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1830,(R Z6554 u28 28),Z1830,Z1830⟩,⟨(R u120 Z2914 120),(R Z7256 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z166,(R Z4150 u84 84),Z166,Z166⟩,⟨Z1124,(R (R Z5148 u84 84) u107 107),Z1124,Z1124⟩,⟨(R u71 Z2021 71),Z6799,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3205 126),(R Z7559 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4583,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1377,(R Z5445 u107 107),Z1377,Z1377⟩,⟨(R u112 Z2279 112),Z6887,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3454,Z7827,Z3454,Z3454⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4804 u76 76) u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1643,(R Z5703 u117 117),Z1643,Z1643⟩,⟨(R u57 Z2518 57),Z7088,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,Z5019,Z938,Z938⟩,⟨Z1853,Z6714,Z1853,Z1853⟩,⟨(R u57 Z2947 57),Z7314,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z261,Z4215,Z261,Z261⟩,⟨(R u71 Z1158 71),(R Z5185 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R Z6816 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7605,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4635 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5483,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2334,Z6905,Z2334,Z2334⟩,Z3525⟩,⟨⟨Z683,(R (R Z4845 u76 76) u117 117),Z683,Z683⟩,⟨(R u65 Z1700 65),(R Z5785 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R Z7128 u28 28),Z2634,Z2634⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4017 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,Z5056,Z980,Z980⟩,⟨(R (R Z1922 u102 102) u117 117),Z6740,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z3019 57),Z7504,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4352,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1207 u56 56),Z5248,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2160 u58 58),(R Z6841 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3353,(R (R Z7695 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4734 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5616,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 Z2380 126),Z6953,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3568⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4881 u76 76),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1760 u102 102),Z5837,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u50 Z2669 50),Z7154,(R u50 Z2669 50),(R u50 Z2669 50)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4087 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R (R Z5098 u84 84) u117 117),Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z6759,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,(R Z7530 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z331 71),Z4476,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5283 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2209,Z6863,Z2209,Z2209⟩,⟨Z3417,(R Z7755 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4759 u76 76) u84 84) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u93 Z1590 93),Z5667,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u112 Z2435 112),Z7022,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3642⟩,⟨⟨(R u1 Z817 1),(R Z4919 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,(R Z6130 u28 28),Z1814,Z1814⟩,⟨Z2839,Z7211,Z2839,Z2839⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u50 (R u26 Z884 26) 50),Z4989,(R u50 (R u26 Z884 26) 50),(R u50 (R u26 Z884 26) 50)⟩,⟨Z1834,(R (R Z6562 u28 28) u116 116),Z1834,Z1834⟩,⟨(R (R u120 Z2928 120) u128 128),Z7266,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4160 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1128,(R Z5155 u84 84),Z1128,Z1128⟩,⟨Z2030,Z6803,Z2030,Z2030⟩,⟨(R u126 Z3209 126),Z7581,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z387,(R Z4592 u107 107),Z387,Z387⟩,⟨Z1386,Z5453,Z1386,Z1386⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6891 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3500,(R Z7844 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u93 Z644 93),(R Z4811 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1663 1),(R Z5756 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u50 Z2576 50),(R Z7093 u116 116),(R u50 Z2576 50),(R u50 Z2576 50)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3978 u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R (R Z5025 u107 107) u117 117),Z958,Z958⟩,⟨Z1862,Z6720,Z1862,Z1862⟩,⟨(R u121 Z2952 121),Z7335,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z290,Z4236,Z290,Z290⟩,⟨(R u71 Z1167 71),(R Z5192 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z6822,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,(R Z7616 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u26 Z446 26),(R Z4695 u117 117),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u93 Z1476 93),(R Z5504 u117 117),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R Z2344 u125 125),Z6911,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3531⟩,⟨⟨(R u80 Z692 80),(R Z4860 u76 76),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1712,(R Z5794 u107 107),Z1712,Z1712⟩,⟨Z2655,(R Z7132 u28 28),Z2655,Z2655⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4035 u76 76) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,(R Z5063 u84 84),Z989,Z989⟩,⟨(R u38 Z1928 38),Z6744,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z3029 57),Z7516,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4366,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1224 120),(R Z5254 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2171,(R Z6845 u28 28),Z2171,Z2171⟩,⟨Z3373,(R Z7736 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z493,(R Z4741 u76 76),Z493,Z493⟩,⟨Z1553,(R Z5623 u107 107),Z1553,Z1553⟩,⟨(R u126 Z2393 126),Z6965,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3574⟩,⟨⟨(R u71 Z746 71),(R (R Z4899 u76 76) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1764 u102 102) u114 114),Z5883,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u50 Z2680 50),Z7163,(R u50 Z2680 50),(R u50 Z2680 50)⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4107 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5117 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6763,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7540,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4494,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,Z5290,Z1341,Z1341⟩,⟨Z2244,(R Z6867 u116 116),Z2244,Z2244⟩,⟨Z3427,(R Z7765 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z555,(R (R Z4766 u76 76) u84 84),Z555,Z555⟩,⟨(R u93 Z1595 93),(R Z5672 u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u112 (R u80 Z2484 80) 112),(R Z7029 u116 116),(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,Z3649⟩,⟨⟨(R u1 Z827 1),Z4929,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1818,(R Z6254 u28 28),Z1818,Z1818⟩,⟨(R Z2850 u56 56),Z7219,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4997,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1838,Z6610,Z1838,Z1838⟩,⟨(R u57 Z2939 57),Z7278,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z6808 u28 28),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R Z3232 u64 64),(R Z7589 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4607 u107 107) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,(R Z5469 u117 117),Z1390,Z1390⟩,⟨Z2316,Z6895,Z2316,Z2316⟩,Z3506⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4830 u76 76),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u1 Z1675 1),Z5763,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z7102,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3990 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R Z5032 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1869 u116 116),Z6725,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2957 121),Z7367,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z297 u102 102),Z4247,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1174 71),Z5214,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2141,Z6832,Z2141,Z2141⟩,⟨Z3325,Z7637,Z3325,Z3325⟩⟩,⟨⟨(R u26 Z454 26),Z4704,(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R u93 Z1487 93),(R Z5594 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2348,Z6920,Z2348,Z2348⟩,Z3546⟩,⟨⟨(R u7 Z716 7),(R Z4867 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u38 Z1723 38),(R Z5810 u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2659,Z7141,Z2659,Z2659⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4052 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1044 u29 29),(R (R Z5069 u84 84) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u38 Z1937 38),Z6750,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z3033 57),(R Z7522 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4439,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5269,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2186,Z6849,Z2186,Z2186⟩,⟨Z3382,(R Z7742 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z514,(R (R Z4747 u76 76) u117 117),Z514,Z514⟩,⟨Z1563,Z5630,Z1563,Z1563⟩,⟨Z2415,(R Z6982 u28 28),Z2415,Z2415⟩,Z3611⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R Z4906 u84 84),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨Z1787,Z6010,Z1787,Z1787⟩,⟨Z2735,Z7179,Z2735,Z2735⟩,Z3805⟩⟩,⟨⟨⟨Z156,(R Z4123 u84 84),Z156,Z156⟩,⟨Z1105,(R (R Z5123 u84 84) u117 117),Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z6773,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3120 u128 128),Z7545,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4510,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),(R Z5308 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2251,Z6874,Z2251,Z2251⟩,⟨Z3437,(R Z7801 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4775 u76 76) u107 107),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1606,(R Z5679 u107 107),Z1606,Z1606⟩,⟨(R u112 Z2491 112),Z7049,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3663⟩,⟨⟨(R u65 Z849 65),Z4936,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z6410 u28 28),Z1822,Z1822⟩,⟨(R u120 Z2858 120),Z7227,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,(R Z5012 u107 107),Z921,Z921⟩,⟨Z1846,Z6638,Z1846,Z1846⟩,⟨(R u57 Z2943 57),(R Z7288 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4196,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5168 u84 84) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z6812,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3255,(R Z7593 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z422 65),(R Z4617 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1427,(R Z5476 u107 107),Z1427,Z1427⟩,⟨Z2321,(R Z6899 u116 116),Z2321,Z2321⟩,Z3517⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4839 u76 76),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u65 Z1692 65),(R Z5779 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z7118 u28 28),Z2620,Z2620⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4011 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,Z5049,Z973,Z973⟩,⟨Z1897,Z6734,Z1897,Z1897⟩,⟨(R (R u121 Z2964 121) u125 125),Z7494,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4330,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1194,Z5221,Z1194,Z1194⟩,⟨Z2151,Z6836,Z2151,Z2151⟩,⟨Z3337,(R (R Z7650 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z462,Z4730,Z462,Z462⟩,⟨(R (R u93 Z1497 93) u125 125),Z5609,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6931,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3551⟩,⟨⟨(R u7 Z723 7),(R (R Z4874 u76 76) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u50 Z1732 50),Z5830,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R Z2663 u116 116),Z7148,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4071,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1054 93),(R Z5092 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R u38 Z1949 38) u54 54),(R Z6754 u28 28),(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨(R u121 Z3048 121),(R Z7526 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4464,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),Z5276,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,Z6858,Z2194,Z2194⟩,⟨Z3388,(R Z7749 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z531,(R (R Z4753 u76 76) u84 84),Z531,Z531⟩,⟨(R Z1579 u29 29),(R Z5649 u117 117),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2427,(R Z6995 u28 28),Z2427,Z2427⟩,Z3616⟩,⟨⟨(R u112 (R u80 Z804 80) 112),(R (R Z4912 u84 84) u107 107),(R u112 (R u80 Z804 80) 112),(R u112 (R u80 Z804 80) 112)⟩,⟨Z1791,Z6031,Z1791,Z1791⟩,⟨(R Z2744 u54 54),Z7204,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3818⟩⟩,⟨⟨⟨Z162,(R Z4138 u84 84),Z162,Z162⟩,⟨Z1118,(R Z5133 u84 84),Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z6794,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7550 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4570,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R Z5434 u107 107),Z1372,Z1372⟩,⟨Z2258,(R Z6881 u116 116),Z2258,Z2258⟩,⟨Z3446,(R Z7813 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R Z623 u29 29),(R Z4782 u76 76),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5686,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R u112 Z2501 112) u128 128),Z7084,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3670⟩,⟨⟨(R u65 Z856 65),(R Z4962 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,(R Z6542 u28 28),Z1826,Z1826⟩,⟨Z2869,(R Z7252 u28 28),Z2869,Z2869⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u50 Z877 50),(R Z4982 u107 107),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1831,(R Z6555 u28 28),Z1831,Z1831⟩,⟨(R u120 Z2920 120),Z7258,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4152 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1125,(R Z5149 u84 84),Z1125,Z1125⟩,⟨(R u71 Z2022 71),Z6800,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3206 126),(R Z7562 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4584,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1378,Z5446,Z1378,Z1378⟩,⟨(R u112 Z2280 112),Z6888,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3456,(R Z7828 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z632,(R Z4805 u76 76),Z632,Z632⟩,⟨(R u80 Z1649 80),(R Z5704 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2547 121),Z7090,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,Z5020,Z940,Z940⟩,⟨Z1855,Z6715,Z1855,Z1855⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7322 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4219 u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u71 Z1161 71),(R Z5186 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z6817,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7607,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4643,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5484 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2336,Z6906,Z2336,Z2336⟩,Z3527⟩,⟨⟨(R u80 Z689 80),(R Z4847 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1701 65),Z5788,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2635,(R Z7129 u28 28),Z2635,Z2635⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4030 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,(R Z5058 u84 84),Z982,Z982⟩,⟨(R Z1923 u117 117),Z6741,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3020 57),Z7506,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4362,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1212 120),(R Z5249 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2161 u58 58),(R Z6842 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3355,(R Z7716 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4736 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5617 u107 107),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u126 Z2384 126),Z6955,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3569⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4882 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5864 u117 117),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u50 Z2670 50),Z7155,(R u50 Z2670 50),(R u50 Z2670 50)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4088 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z5100 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z6760,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7532,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4478 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5284 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2210,Z6864,Z2210,Z2210⟩,⟨Z3422,(R Z7759 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4760 u76 76) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1591 93),(R Z5668 u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u112 Z2437 112),Z7023,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3644⟩,⟨⟨(R u1 Z821 1),(R Z4920 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1815 u107 107),Z6134,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2840,(R Z7213 u116 116),Z2840,Z2840⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4990,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1835,(R Z6566 u28 28),Z1835,Z1835⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7267,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4170 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1129,(R Z5156 u84 84),Z1129,Z1129⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6804 u116 116),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7584,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4602 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,(R Z5464 u107 107),Z1387,Z1387⟩,⟨Z2295,Z6892,Z2295,Z2295⟩,⟨Z3501,(R Z7849 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z647,(R Z4826 u76 76),Z647,Z647⟩,⟨(R u1 Z1666 1),(R (R Z5757 u107 107) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u50 Z2581 50) u54 54) u58 58),Z7096,(R (R (R u50 Z2581 50) u54 54) u58 58),(R (R (R u50 Z2581 50) u54 54) u58 58)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3980 u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,(R Z5027 u107 107),Z961,Z961⟩,⟨(R Z1865 u116 116),Z6722,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2953 121),Z7336,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z294,(R Z4239 u117 117),Z294,Z294⟩,⟨(R u71 Z1169 71),Z5210,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2131 u107 107),Z6823,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3321,Z7623,Z3321,Z3321⟩⟩,⟨⟨(R u26 Z450 26),(R Z4696 u117 117),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u93 Z1479 93),Z5588,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R Z2345 u125 125),Z6912,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3533⟩,⟨⟨(R u80 Z693 80),(R Z4863 u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1714,(R Z5795 u107 107),Z1714,Z1714⟩,⟨Z2656,(R Z7133 u28 28),Z2656,Z2656⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4042 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z994 u28 28),(R (R Z5064 u84 84) u107 107),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u38 Z1929 38),Z6745,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u57 Z3030 57),Z7517,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4422,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1228 120),Z5256,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2177,(R (R Z6846 u28 28) u116 116),Z2177,Z2177⟩,⟨Z3375,(R Z7737 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z499,(R (R Z4742 u76 76) u107 107),Z499,Z499⟩,⟨Z1559,(R Z5624 u107 107),Z1559,Z1559⟩,⟨Z2401,(R Z6972 u28 28),Z2401,Z2401⟩,Z3575⟩,⟨⟨(R u71 Z748 71),(R (R Z4900 u76 76) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R Z5990 u28 28),Z1765,Z1765⟩,⟨(R u50 Z2681 50),(R Z7165 u116 116),(R u50 Z2681 50),(R u50 Z2681 50)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4115,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5118 u84 84) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6766,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3107,Z7541,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z337 7),(R Z4499 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,Z5291,Z1358,Z1358⟩,⟨Z2245,Z6868,Z2245,Z2245⟩,⟨Z3428,Z7798,Z3428,Z3428⟩⟩,⟨⟨Z561,(R (R Z4767 u76 76) u84 84),Z561,Z561⟩,⟨Z1597,(R Z5675 u107 107),Z1597,Z1597⟩,⟨(R u112 Z2485 112),Z7039,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3651⟩,⟨⟨(R u65 Z840 65),Z4932,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R Z6362 u28 28),Z1819,Z1819⟩,⟨Z2851,Z7222,Z2851,Z2851⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4998 u117 117),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1839,Z6614,Z1839,Z1839⟩,⟨(R u57 Z2940 57),Z7279,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4183 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u112 Z2074 112),Z6809,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3233 u64 64),(R Z7590 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4614 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,Z5471,Z1391,Z1391⟩,⟨Z2318,Z6896,Z2318,Z2318⟩,Z3508⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4833 u76 76),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u1 Z1678 1),(R Z5764 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R u50 Z2586 50) u54 54) u58 58),Z7103,(R (R (R u50 Z2586 50) u54 54) u58 58),(R (R (R u50 Z2586 50) u54 54) u58 58)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4000 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z968 u84 84),Z5034,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1870 u116 116),Z6726,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2961 121),Z7490,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4248,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1175 71),Z5217,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2143,Z6833,Z2143,Z2143⟩,⟨Z3326,(R Z7641 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u26 Z456 26),Z4707,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u93 Z1490 93),Z5596,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 Z2354 62),Z6924,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3547⟩,⟨⟨(R u7 Z719 7),(R (R Z4868 u76 76) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u50 (R u38 Z1724 38) 50),(R (R Z5812 u107 107) u117 117),(R u50 (R u38 Z1724 38) 50),(R u50 (R u38 Z1724 38) 50)⟩,⟨(R Z2660 u116 116),Z7145,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4053,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R Z5071 u84 84),Z1046,Z1046⟩,⟨(R u38 Z1942 38),Z6751,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u57 Z3034 57),(R Z7523 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4454 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5272,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2187,Z6850,Z2187,Z2187⟩,⟨Z3384,(R Z7743 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z515,(R Z4749 u76 76),Z515,Z515⟩,⟨(R Z1574 u29 29),(R Z5643 u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2418,Z6986,Z2418,Z2418⟩,Z3613⟩,⟨⟨(R u112 (R u80 Z794 80) 112),(R Z4908 u84 84),(R u112 (R u80 Z794 80) 112),(R u112 (R u80 Z794 80) 112)⟩,⟨Z1788,Z6014,Z1788,Z1788⟩,⟨(R Z2740 u54 54),Z7185,(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3806⟩⟩,⟨⟨⟨Z158,(R Z4124 u84 84),Z158,Z158⟩,⟨Z1112,(R Z5128 u84 84),Z1112,Z1112⟩,⟨(R u71 Z2007 71),Z6774,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7546,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4554 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1368,(R Z5309 u117 117),Z1368,Z1368⟩,⟨Z2252,(R Z6876 u116 116),Z2252,Z2252⟩,⟨Z3441,Z7808,Z3441,Z3441⟩⟩,⟨⟨Z599,(R Z4776 u76 76),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5682,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u112 (R u80 Z2493 80) 112),(R Z7051 u116 116),(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,Z3665⟩,⟨⟨(R u65 Z851 65),Z4954,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,(R Z6454 u28 28),Z1823,Z1823⟩,⟨(R u120 Z2859 120),Z7244,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3895 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,Z5013,Z924,Z924⟩,⟨Z1848,(R Z6682 u116 116),Z1848,Z1848⟩,⟨(R u57 Z2944 57),Z7289,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4203,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5170 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z6813,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3256,(R Z7594 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z424 65),(R Z4618 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5477 u107 107) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2326,Z6900,Z2326,Z2326⟩,Z3519⟩,⟨⟨(R u80 Z679 80),(R (R Z4840 u76 76) u107 107),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1694 65),Z5781,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z7123,Z2623,Z2623⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4012 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z974,Z5050,Z974,Z974⟩,⟨(R Z1919 u102 102),Z6735,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7497,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4331,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1203,Z5235,Z1203,Z1203⟩,⟨Z2154,(R Z6837 u116 116),Z2154,Z2154⟩,⟨Z3341,(R Z7676 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z473,Z4731,Z473,Z473⟩,⟨(R (R u93 Z1498 93) u125 125),Z5612,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u62 Z2367 62),Z6947,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3563⟩,⟨⟨(R u7 Z725 7),(R (R Z4875 u76 76) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,Z5831,Z1740,Z1740⟩,⟨(R Z2664 u116 116),Z7149,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4074,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1060 93),(R (R Z5093 u84 84) u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R u38 Z1950 38) u54 54),Z6756,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u121 Z3055 121),(R Z7527 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4467,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R Z5277 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z6859,Z2196,Z2196⟩,⟨Z3390,(R (R Z7752 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4755 u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1580 93),Z5652,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u112 Z2429 112),(R Z6997 u28 28),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3619⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4913 u84 84),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1797,Z6038,Z1797,Z1797⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7205 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3821⟩⟩,⟨⟨⟨Z163,(R Z4140 u84 84),Z163,Z163⟩,⟨Z1119,(R (R Z5134 u84 84) u117 117),Z1119,Z1119⟩,⟨(R u71 Z2016 71),Z6795,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z3182 62),Z7552,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4571,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,Z5438,Z1373,Z1373⟩,⟨Z2262,(R Z6883 u116 116),Z2262,Z2262⟩,⟨Z3447,Z7823,Z3447,Z3447⟩⟩,⟨⟨(R Z625 u29 29),(R Z4783 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1637,(R Z5698 u117 117),Z1637,Z1637⟩,⟨Z2507,(R Z7085 u28 28),Z2507,Z2507⟩,Z3671⟩,⟨⟨Z864,Z4964,Z864,Z864⟩,⟨Z1827,(R Z6543 u28 28),Z1827,Z1827⟩,⟨(R Z2877 u117 117),(R Z7253 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34517 ok34517)
