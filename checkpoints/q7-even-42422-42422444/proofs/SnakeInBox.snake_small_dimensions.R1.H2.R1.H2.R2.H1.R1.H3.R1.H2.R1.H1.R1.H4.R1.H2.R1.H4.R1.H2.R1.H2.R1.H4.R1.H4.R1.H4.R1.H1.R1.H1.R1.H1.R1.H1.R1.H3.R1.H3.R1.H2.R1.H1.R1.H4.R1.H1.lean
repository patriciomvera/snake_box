import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s24674 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100067101294636) (lf 90117) (lf 90117)) (node (lf 9076626847213796245654) (lf 1035947767908483158) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 7969849215037097885734) (lf 122610245066907) (lf 122610245066907)) (lf 3473719)) (node (node (lf 614411) (lf 116561118134336) (lf 614411) (lf 614411)) (node (lf 1597507) (lf 1130514567077117972) (lf 1597507) (lf 1597507)) (lf 57731139018789) (lf 3309929)) (node (node (lf 102815008776339) (lf 9371783759039157452854) (lf 102815008776339) (lf 102815008776339)) (node (lf 57730333810761) (lf 1130512370872401982) (lf 57730333810761) (lf 57730333810761)) (lf 111830139851395718072385586) (lf 125351036780568)) (node (node (lf 127005875298467) (lf 8634103149472806371386) (lf 127005875298467) (lf 127005875298467)) (node (lf 102762974726248130400518164) (lf 6124985642184786214924) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2007261) (lf 954857684640038952))) (node (node (node (lf 1204363) (lf 8043600165833586163756) (lf 1204363) (lf 1204363)) (node (lf 103916399583387) (lf 9371972930014716657754) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810651) (lf 891820485338775620) (lf 1810651) (lf 1810651)) (lf 3227973)) (node (node (lf 1695903) (lf 136352864600136) (lf 1695903) (lf 1695903)) (node (lf 11953940559313576148996) (lf 1130494776270176282) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 108203214755541699262988326) (lf 3473785)) (node (node (lf 4228112407) (lf 9371846809433940754486) (lf 4228112407) (lf 4228112407)) (node (lf 12175328513094792527882) (lf 16845176912) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 9224480056518695862450) (lf 15704342552)) (node (node (lf 90068884532267569981440010) (lf 9371927879724791709760) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48934106488855) (lf 828753600833699860) (lf 48934106488855) (lf 48934106488855)) (lf 3318163) (lf 900819985864507432))) (node (node (node (lf 10000343173) (lf 8633977040986658373676) (lf 10000343173) (lf 10000343173)) (node (lf 34638576148527) (lf 1130488177992351752) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202699612367) (lf 122052770775120) (lf 140202699612367) (lf 140202699612367)) (lf 3424597)) (node (node (lf 12013756563) (lf 17046683734) (lf 12013756563) (lf 12013756563)) (node (lf 15369543813) (lf 1130525563267301412) (lf 15369543813) (lf 15369543813)) (lf 57731139051561) (lf 3506559)) (node (node (lf 15033958558) (lf 8486529194683838267446) (lf 15033958558) (lf 15033958558)) (node (lf 1695823) (lf 693629114774667272) (lf 1695823) (lf 1695823)) (lf 7986667575) (lf 1053947873035026456)) (node (node (lf 103915460059277) (lf 1026930672914841672) (lf 103915460059277) (lf 103915460059277)) (node (lf 66526426882073) (lf 6272631657866327261206) (lf 66526426882073) (lf 66526426882073)) (lf 3211535) (lf 1035933474257109032))) (node (node (node (lf 1630343) (lf 126456051843126) (lf 1630343) (lf 1630343)) (node (lf 1144019871287689398) (lf 1103463281961631756) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 1859683) (lf 3342687)) (node (node (lf 100615985488019) (lf 128658296356966) (lf 100615985488019) (lf 100615985488019)) (node (lf 44535120453701) (lf 1130514568553513002) (lf 44535120453701) (lf 44535120453701)) (lf 1925351) (lf 15033524320)) (node (node (lf 8338730055520019054755) (lf 900822185827434554) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12396644407632502259728) (lf 7969876220142187741192) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 136905573990584) (lf 123151745466392)) (node (node (lf 12550824099) (lf 9371999941716876279880) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930377) (lf 747687705076613156) (lf 136904298930377) (lf 136904298930377)) (lf 3375389) (lf 123151745466408)))) (node (node (node (node (lf 286739) (lf 116559775957036) (lf 286739) (lf 286739)) (node (lf 12886417590) (lf 1035951066443415638) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956933029609626) (lf 891806191687614506) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440955)) (node (node (lf 1663115) (lf 125357211287616) (lf 1663115) (lf 1663115)) (node (lf 13356277955) (lf 1130493676490096662) (lf 13356277955) (lf 13356277955)) (lf 107598678058756990325784612) (lf 3457387)) (node (node (lf 837756402512576650) (lf 8043645207327418089526) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 119310502125765) (lf 138001460822078) (lf 119310502125765) (lf 119310502125765)) (lf 2007251) (lf 94563771711512)) (node (node (lf 126456052375686) (lf 9371999934020294885434) (lf 126456052375686) (lf 126456052375686)) (node (lf 121510599237829) (lf 7231790286609372577804) (lf 121510599237829) (lf 121510599237829)) (lf 2089087) (lf 13422362664))) (node (node (node (lf 1597587) (lf 837764094462738476) (lf 1597587) (lf 1597587)) (node (lf 9224227824150620029082) (lf 8634103170363527299168) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 999906875724660804) (lf 1826911) (lf 1826911)) (lf 3227975)) (node (node (lf 5435957257) (lf 123159530176596) (lf 5435957257) (lf 5435957257)) (node (lf 125907571876035) (lf 1130507970409906202) (lf 125907571876035) (lf 125907571876035)) (lf 16577781959) (lf 3219847)) (node (node (lf 1302679) (lf 9371900852629469298742) (lf 1302679) (lf 1302679)) (node (lf 15772246211) (lf 6051198663690790535176) (lf 15772246211) (lf 15772246211)) (lf 2040053) (lf 954863182198259736)) (node (node (lf 837764100167843978) (lf 9371981922920320254016) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 103367511432038939215151174) (lf 101165002522644) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3547567) (lf 1053942375476805672))) (node (node (node (lf 11074117765) (lf 8486529189186280128556) (lf 11074117765) (lf 11074117765)) (node (lf 96114251527134608588390430) (lf 134702523547656) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1144037465621479582) (lf 3359063)) (node (node (lf 5704458261) (lf 128657491050586) (lf 5704458261) (lf 5704458261)) (node (lf 56630687899719) (lf 134702523793446) (lf 56630687899719) (lf 56630687899719)) (lf 59930564976683) (lf 1138712)) (node (node (lf 2617548835) (lf 9371981917422762115126) (lf 2617548835) (lf 2617548835)) (node (lf 5302214727) (lf 828753600028393480) (lf 5302214727) (lf 5302214727)) (lf 17114783975) (lf 981894675969933336)) (node (node (lf 103915460010125) (lf 1144024264971305032) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426865737) (lf 101165136740374) (lf 66526426865737) (lf 66526426865737)) (lf 3195157) (lf 1008916274136809512))) (node (node (node (lf 79790579942186610048679940) (lf 105565599039546) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1581121) (lf 1130496974353940492) (lf 1581121) (lf 1581121)) (lf 15504023779) (lf 3490145)) (node (node (lf 100066162565254) (lf 139653681234026) (lf 100066162565254) (lf 100066162565254)) (node (lf 48933703852103) (lf 134702926594110) (lf 48933703852103) (lf 48933703852103)) (lf 1892559) (lf 15704580202)) (node (node (lf 125905692565667) (lf 954865381355978810) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107619411) (lf 7969885227341442498568) (lf 6107619411) (lf 6107619411)) (lf 1007707) (lf 139646433148952)) (node (node (lf 11437512784544503578662) (lf 1035944469373567060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354006204616) (lf 891802893152731172) (lf 136354006204616) (lf 136354006204616)) (lf 3227943) (lf 139646433148968)))) (node (node (node (node (lf 1106053) (lf 125355869110316) (lf 1106053) (lf 1106053)) (node (lf 136352328261814) (lf 1053967664244621398) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321755) (lf 972886383511928902) (lf 6510321755) (lf 6510321755)) (lf 3375425)) (node (node (lf 94567463469188) (lf 139650862661696) (lf 94567463469188) (lf 94567463469188)) (node (lf 13624729795) (lf 138001058545686) (lf 13624729795) (lf 13624729795)) (lf 134155788370116) (lf 3391859)) (node (node (lf 1812111373) (lf 8633941017687197483062) (lf 1812111373) (lf 1812111373)) (node (lf 118760746303684) (lf 1130514570432561222) (lf 118760746303684) (lf 118760746303684)) (lf 2023635) (lf 12885426200)) (node (node (lf 57727112224777) (lf 954868679890862144) (lf 57727112224777) (lf 57727112224777)) (node (lf 9003002018649834406036) (lf 7969660049559096819724) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 14093884496544902398014) (lf 15033172008))) (node (node (node (lf 872488965) (lf 7379562415175108132908) (lf 872488965) (lf 872488965)) (node (lf 12953559227) (lf 9150621013826612281444) (lf 12953559227) (lf 12953559227)) (node (lf 52232909938767) (lf 972886377069412422) (lf 52232909938767) (lf 52232909938767)) (lf 3162443)) (node (node (lf 1812127763) (lf 136353669906516) (lf 1812127763) (lf 1812127763)) (node (lf 14295834821) (lf 1130525562596212762) (lf 14295834821) (lf 14295834821)) (lf 66527500755045) (lf 3441021)) (node (node (lf 12819095707) (lf 1035927976699150390) (lf 12819095707) (lf 12819095707)) (node (lf 13624713357) (lf 666607517010395144) (lf 13624713357) (lf 13624713357)) (lf 8121147495) (lf 1026920777309929496)) (node (node (lf 1053944578863022218) (lf 8043735289215570313288) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48934106603593) (lf 882786896194338836) (lf 48934106603593) (lf 48934106603593)) (lf 3227913) (lf 954865381221548072))) (node (node (node (lf 13221798021) (lf 102266795671606) (lf 13221798021) (lf 13221798021)) (node (lf 106115691372703) (lf 1103490769484300296) (lf 106115691372703) (lf 106115691372703)) (lf 53332690018385) (lf 3227993)) (node (node (lf 14228299922) (lf 126458870415456) (lf 14228299922) (lf 14228299922)) (node (lf 98531217821735768159698950) (lf 1130514568285077542) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13355992207901063725098) (lf 9060401192)) (node (node (lf 11476967587) (lf 7822284280641524072506) (lf 11476967587) (lf 11476967587)) (node (lf 14966972619) (lf 891813890416492552) (lf 14966972619) (lf 14966972619)) (lf 13872496543863466164312) (lf 1144024264971190296)) (node (node (lf 4228243495) (lf 8412724213885960978504) (lf 4228243495) (lf 4228243495)) (node (lf 53332287234073) (lf 891795196571336726) (lf 53332287234073) (lf 53332287234073)) (lf 3277079) (lf 116554004594728))) (node (node (node (lf 9195012228) (lf 119859250413626) (lf 9195012228) (lf 9195012228)) (node (lf 12953575613) (lf 137998105182220) (lf 12953575613) (lf 12953575613)) (lf 15504007363) (lf 3424613)) (node (node (lf 48929945329673) (lf 7822257256844736544822) (lf 48929945329673) (lf 48929945329673)) (node (lf 48933166964745) (lf 16443179088) (lf 48933166964745) (lf 48933166964745)) (lf 17114685647) (lf 1144014369366392843)) (node (node (lf 125355399856260) (lf 1026922976333447226) (lf 125355399856260) (lf 125355399856260)) (node (lf 14295916739) (lf 972852292208951304) (lf 14295916739) (lf 14295916739)) (lf 2056411) (lf 1053965465221333016)) (node (node (lf 105015777091735) (lf 9150566961834990714964) (lf 105015777091735) (lf 105015777091735)) (node (lf 52233044189259) (lf 855785095410728998) (lf 52233044189259) (lf 52233044189259)) (lf 3522857) (lf 1117015860944044072)))) (node (node (node (node (lf 1597573) (lf 139649520484396) (lf 1597573) (lf 1597573)) (node (lf 11585104751532957909034) (lf 1144042956669141078) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 794717) (lf 999917876880851032) (lf 794717) (lf 794717)) (lf 3522881)) (node (node (lf 1302667) (lf 123158724870216) (lf 1302667) (lf 1302667)) (node (lf 15235375299) (lf 137998776270870) (lf 15235375299) (lf 15235375299)) (lf 1892455) (lf 3375481)) (node (node (lf 1302559) (lf 8043681236124437119030) (lf 1302559) (lf 1302559)) (node (lf 118760746287240) (lf 138002265931850) (lf 118760746287240) (lf 118760746287240)) (lf 2056371) (lf 14630469656)) (node (node (lf 58827831877675) (lf 1053947873035206720) (lf 58827831877675) (lf 58827831877675)) (node (lf 48934106587207) (lf 828753600296828940) (lf 48934106587207) (lf 48934106587207)) (lf 1148555360443547838) (lf 16643981352))) (node (node (node (lf 4630618117) (lf 900814489246040108) (lf 4630618117) (lf 4630618117)) (node (lf 1564735) (lf 9150639029324633423974) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 999907975907491910) (lf 123710025195727) (lf 123710025195727)) (lf 3244369)) (node (node (lf 14161191059) (lf 15301640278) (lf 14161191059) (lf 14161191059)) (node (lf 117111478853765) (lf 138001058660388) (lf 117111478853765) (lf 117111478853765)) (lf 66527500754985) (lf 3359103)) (node (node (lf 14966841503) (lf 9371927874227233570870) (lf 14966841503) (lf 14966841503)) (node (lf 13557596300) (lf 828744803935240200) (lf 13557596300) (lf 13557596300)) (lf 8523800663) (lf 981886979388424216)) (node (node (lf 11611234469) (lf 8634031099575349706824) (lf 11611234469) (lf 11611234469)) (node (lf 66526963769431) (lf 891794097059708948) (lf 66526963769431) (lf 66526963769431)) (lf 3178765) (lf 900825483422728232))) (node (node (node (lf 581639) (lf 12214517814) (lf 581639) (lf 581639)) (node (lf 140200551866551) (lf 1103500665089097736) (lf 140200551866551) (lf 140200551866551)) (lf 15101321437) (lf 3391835)) (node (node (lf 47832447000599) (lf 126459138850916) (lf 47832447000599) (lf 47832447000599)) (node (lf 1035937878814244998) (lf 134702523826218) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1126029114627145898) (lf 13422878792)) (node (node (lf 12013854883) (lf 8412580091001303466042) (lf 12013854883) (lf 12013854883)) (node (lf 1827023) (lf 101164197412872) (lf 1827023) (lf 1827023)) (lf 136905775325369) (lf 1026937269984591896)) (node (node (lf 3959873587) (lf 8634103157169387765832) (lf 3959873587) (lf 3959873587)) (node (lf 103972048137830297449857048) (lf 882790196339834906) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3490073) (lf 1053958868151468072))) (node (node (node (lf 13422895236) (lf 128655343566906) (lf 13422895236) (lf 13422895236)) (node (lf 12953559225) (lf 1130496974890811412) (lf 12953559225) (lf 12953559225)) (lf 8634112179769926238370) (lf 3359079)) (node (node (lf 1261056275853246472) (lf 8412553067204515938358) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 44535120437257) (lf 134705074077790) (lf 44535120437257) (lf 44535120437257)) (lf 974947) (lf 1026926277485690944)) (node (node (lf 56628540153895) (lf 8634058113476532584506) (lf 56628540153895) (lf 56628540153895)) (node (lf 1744981) (lf 999873891047030792) (lf 1744981) (lf 1744981)) (lf 893021) (lf 1144040757645852696)) (node (node (lf 100617327796375) (lf 9150593983432754987092) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 101166210482214) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391789) (lf 1144039658134208552))))) (node (node (node (node (node (lf 155653) (lf 102266124582956) (lf 155653) (lf 155653)) (node (lf 9076653869361651826838) (lf 1117012562409111638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 7969885243834116915238) (lf 122610245001371) (lf 122610245001371)) (lf 3522871)) (node (node (lf 1155211) (lf 12885606464) (lf 1155211) (lf 1155211)) (node (lf 4765294659) (lf 137998642053140) (lf 4765294659) (lf 4765294659)) (lf 59930162274341) (lf 3359083)) (node (node (lf 120407194820755) (lf 7379562420672666271798) (lf 120407194820755) (lf 120407194820755)) (node (lf 48933703852041) (lf 1130514569895690302) (lf 48933703852041) (lf 48933703852041)) (lf 2023669) (lf 126450682626072)) (node (node (lf 100066766635142) (lf 9371972912422530613306) (lf 100066766635142) (lf 100066766635142)) (node (lf 119311307530437) (lf 6272559594774731063308) (lf 119311307530437) (lf 119311307530437)) (lf 2007229) (lf 12214255656))) (node (node (node (lf 1335435) (lf 8264961094718503436332) (lf 1335435) (lf 1335435)) (node (lf 105015911276715) (lf 9371981937213971415130) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 909834882237677636) (lf 15101305045) (lf 15101305045)) (lf 3260741)) (node (node (lf 113260301992070) (lf 139651399532616) (lf 113260301992070) (lf 113260301992070)) (node (lf 11953940565910847266820) (lf 1130496975293464602) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 13208400238713586106406) (lf 3506553)) (node (node (lf 6375596055) (lf 954863182332723254) (lf 6375596055) (lf 6375596055)) (node (lf 14698537163) (lf 1130525566756962392) (lf 14698537163) (lf 14698537163)) (lf 991349) (lf 16643981336)) (node (node (lf 102815948431523) (lf 9371954901322555981888) (lf 102815948431523) (lf 102815948431523)) (node (lf 52232641470535) (lf 855785094202769428) (lf 52232641470535) (lf 52232641470535)) (lf 3350935) (lf 954863182198259752))) (node (node (node (lf 11074084997) (lf 8265096202707324796972) (lf 11074084997) (lf 11074084997)) (node (lf 69823216705591) (lf 1130493675550572552) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612319) (lf 999917871512141912) (lf 140202699612319) (lf 140202699612319)) (lf 3473749)) (node (node (lf 14161240211) (lf 123159932829786) (lf 14161240211) (lf 14161240211)) (node (lf 125908377182341) (lf 90168208719908) (lf 125908377182341) (lf 125908377182341)) (lf 66527500509225) (lf 3539327)) (node (node (lf 15033958558) (lf 8634103147273783115830) (lf 15033958558) (lf 15033958558)) (node (lf 5436465227) (lf 693629116385280008) (lf 5436465227) (lf 5436465227)) (lf 17114800375) (lf 1116998268757737496)) (node (node (lf 12684992677) (lf 1035937872303800392) (lf 12684992677) (lf 12684992677)) (node (lf 53332287332425) (lf 738672809240461334) (lf 53332287332425) (lf 53332287332425)) (lf 3244303) (lf 1144019866924613672))) (node (node (node (lf 1122313) (lf 128655075131446) (lf 1122313) (lf 1122313)) (node (lf 1144019871287689374) (lf 1130484879725854732) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 6913040483) (lf 3375457)) (node (node (lf 819742003734659206) (lf 136354877866086) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 48933166964805) (lf 138000118448170) (lf 48933166964805) (lf 48933166964805)) (lf 2089195) (lf 15301927012)) (node (node (lf 1351717) (lf 8412616119798322495546) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 8191237149027105013768) (lf 1728595) (lf 1728595)) (lf 2056315) (lf 125351037157400)) (node (node (lf 12550824083) (lf 981901273039814740) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454554312) (lf 891813892295540772) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3391773) (lf 125351037157416)))) (node (node (node (node (lf 548883) (lf 11543429164) (lf 548883) (lf 548883)) (node (lf 136352328261814) (lf 1053965465221333078) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224362949183415074970) (lf 107764488208452) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473723)) (node (node (lf 1155085) (lf 126456722931776) (lf 1155085) (lf 1155085)) (node (lf 13624713411) (lf 1130494776001740822) (lf 13624713411) (lf 13624713411)) (lf 107598678076771388835266596) (lf 3285391)) (node (node (lf 981871590588432522) (lf 8265006136212335362102) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 110514274869385) (lf 138001863278660) (lf 110514274869385) (lf 110514274869385)) (lf 2007219) (lf 1008900880973791256)) (node (node (lf 22542605918217) (lf 9372062984415078187066) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510599237781) (lf 7305577262904345001996) (lf 121510599237781) (lf 121510599237781)) (lf 69826975096895) (lf 14227767336))) (node (node (node (lf 1597603) (lf 8264979109117012951084) (lf 1597603) (lf 1597603)) (node (lf 9224227824150619963546) (lf 9371972933313251541088) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034775) (lf 107759119499332) (lf 53332690034775) (lf 53332690034775)) (lf 3260743)) (node (node (lf 1204243) (lf 125358553464916) (lf 1204243) (lf 1204243)) (node (lf 14295802051) (lf 1130512368456482842) (lf 14295802051) (lf 14295802051)) (lf 16577781927) (lf 3375485)) (node (node (lf 1564831) (lf 981884780365398070) (lf 1564831) (lf 1564831)) (node (lf 15772377291) (lf 828743704423596040) (lf 15772377291) (lf 15772377291)) (lf 2007269) (lf 100061329932312)) (node (node (lf 1053936882281627786) (lf 9371999937318829768768) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 103367511432038939215151126) (lf 101165002719252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3383707) (lf 1144014369366392872))) (node (node (node (lf 13221601413) (lf 9150611975841031946284) (lf 13221601413) (lf 13221601413)) (node (lf 106115691405495) (lf 138001058430984) (lf 106115691405495) (lf 106115691405495)) (lf 1144037465621381278) (lf 3424599)) (node (node (lf 10182981044251920580612) (lf 136354072559706) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 98530627489893313900199942) (lf 138001058676774) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 58830516477995) (lf 9060401176)) (node (node (lf 2885984291) (lf 9371999931821271629878) (lf 2885984291) (lf 2885984291)) (node (lf 6375989323) (lf 747672311913824264) (lf 6375989323) (lf 6375989323)) (lf 17114783927) (lf 1008916274136809496)) (node (node (lf 846771849111306380) (lf 8265123239698251857992) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972287513) (lf 972878684648833046) (lf 48933972287513) (lf 48933972287513)) (lf 3162391) (lf 1026930672914726952))) (node (node (node (lf 79791760533807327459983364) (lf 109963645616186) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 21475369022) (lf 134702523580428) (lf 21475369022) (lf 21475369022)) (lf 15772459235) (lf 3514795)) (node (node (lf 13745439023113) (lf 139654620758136) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729796874311) (lf 138001461477438) (lf 57729796874311) (lf 57729796874311)) (lf 2089167) (lf 15704342539)) (node (node (lf 125905692565637) (lf 8412670162993851039802) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107586627) (lf 891787499989942280) (lf 6107586627) (lf 6107586627)) (lf 1007675) (lf 1008926169741606936)) (node (node (lf 11437512784544503578646) (lf 1053958868151484500) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354476007624) (lf 972867685371740196) (lf 136354476007624) (lf 136354476007624)) (lf 3309863) (lf 1144034160575987752)))) (node (node (node (node (lf 1138821) (lf 126455380754476) (lf 1138821) (lf 1138821)) (node (lf 16644571321) (lf 1144039658134208598) (lf 16644571321) (lf 16644571321)) (node (lf 6241869909) (lf 108864000032838) (lf 6241869909) (lf 6241869909)) (lf 3408193)) (node (node (lf 139275) (lf 116561655005256) (lf 139275) (lf 139275)) (node (lf 14161600707) (lf 1130507970141470742) (lf 14161600707) (lf 14161600707)) (lf 134155788370084) (lf 3424627)) (node (node (lf 6241345557) (lf 9150449851752004452406) (lf 6241345557) (lf 6241345557)) (node (lf 972888033719779464) (lf 138001997496390) (lf 972888033719779464) (lf 972888033719779464)) (lf 2023603) (lf 13422362648)) (node (node (lf 1333122667058085924) (lf 9150539929242110165056) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 9002984002601856041108) (lf 8191020978444014092300) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114783967) (lf 15301640232))) (node (node (node (lf 1409359877) (lf 864785692227010604) (lf 1409359877) (lf 1409359877)) (node (lf 12685107373) (lf 9371981942711529554020) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 108858631127110) (lf 69825364451415) (lf 69825364451415)) (lf 3195211)) (node (node (lf 10134659219) (lf 139652204838996) (lf 10134659219) (lf 10134659219)) (node (lf 15369576645) (lf 137999044902938) (lf 15369576645) (lf 15369576645)) (lf 57731273498697) (lf 3473789)) (node (node (lf 14966579355) (lf 1116992771199778870) (lf 14966579355) (lf 14966579355)) (node (lf 14832722061) (lf 7969660047360073564168) (lf 14832722061) (lf 14832722061)) (lf 8121147479) (lf 1116992771199516696)) (node (node (lf 1417261) (lf 8265096218100487585864) (lf 1417261) (lf 1417261)) (node (lf 66526426882133) (lf 891794095449096212) (lf 66526426882133) (lf 66526426882133)) (lf 3260681) (lf 102260353220648))) (node (node (node (lf 73735) (lf 105565330604086) (lf 73735) (lf 73735)) (node (lf 140200686117047) (lf 1130512367248523272) (lf 140200686117047) (lf 140200686117047)) (lf 12986944728738600517712) (lf 3277145)) (node (node (lf 116558232961156) (lf 128657893703776) (lf 116558232961156) (lf 116558232961156)) (node (lf 127007083520195) (lf 137999850012710) (lf 127007083520195) (lf 127007083520195)) (lf 109412288167125515646877738) (lf 123154362794024)) (node (node (lf 12013838499) (lf 864793388808405050) (lf 12013838499) (lf 12013838499)) (node (lf 1695947) (lf 101164197216264) (lf 1695947) (lf 1695947)) (lf 1693419988264583272) (lf 116554004594712)) (node (node (lf 1581229) (lf 8634085142770878251080) (lf 1581229) (lf 1581229)) (node (lf 66526963769369) (lf 972859989864153110) (lf 66526963769369) (lf 66526963769369)) (lf 3293463) (lf 1008922871206674472))) (node (node (node (lf 109960357789828) (lf 123157785346106) (lf 109960357789828) (lf 109960357789828)) (node (lf 12953575609) (lf 1130488178797658132) (lf 12953575609) (lf 12953575609)) (lf 15504007331) (lf 3457381)) (node (node (lf 1261056275853262868) (lf 837769592020877366) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 57729259986953) (lf 16845832272) (lf 57729259986953) (lf 57729259986953)) (lf 17114652879) (lf 981886982677020730)) (node (node (lf 1026915284114751620) (lf 1053944574500323386) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916691) (lf 999873890375827464) (lf 14295916691) (lf 14295916691)) (lf 2056379) (lf 1117015860944044056)) (node (node (lf 101717107859607) (lf 9371927890719907987540) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905995) (lf 882806693175001126) (lf 52232909905995) (lf 52232909905995)) (lf 3195179) (lf 1144037459110920232)))) (node (node (node (node (lf 1204359) (lf 7379517379178834346028) (lf 1204359) (lf 1204359)) (node (lf 11585104751532957909018) (lf 1144050653250650198) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761941) (lf 118759604682840) (lf 761941) (lf 761941)) (lf 3547567)) (node (node (lf 1695883) (lf 125357748158536) (lf 1695883) (lf 1695883)) (node (lf 1613893) (lf 1130525562327777302) (lf 1613893) (lf 1613893)) (lf 57731273252903) (lf 3408249)) (node (node (lf 2080595991) (lf 8265042165009354391606) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 1130525565817438282) (lf 1663051) (lf 1663051)) (lf 1859795) (lf 15033171992)) (node (node (lf 58827831861283) (lf 1116998268757917760) (lf 58827831861283) (lf 58827831861283)) (node (lf 48934106587159) (lf 7010438369321756573716) (lf 48934106587159) (lf 48934106587159)) (lf 3162371) (lf 17046683688))) (node (node (node (lf 4630683653) (lf 8043681230626878980140) (lf 4630683653) (lf 4630683653)) (node (lf 35738356244535) (lf 137999045009434) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202833862875) (lf 111057654382666) (lf 140202833862875) (lf 140202833862875)) (lf 3342673)) (node (node (lf 10403111059) (lf 15435874390) (lf 10403111059) (lf 10403111059)) (node (lf 125907571875973) (lf 1130507971080994852) (lf 125907571875973) (lf 125907571875973)) (lf 57731273269289) (lf 3383707)) (node (node (lf 15101075615) (lf 8412724203990356328502) (lf 15101075615) (lf 15101075615)) (node (lf 14765605004) (lf 7231799291609604079624) (lf 14765605004) (lf 14765605004)) (lf 8523800631) (lf 1053944574500093976)) (node (node (lf 12684992683) (lf 9150539933640156676168) (lf 12684992683) (lf 12684992683)) (node (lf 53332287348761) (lf 972858889278717972) (lf 53332287348761) (lf 53332287348761)) (lf 3244301) (lf 105558888153128))) (node (node (node (lf 1122439) (lf 119858981978166) (lf 1122439) (lf 1122439)) (node (lf 140200551866527) (lf 1130522262853320712) (lf 140200551866527) (lf 140200551866527)) (lf 15101321433) (lf 3440987)) (node (node (lf 84022336846697872777953286) (lf 128658162139236) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1035941177416278150) (lf 138001058709546) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7315742821) (lf 14228185172)) (node (node (lf 15235080355) (lf 8486367067296275890234) (lf 15235080355) (lf 15235080355)) (node (lf 12396644407632502259728) (lf 7305793433487435923464) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 136905708437720) (lf 1053958868151468056)) (node (node (lf 12550856883) (lf 9150611991234194735176) (lf 12550856883) (lf 12550856883)) (node (lf 123709622493385) (lf 84669375315994) (lf 123709622493385) (lf 123709622493385)) (lf 3522841) (lf 1117009263874179112))) (node (node (node (lf 106507) (lf 136351925076026) (lf 106507) (lf 106507)) (node (lf 12953559225) (lf 134702523645972) (lf 12953559225) (lf 12953559225)) (lf 1876069) (lf 3408231)) (node (node (lf 1269787) (lf 8486340043499488362550) (lf 1269787) (lf 1269787)) (node (lf 57730333745221) (lf 138003608961118) (lf 57730333745221) (lf 57730333745221)) (lf 1007715) (lf 981894679258415176)) (node (node (lf 88858040197222780681601030) (lf 9371927876426256826426) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933972254741) (lf 5534689831825006821388) (lf 48933972254741) (lf 48933972254741)) (lf 1711434936395595868) (lf 1144042956669141016)) (node (node (lf 7010591510958326464662) (lf 9371972926716181774420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 972878685722574886) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522861) (lf 1117019159478976552))))) (node (node (node (node (node (lf 286725) (lf 105564659515436) (lf 286725) (lf 286725)) (node (lf 9076653868811560468630) (lf 1144034160575987798) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 891803992664358950) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359035)) (node (node (lf 1269899) (lf 119859653066816) (lf 1269899) (lf 1269899)) (node (lf 5033730115) (lf 1130522263658627092) (lf 5033730115) (lf 5033730115)) (lf 107598678076773038304280644) (lf 3391851)) (node (node (lf 120409073901723) (lf 7822284278442500816950) (lf 120409073901723) (lf 120409073901723)) (node (lf 57729796874249) (lf 138001460625470) (lf 57729796874249) (lf 57729796874249)) (lf 2056437) (lf 139646432772120)) (node (node (lf 126455045701766) (lf 9371981919621785370682) (lf 126455045701766) (lf 126455045701766)) (node (lf 119311307530389) (lf 828743704692031500) (lf 119311307530389) (lf 119311307530389)) (lf 1810621) (lf 12482723880))) (node (node (node (lf 1597579) (lf 8412535047308448284716) (lf 1597579) (lf 1597579)) (node (lf 102816351084699) (lf 9372063002007264231514) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843421) (lf 909834883848290372) (lf 1843421) (lf 1843421)) (lf 3162439)) (node (node (lf 1140957193) (lf 14227783764) (lf 1140957193) (lf 1140957193)) (node (lf 13490495683) (lf 134702523695130) (lf 13490495683) (lf 13490495683)) (lf 15504007367) (lf 3539321)) (node (node (lf 6375858207) (lf 8412670160794827784246) (lf 6375858207) (lf 6375858207)) (node (lf 15772278987) (lf 138003608305758) (lf 15772278987) (lf 15772278987)) (lf 958565) (lf 17046683672)) (node (node (lf 129205167038635) (lf 8486529200181396406336) (lf 129205167038635) (lf 129205167038635)) (node (lf 47834326425623) (lf 882806691967041556) (lf 47834326425623) (lf 47834326425623)) (lf 3449251) (lf 1026920777309929512))) (node (node (node (lf 13221568645) (lf 1026915279752052780) (lf 13221568645) (lf 13221568645)) (node (lf 69823216705583) (lf 1130494775062216712) (lf 69823216705583) (lf 69823216705583)) (lf 1144037465621479630) (lf 3490133)) (node (node (lf 7748434236364146507923) (lf 125358956118106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8412670170696942895236) (lf 137999715991588) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13282128667113555558440) (lf 9060024344)) (node (node (lf 1835200) (lf 9371972910223507357750) (lf 1835200) (lf 1835200)) (node (lf 5436465223) (lf 828752500516749320) (lf 5436465223) (lf 5436465223)) (lf 16712130791) (lf 954873077803057176)) (node (node (lf 11611185293) (lf 1053952271081717832) (lf 11611185293) (lf 11611185293)) (node (lf 66526963769429) (lf 828753600967917590) (lf 66526963769429) (lf 66526963769429)) (lf 3293455) (lf 954873077803057192))) (node (node (node (lf 22541666230281) (lf 136351656640566) (lf 22541666230281) (lf 22541666230281)) (node (lf 1144019871287656606) (lf 1130488178260787212) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 7181475939) (lf 3408225)) (node (node (lf 86871553228934) (lf 139653412798566) (lf 86871553228934) (lf 86871553228934)) (node (lf 57729259987013) (lf 1130525563669954602) (lf 57729259987013) (lf 57729259987013)) (lf 1925327) (lf 15301959780)) (node (node (lf 55528357437477) (lf 8486403096093294919738) (lf 55528357437477) (lf 55528357437477)) (node (lf 5839167571) (lf 882780300735184904) (lf 5839167571) (lf 5839167571)) (lf 1040507) (lf 128649974693912)) (node (node (lf 1499191) (lf 1008922871206690900) (lf 1499191) (lf 1499191)) (node (lf 123159866671304) (lf 101166076264484) (lf 123159866671304) (lf 123159866671304)) (lf 3309861) (lf 126450683002920)))) (node (node (node (node (lf 548899) (lf 119858310889516) (lf 548899) (lf 548899)) (node (lf 136352328261814) (lf 1117015860944044118) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956382669815962) (lf 107764488405060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244351)) (node (node (lf 9887652990688889487364) (lf 128655746220096) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 14161584323) (lf 1130496975025029142) (lf 14161584323) (lf 14161584323)) (lf 107598678076773038304034852) (lf 3482023)) (node (node (lf 981886983952621706) (lf 8412580088802280210486) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 119310502125705) (lf 1103500669115629636) (lf 119310502125705) (lf 119310502125705)) (lf 2056439) (lf 12214255640)) (node (node (lf 57727112241189) (lf 8412616123096857378880) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311307415701) (lf 7453151215494289850380) (lf 119311307415701) (lf 119311307415701)) (lf 1720444884832141406) (lf 704552))) (node (node (node (lf 7158066364012550996100) (lf 8633913990591875072044) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9224218816401005428890) (lf 9150621011627589025888) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701915) (lf 972885278631592004) (lf 69825498701915) (lf 69825498701915)) (lf 3293511)) (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (node (lf 15369543875) (lf 1130514567479771162) (lf 15369543875) (lf 15369543875)) (lf 15503777959) (lf 3391869)) (node (node (lf 1826975) (lf 1008906378532274230) (lf 1826975) (lf 1826975)) (node (lf 8634058124478159274122) (lf 7231790284410349322248) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007253) (lf 981884780365135896)) (node (node (lf 1053944578930204810) (lf 9372062987713613070400) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1777753) (lf 7305766418486741418004) (lf 1777753) (lf 1777753)) (lf 3178761) (lf 864793387331960872))) (node (node (node (lf 11074183301) (lf 9371972904725949218860) (lf 11074183301) (lf 11074183301)) (node (lf 106115691405471) (lf 1130507969201946632) (lf 106115691405471) (lf 106115691405471)) (lf 1144036915530023070) (lf 3490135)) (node (node (lf 10000416900) (lf 139652607492186) (lf 10000416900) (lf 10000416900)) (node (lf 98531217785703672605851654) (lf 1130507971215212582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13355992207901063921738) (lf 123154362794008)) (node (node (lf 2886000675) (lf 9372062982216054931510) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 765686710423339016) (lf 6375989319) (lf 6375989319)) (lf 16577781943) (lf 1026930672914726936)) (node (node (lf 3154468903) (lf 9150566955237920948296) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865689) (lf 882787995705966614) (lf 66526426865689) (lf 66526426865689)) (lf 3211543) (lf 1035937872303685672))) (node (node (node (lf 79791760605864921497911300) (lf 116560715481146) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 21475369022) (lf 1130507969470382092) (lf 21475369022) (lf 21475369022)) (lf 15369789635) (lf 3375461)) (node (node (lf 48929945346069) (lf 7084387493895012302902) (lf 48929945346069) (lf 48929945346069)) (node (lf 44535120453641) (lf 134703329247300) (lf 44535120453641) (lf 44535120453641)) (lf 17114685671) (lf 15704612970)) (node (node (lf 94569074278532) (lf 9371900854828492554298) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107586579) (lf 909801896888844296) (lf 6107586579) (lf 6107586579)) (lf 2089211) (lf 1144034160575987736)) (node (node (lf 101717107957927) (lf 1117009263874195540) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867454554312) (lf 999889284209819684) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3408169) (lf 1026943867054456872)))) (node (node (node (node (lf 1204357) (lf 128654404042796) (lf 1204357) (lf 1204357)) (node (lf 34638576115755) (lf 1117019159478976598) (lf 34638576115755) (lf 34638576115755)) (node (lf 761947) (lf 118759604551760) (lf 761947) (lf 761947)) (lf 3440961)) (node (node (lf 139271) (lf 13422477384) (lf 139271) (lf 139271)) (node (lf 15235342531) (lf 1130512368188047382) (lf 15235342531) (lf 15235342531)) (lf 1099004218327990436) (lf 3473779)) (node (node (lf 6241296397) (lf 7822320307239519846454) (lf 6241296397) (lf 6241296397)) (node (lf 110514207752328) (lf 1130525565549002822) (lf 110514207752328) (lf 110514207752328)) (lf 2056419) (lf 14227767320)) (node (node (lf 1333122667058069512) (lf 9371900858127027437632) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 9003002017000365523092) (lf 666609717644263436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783935) (lf 15435874344))) (node (node (node (lf 2483101701) (lf 8043645201829859950636) (lf 2483101701) (lf 2483101701)) (node (lf 12953559213) (lf 9150639028225121796196) (lf 12953559213) (lf 12953559213)) (node (lf 69825364418639) (lf 8191327255104513048646) (lf 69825364418639) (lf 69825364418639)) (lf 3244363)) (node (node (lf 10403094675) (lf 14630469718) (lf 10403094675) (lf 10403094675)) (node (lf 13490495621) (lf 1130496975964553252) (lf 13490495621) (lf 13490495621)) (lf 57731273498665) (lf 3506557)) (node (node (lf 12819095703) (lf 1144014369366655030) (lf 12819095703) (lf 12819095703)) (node (lf 14832672909) (lf 8191020976244990836744) (lf 14832672909) (lf 14832672909)) (lf 8121147447) (lf 954865381221548056)) (node (node (lf 1351139264859291684) (lf 8412670170690432434248) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 48934106603545) (lf 7969885233938512265236) (lf 48934106603545) (lf 48934106603545)) (lf 3293449) (lf 981886979388424232))) (node (node (node (lf 188423) (lf 109963377180726) (lf 188423) (lf 188423)) (node (lf 140200686117023) (lf 1130514566271811592) (lf 140200686117023) (lf 140200686117023)) (lf 1585320401457348696) (lf 3342681)) (node (node (lf 14228299908) (lf 136354475212896) (lf 14228299908) (lf 14228299908)) (node (lf 927851487757353094) (lf 1130525563401519142) (lf 927851487757353094) (lf 927851487757353094)) (lf 15772442795) (lf 11543830572)) (node (node (lf 15235063971) (lf 8043645209526441345082) (lf 15235063971) (lf 15235063971)) (node (lf 14966972615) (lf 972878683709308936) (lf 14966972615) (lf 14966972615)) (lf 1693419988264583256) (lf 981901273039798296)) (node (node (lf 1573036) (lf 9150593976835685220424) (lf 1573036) (lf 1573036)) (node (lf 66526426767385) (lf 828753601236353050) (lf 66526426767385) (lf 66526426767385)) (lf 3326231) (lf 1026937269984591912))) (node (node (node (lf 109960357789828) (lf 125356808634426) (lf 109960357789828) (lf 109960357789828)) (node (lf 12953575609) (lf 1103472078591655956) (lf 12953575609) (lf 12953575609)) (lf 15772442819) (lf 3506533)) (node (node (lf 10330573011789929414664) (lf 8043618185729653817398) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 48933703852101) (lf 134704671424600) (lf 48933703852101) (lf 48933703852101)) (lf 139653682086094) (lf 1053944576446644282)) (node (node (lf 125355869642884) (lf 1144016568389910586) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698569923) (lf 74773770665992) (lf 14698569923) (lf 14698569923)) (lf 1007725) (lf 1144037459110920216)) (node (node (lf 135802102669479) (lf 8412724220483030745172) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 891813892429758502) (lf 52232909840411) (lf 52232909840411)) (lf 3244331) (lf 1035953265466703912)))) (node (node (node (node (lf 1335431) (lf 7822239236948668891180) (lf 1335431) (lf 1335431)) (node (lf 11585104749883086422042) (lf 8412724223781565628506) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305051) (lf 891820483728162884) (lf 15101305051) (lf 15101305051)) (lf 3178821)) (node (node (lf 1302663) (lf 126457259802696) (lf 1302663) (lf 1302663)) (node (lf 55531042054213) (lf 137998776467478) (lf 55531042054213) (lf 55531042054213)) (lf 13208400238713586335814) (lf 3424633)) (node (node (lf 4228112411) (lf 8412616117599299239990) (lf 4228112411) (lf 4228112411)) (node (lf 58829979607107) (lf 138002266128458) (lf 58829979607107) (lf 58829979607107)) (lf 1859763) (lf 15301640216)) (node (node (lf 90067113590792198824411146) (lf 1144019866924793920) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232775721031) (lf 7231799298206673846292) (lf 52232775721031) (lf 52232775721031)) (lf 3187075) (lf 837769590141796392))) (node (node (node (lf 4630814725) (lf 8412616112101741101100) (lf 4630814725) (lf 4630814725)) (node (lf 69823350956091) (lf 1130484879457419272) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195679) (lf 999917870841004112) (lf 123710025195679) (lf 123710025195679)) (lf 3375445)) (node (node (lf 12013723795) (lf 15704342614) (lf 12013723795) (lf 12013723795)) (node (lf 15369674949) (lf 1130514568150859812) (lf 15369674949) (lf 15369674949)) (lf 66527500738633) (lf 3408255)) (node (node (lf 1573022) (lf 9150593966940080570422) (lf 1573022) (lf 1573022)) (node (lf 120959836651660) (lf 675614716265152520) (lf 120959836651660) (lf 120959836651660)) (lf 7986798679) (lf 954868679756480536)) (node (node (lf 11611234445) (lf 981894675970048072) (lf 11611234445) (lf 11611234445)) (node (lf 66526426882121) (lf 81370840432660) (lf 66526426882121) (lf 66526426882121)) (lf 3326221) (lf 981890277923356712))) (node (node (node (lf 1237127) (lf 123157516910646) (lf 1237127) (lf 1237127)) (node (lf 140200551833759) (lf 1130525561388253192) (lf 140200551833759) (lf 140200551833759)) (lf 15101305049) (lf 3490139)) (node (node (lf 84023517438318590189256710) (lf 136354743648356) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1035941177349128326) (lf 1130507971483648042) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7315742765) (lf 14228217940)) (node (node (lf 12013887651) (lf 9150449853951027707962) (lf 12013887651) (lf 12013887651)) (node (lf 1513254010252492816) (lf 7453367386077380771848) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 136905708437688) (lf 1117009263874179096)) (node (node (lf 12282388643) (lf 9371972920119112007752) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930389) (lf 828753601907441700) (lf 136904298930389) (lf 136904298930389)) (lf 3162395) (lf 1144030862041055272))) (node (node (node (lf 221195) (lf 139650460008506) (lf 221195) (lf 221195)) (node (lf 1581245) (lf 138001058529300) (lf 1581245) (lf 1581245)) (lf 59930162520133) (lf 3424615)) (node (node (lf 6107389979) (lf 8633913996089433210934) (lf 6107389979) (lf 6107389979)) (node (lf 48933166948361) (lf 16443179112) (lf 48933166948361) (lf 48933166948361)) (lf 811091) (lf 119855827861590)) (node (node (lf 88859811084653856798556166) (lf 8412724206189379584058) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102762974726248130400632900) (lf 5682263784414951669772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056413) (lf 11543085096)) (node (node (lf 9076653869361651925158) (lf 9371981933915436531796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584816600607743361050) (lf 999900283486847014) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3408183) (lf 1144040757645852712))))) (node (node (node (node (node (lf 548869) (lf 109962706092076) (lf 548869) (lf 548869)) (node (lf 136902151184567) (lf 1026943867054456918) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 972868784883367974) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391803)) (node (node (lf 1400971) (lf 123158187999296) (lf 1400971) (lf 1400971)) (node (lf 5033746499) (lf 1130488178931875862) (lf 5033746499) (lf 5033746499)) (lf 107598678076773038304280612) (lf 3441003)) (node (node (lf 120409073868947) (lf 864791189785149494) (lf 120409073868947) (lf 120409073868947)) (node (lf 57730333745161) (lf 1130525565012131902) (lf 57730333745161) (lf 57730333745161)) (lf 2007267) (lf 11543085080)) (node (node (lf 1035927981061849222) (lf 9150639005135377612858) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117112149942421) (lf 7010429357724455305228) (lf 117112149942421) (lf 117112149942421)) (lf 137455329837244) (lf 12885426216))) (node (node (node (lf 1335443) (lf 8486322023603420708908) (lf 1335443) (lf 1335443)) (node (lf 9224227824150620029098) (lf 8486529217773582450784) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810645) (lf 972885277557784644) (lf 1810645) (lf 1810645)) (lf 3211591)) (node (node (lf 5435957261) (lf 119860995244116) (lf 5435957261) (lf 5435957261)) (node (lf 117111478853827) (lf 138001058578458) (lf 117111478853827) (lf 117111478853827)) (lf 15504007335) (lf 3187075)) (node (node (lf 1302683) (lf 9150539923744552026166) (lf 1302683) (lf 1302683)) (node (lf 14698504387) (lf 5460866824533992112136) (lf 14698504387) (lf 14698504387)) (lf 958549) (lf 900819985864507416)) (node (node (lf 129205167022243) (lf 9371972915721065496640) (lf 129205167022243) (lf 129205167022243)) (node (lf 52232641372183) (lf 891813891221798932) (lf 52232641372183) (lf 52232641372183)) (lf 3514795) (lf 1035927976698888232))) (node (node (node (lf 10000375941) (lf 8265123224305089069100) (lf 10000375941) (lf 10000375941)) (node (lf 96111964126363120197550110) (lf 1130496974085505032) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1008928926708908190) (lf 3539285)) (node (node (lf 1220629) (lf 126458467762266) (lf 1220629) (lf 1220629)) (node (lf 1630279) (lf 1130496976098770982) (lf 1630279) (lf 1630279)) (lf 1925227) (lf 1105944)) (node (node (lf 1335331) (lf 9150620988537844842550) (lf 1335331) (lf 1335331)) (node (lf 6376005711) (lf 738665112659066888) (lf 6376005711) (lf 6376005711)) (lf 16712130743) (lf 109956934729752)) (node (node (lf 12684992653) (lf 1117002666804428872) (lf 12684992653) (lf 12684992653)) (node (lf 53332287332377) (lf 747680008495218710) (lf 53332287332377) (lf 53332287332377)) (lf 3326223) (lf 109956934729768))) (node (node (node (lf 40134926082057) (lf 139650191573046) (lf 40134926082057) (lf 40134926082057)) (node (lf 1144019321196298398) (lf 1130494775330652172) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 7181492323) (lf 3440993)) (node (node (lf 100065692762246) (lf 136355146301546) (lf 100065692762246) (lf 100065692762246)) (node (lf 40136939708425) (lf 138000118644778) (lf 40136939708425) (lf 40136939708425)) (lf 2089191) (lf 15704342535)) (node (node (lf 88255274378863047984037892) (lf 9371846811632964010042) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107603027) (lf 891787498379329544) (lf 6107603027) (lf 6107603027)) (lf 1007723) (lf 136347495612440)) (node (node (lf 34638307581975) (lf 1026937269984608340) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007636) (lf 101166076461092) (lf 136354476007636) (lf 136354476007636)) (lf 3211559) (lf 136347495612456)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123156845821996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16644513974) (lf 1035953265466703958) (lf 16644513974) (lf 16644513974)) (node (lf 1810525) (lf 108863999836230) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 11610988677) (lf 136352327729216) (lf 11610988677) (lf 11610988677)) (node (lf 15235326147) (lf 134702523662358) (lf 15235326147) (lf 15235326147)) (lf 125909316706469) (lf 3359091)) (node (node (lf 8043618172539877081226) (lf 8486367065097252634678) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 119310502109321) (lf 1130525565414785092) (lf 119310502109321) (lf 119310502109321)) (lf 2023651) (lf 12482723864)) (node (node (lf 57727112241161) (lf 9371846814931498893376) (lf 57727112241161) (lf 57727112241161)) (node (lf 9003002018649834406084) (lf 666609716033650700) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1720444884832141374) (lf 14630469672))) (node (node (node (lf 1089541) (lf 9371783753541599313964) (lf 1089541) (lf 1089541)) (node (lf 9224227823600260169882) (lf 9372063005305799114848) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701911) (lf 999906876395864132) (lf 69825498701911) (lf 69825498701911)) (lf 3342663)) (node (node (lf 1812111379) (lf 128657088397396) (lf 1812111379) (lf 1812111379)) (node (lf 125908377182403) (lf 137999044706330) (lf 125908377182403) (lf 125908377182403)) (lf 1108012517094375590) (lf 3416479)) (node (node (lf 10671579287) (lf 1026920777310191670) (lf 10671579287) (lf 10671579287)) (node (lf 14832722117) (lf 7305577260705321746440) (lf 14832722117) (lf 14832722117)) (lf 8523817079) (lf 1008906378532012056)) (node (node (lf 8633913990596238000266) (lf 954873077937373256) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53332287348821) (lf 7305793440084505690132) (lf 53332287348821) (lf 53332287348821)) (lf 3211529) (lf 900822184887795752))) (node (node (node (lf 13221666949) (lf 9150638997438796218412) (lf 13221666949) (lf 13221666949)) (node (lf 140200686117051) (lf 1130511267736879112) (lf 140200686117051) (lf 140200686117051)) (lf 1843297) (lf 3178841)) (node (node (lf 116558232961156) (lf 125359358771296) (lf 116558232961156) (lf 116558232961156)) (node (lf 98531217821735768226848774) (lf 1130512369261789222) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 13355992207901063921706) (lf 1105960)) (node (node (lf 11208532131) (lf 7379562422871689527354) (lf 11208532131) (lf 11208532131)) (node (lf 13893198023) (lf 882806691161735176) (lf 13893198023) (lf 13893198023)) (lf 2039929) (lf 1117002666804314136)) (node (node (lf 4228243499) (lf 9371927884122838220872) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769417) (lf 891795194960723990) (lf 66526963769417) (lf 66526963769417)) (lf 3227927) (lf 1117002666804314152))) (node (node (node (lf 79791760605869320014209030) (lf 12482953274) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 2621505) (lf 1130512367516958732) (lf 2621505) (lf 2621505)) (lf 15369789603) (lf 3391845)) (node (node (lf 48929945346057) (lf 7379535399074901999670) (lf 48929945346057) (lf 48929945346057)) (node (lf 57730333745223) (lf 134703463465030) (lf 57730333745223) (lf 57730333745223)) (lf 15772475599) (lf 16644137080)) (node (node (lf 125355869642914) (lf 981886979388653626) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698586323) (lf 909801898499457032) (lf 14698586323) (lf 14698586323)) (lf 2056427) (lf 1026943867054456856)) (node (node (lf 105015777091751) (lf 8265123246295321624660) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 828755801064947750) (lf 1794139) (lf 1794139)) (lf 3457321) (lf 1035951066443415592)))) (node (node (node (node (lf 1335429) (lf 136350985551916) (lf 1335429) (lf 1335429)) (node (lf 34638576050203) (lf 1144040757645852758) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321749) (lf 12348883024) (lf 6510321749) (lf 6510321749)) (lf 3506497)) (node (node (lf 81605370723245044590002182) (lf 119860189937736) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 14161633475) (lf 1130514567211335702) (lf 14161633475) (lf 14161633475)) (lf 134155788124324) (lf 3252619)) (node (node (lf 156136825372684) (lf 900819986804178998) (lf 156136825372684) (lf 156136825372684)) (node (lf 118760746303624) (lf 138001997692998) (lf 118760746303624) (lf 118760746303624)) (lf 2056403) (lf 704536)) (node (node (lf 1400875) (lf 1026926274868330560) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834291348) (lf 693631315408535564) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17114587327) (lf 15704342568))) (node (node (node (lf 4630585349) (lf 8486367059599694495788) (lf 4630585349) (lf 4630585349)) (node (lf 105565801365676) (lf 9371999957110039068772) (lf 105565801365676) (lf 105565801365676)) (node (lf 105784551419033653416149022) (lf 972886378143219782) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178833)) (node (node (lf 12013707411) (lf 15033172054) (lf 12013707411) (lf 12013707411)) (node (lf 125908377215173) (lf 134702523777060) (lf 125908377215173) (lf 125908377215173)) (lf 66527500755017) (lf 3539325)) (node (node (lf 14966579351) (lf 8265123229802647207990) (lf 14966579351) (lf 14966579351)) (node (lf 14765605060) (lf 666607518621007880) (lf 14765605060) (lf 14765605060)) (lf 8523800679) (lf 102260353220632)) (node (node (lf 1351139264859242508) (lf 8486457146985404858440) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 53332287348809) (lf 8191246162823429537812) (lf 53332287348809) (lf 53332287348809)) (lf 3326217) (lf 1144016568389681192))) (node (node (node (lf 319495) (lf 116560447045686) (lf 319495) (lf 319495)) (node (lf 105015911309471) (lf 137997836746760) (lf 105015911309471) (lf 105015911309471)) (lf 123710025212121) (lf 3359067)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (node (lf 8486430125394151096454) (lf 137999850209318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15772246187) (lf 900814488306286599)) (node (node (lf 11476983971) (lf 8265006138411358617658) (lf 11476983971) (lf 11476983971)) (node (lf 1695943) (lf 999900281473581064) (lf 1695943) (lf 1695943)) (lf 1693419988130267224) (lf 1008922871206674456)) (node (node (lf 1466419) (lf 8486529204579442917448) (lf 1466419) (lf 1466419)) (node (lf 103971162662587912732344344) (lf 882790194729222170) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3424537) (lf 1035944469373550632))) (node (node (node (lf 13422895238) (lf 126456320278586) (lf 13422895238) (lf 13422895238)) (node (lf 1581247) (lf 1130493676355878932) (lf 1581247) (lf 1581247)) (lf 15772442787) (lf 3539301)) (node (node (lf 1261056275853262856) (lf 8264979114614571089974) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 57729796874309) (lf 138003206307928) (lf 57729796874309) (lf 57729796874309)) (lf 1007735) (lf 1053944576715079738)) (node (node (lf 1368103) (lf 8412697184591615311930) (lf 1368103) (lf 1368103)) (node (lf 14698569875) (lf 972852293282758664) (lf 14698569875) (lf 14698569875)) (lf 958557) (lf 1144039658134208536)) (node (node (lf 105015642841255) (lf 8486511196778003169364) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961290) (lf 909828290939273254) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3375405) (lf 1117018059967332392)))) (node (node (node (node (lf 1597575) (lf 819749695953223724) (lf 1597575) (lf 1597575)) (node (lf 103916399648939) (lf 9150593986731289870426) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853205) (lf 7969885260326791331908) (lf 14832853205) (lf 14832853205)) (lf 3195205)) (node (node (lf 1695879) (lf 128656283091016) (lf 1695879) (lf 1695879)) (node (lf 11953868501719538221060) (lf 1130493676758532122) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13208400238713586335782) (lf 3449251)) (node (node (lf 6375596059) (lf 8633977046484216512566) (lf 6375596059) (lf 6375596059)) (node (lf 12175256455500754599946) (lf 138003608223824) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1728691) (lf 15435874328)) (node (node (lf 90068884478223274941366282) (lf 8412697187890150195264) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232775720983) (lf 828752501322055700) (lf 52232775720983) (lf 52232775720983)) (lf 3195139) (lf 864791188308672552))) (node (node (node (lf 9463472261) (lf 8486403088396713525292) (lf 9463472261) (lf 9463472261)) (node (lf 69823350956087) (lf 1130485978969063432) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862815) (lf 118754235842640) (lf 140202833862815) (lf 140202833862815)) (lf 3391829)) (node (node (lf 14161207443) (lf 16643981398) (lf 14161207443) (lf 14161207443)) (node (lf 14295801989) (lf 137999715794980) (lf 14295801989) (lf 14295801989)) (lf 66527500738601) (lf 3441023)) (node (node (lf 1835166) (lf 9371954895824997842998) (lf 1835166) (lf 1835166)) (node (lf 14765555852) (lf 7231817306008113594376) (lf 14765555852) (lf 14765555852)) (lf 7986798647) (lf 105558888153112)) (node (node (lf 95119232770189) (lf 1008916274136924232) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106505241) (lf 8191327227616722354196) (lf 48934106505241) (lf 48934106505241)) (lf 3162383) (lf 1026926274868150312))) (node (node (node (lf 1368199) (lf 125356540198966) (lf 1368199) (lf 1368199)) (node (lf 864796144299327646) (lf 137997836943368) (lf 864796144299327646) (lf 864796144299327646)) (lf 123709958095064) (lf 3318163)) (node (node (lf 84023517546408279781031942) (lf 139653278580836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1646665) (lf 1130512369530224682) (lf 1646665) (lf 1646665)) (lf 7315693613) (lf 1106006)) (node (node (lf 15235113123) (lf 9371810782835944980538) (lf 15235113123) (lf 15235113123)) (node (lf 1513262256791076880) (lf 882780299124572168) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 1121531563521802424) (lf 119852807929880)) (node (node (lf 12282388627) (lf 9150620998433449492552) (lf 12282388627) (lf 12282388627)) (node (lf 136903762026697) (lf 7969741127546529169444) (lf 136903762026697) (lf 136903762026697)) (lf 3195163) (lf 119852807929896))) (node (node (node (lf 352267) (lf 109964048269376) (lf 352267) (lf 352267)) (node (lf 1581241) (lf 1130512368053829652) (lf 1581241) (lf 1581241)) (lf 59930430971973) (lf 3457383)) (node (node (lf 85232590957989897410068490) (lf 9150422830154240180278) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 57729259970569) (lf 16845832296) (lf 57729259970569) (lf 57729259970569)) (lf 679987) (lf 327704)) (node (node (lf 88859811120685952352403462) (lf 9371954898024021098554) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 102762974726248130400632852) (lf 6051198665889813790732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056381) (lf 819749693805658152)) (node (node (lf 9076653869361651925142) (lf 1026940568519524438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 101166210678822) (lf 122610245066955) (lf 122610245066955)) (lf 3424567) (lf 1144042956669141032))))))
set_option maxRecDepth 524288 in
private def p24674 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28662918d48929734fc0cf49118afe15bc2b981b10395181e35e81f18d5e181a0cfc1f114e6067c39dc05b1a21067e520819f1296067c08685190a1a1cec13f81fe8e7707c453980b31a3a1cec550818b1aa9067e68e819f0e762a840c78ab28e7704340f98aa6833f347467d873b00ca2aa4029891103aa06cc0cf813c933318ec4b9c60f0b79067e54381210ada15bc2b98099025a34145588aa31a16073c0cf8aab074e26644b9823d1431067e02f85710ade3254556834b012e170435485f3033e051c25681848e772aa42b6856f0ae61cea16ac28905a9355654f8d53809a03326a6c0a9155d352e54f8d43838a075267bc083038a33da0f8caa71a962a7c0f88a410ef7010c18747418d3a18520f8cd43021a15b42b7857310f223a44468721047a03ac55481f1150d1cee3bd873b047a1d026a5cd43021a34742b6856f0ae621e4474888d154e08f455481ef154206345594d4384fe2a9a635c721019222ba4bcc55311fb15ec34d86af0d5917be34685ee821b350c086856d0ade352c12188e88def027468846f580ba02cc073410d91fa043454386f7156204dc2b9856f0dea03a237bc5710ade15cc4bc8d4d18d504362b785730dee15c4093810c8aab148c1b383cd082615522d3c5a70c893546650845491fb15cc2b788fd0e7603644b94d438ae6350c2b788789a9f15b42b9827304c1353621989729a9715bc4314d438ade350c4314d498a5e154a6a2c6bd0cb31abc32c4d439a86158c6a48cbd1a8a1af26a4c5710ade23246a3c4331179351635786071a75350e2b7856d11d1343e68785f48d3b1a7c34e4d4182ea2a9a31fc6af0c7d34762b7879699cb06c456e49ab80ae15bc2b98ce502f63474551491195422aa428c850d0ade15cc543820503ce244447e494b84e62a9a488c56d0ade244411d8243135524462b6856f129608f448845918a7210bc2c84d3f824e33a269ec4b118c105d609781749a770764121821a8d731aec35c8cc8889311245204cdf8132337a69cc5710ade2b8464a8ade8b631a5c2d84d3780ba03a269ac5710ade295464a8a529a1b015404b8d0d01bd181635d86049a6702841334d31808231a2697c5730ada1464286812b19f208041334c638a0215ec631868e8b5716ac2c84d2d8a4616ac6644cf18a0233c43364d2b8d5217ca694c3551a2d349e041803f0121168e31780970b46171a692c5c3012d348e04b82cd0b86348634b86289a3f015c02c8ace9a3b051c0d84d1b829a05f268cc287074e0b4268bc5710ada113268ac027036105d6042817480d3325458a400380d2000c06d4d1380e201040218a769a2301040384d0f8d2e173a686c5cf0d2e170a685c07d00fe2a8a684c08319bd172e35385ca9a0f017c0384ce180d2025c67085ac9a0b15cc2b781570361340e2b9856d04e607bc1304d018236036a67fc6a90bbd33f6353862499f704ac2b9856d04ee098a67cc5730ada04ac13a826299ef01240484cf581b601a4679c5cb0d4e16b22e4c6a90b9133c635d868e99df021c0d64c7f811231fa2d0c5a10bd533b601f807099d71af4342c6af0d09338e2f580970b4217120bac5730ae2338a0b7c16f002e05d2674c5730ae2339e042810c99cb05340bd4ce38176043a670c6a70b7d337e023809099bb0e340694cdb98aa154266cc06105120b6266bc019005605b266ac58f0b571ae42d586ab8d5615ea669c57d0a2e141415b838e99a315cc2b88085021d333e1aa844c98af14bc62b46038ae615bc2b684f50142098a2d4c52d0562109c1c7415b8b52180a0acc15902b614822adc52907be156a2aac37f0c8a15542d3c5a70d4533362968586999714c425b8550999314bc65d459d8b3a18dc1ae4cc78a7a0b241d44cc588321152661c13904c533062a38529040e157a65fc155005932f629d8590997715942c84cb98a46155265bc4210b0d1a4e06c81ea8caf1a4c28046418d3e19022f0c6570d7617822ecc5a70bb132d635d8656996714a42ad45a58b4a17fc0f54cb1875232be31e86498d761922656c573045208ac0f081aa99571484654c027005211e2653c15f0355329606c83aa8b37109c15e833686db0d9c1b6829f001e1874353859a99471084195833699431a7434f8666993f14ac2484c9d8a4e0ec41b2837c993732440438151035532661aa8c74992f093c1144c9581120d3c148832c992702cc0664b6999262dc41758b68992732245ba82ef16cd08b62b98233045932462b9822c991f15b4646c2350b0d322e050813e99130c041748b6a990f018416a4c858d161742641c57b0ce21a7c358415582a605542904c8180c20d3c16a4c7f86a20cb263ec0610ab6151416e4c7b825204f263cc359014531de212833a98eb04b42234c73825204fa187c05b00e101ce02d830f00e5033e05980ce98e3109419f456187c21582637c5290ac131b629485430abd31ae2b6856f0ae62622634c05b00e9319e31286a70c6d112652a83f514b9111622480a1088931962bd826b0d5a1abc3094c638d761aaa630c5230aa6121c62fc69b0cdf1abc3374c5d8a2e142462dc4250b0d316620883f898af154c2c78c558d32314e35d86b898a3148c29983c10aa9313e061810a989b148c29a855498970dc41b9802c989315ac0ec823b0431311e208856908560da41fb4c4582f2064a2a8c5230aa1) (q (ReplayFast.packedGroup 6 0x25862be833a92730fd408f807d12aa258449c8d3892ab15bc2b98b1915c20d1c0438d05036224040a3815112a9258e2be8d1c92c315cc043856f036200ac2b8835306592556029856d0ade2c4458c8ad1157a0d5c054834703a2062c6b34939869a0fd403e8247120224de044835301452406029856f0ae62b8458c80871a0a02a40d882ed15a205440e88abd0c1b025c0c580350493170c2d8806c848f049c12480a9155e0924054824701421834476c6f11625183609681290256092405482471aae183457188ed0ae215cc5828b1f042e0e9c4b748ed848e355c12480a915c604ac582821702520924306812d058e02a405280630ae62c7c5388b2107ea0e9c1798b1912c20cc418a462595360fd454b4249824e091c6ab8d0b0142092409588ed0232014c0968625012e16fc35386370de22c5c589830506b923b647681cf0de22c02476cd570de22b7a312c0a10de22c541a38b128b8f028404c857d0ae215bc048801900960cb419b449181d60372124c2c7048e355c09380a10132018c2be85050ae214542b7857304920d341a48345163e2b8c5578b21163204e4179832d160a0a2c10b831509222c2c19f8963090233dc55f4249814215bc2b684f50932091c0938d571a16046404c80530c4a092459082ed11da0d72124c625014215bc2b684f50932049c1238d571a16046404c80530ae20bcc47682490b8e0b3c16683a705020a1c1968129152d171e68581190c521a5c2e18097039e0d74571424980a602640508119048e355c0938d0b0ada15bc27a84990c4a0bcc476812d15ca2c7c0e78361012e113c2e38d5f00a615c42b682cd050e111412448ed8ae215bc31c863b0d2e183c31485c7059a025c1408287039e0cb457046258c4a04ac5844625814215bc2b684f50932014c17988ed02562c140948a93074e0b3c2ce862491db04b40958b068f7b16c431c46f18ada15bc6b741a1839e085c005800d01fe0c740d042498142026402985710ade2c6c64a832d162a0a0414582488bd70e9c68645c58b7e025a123c129048d10c66858aa3029a05f21a5c34b163101a60348b1a849333d45874247848e049c543812d15360264050856f0ae610c454681b115160544544818b1ad2092403e811900a615b427a84990c1a05f40e88d2f152505f6671817c8863091c0968a9b1ad22a2c1248127150e01f408c80a100a615b42b781cd09ea1264218817d0bd6197c2e280970c1b02a454c4431831e2a72124c0990ade15cc0a3814d03622a32123c5190a1a035c4aa84310f7a08e40f38205048e1bc449c80a5025a079c47680b103ce074404c80530ade15cc4808217049205ec0a38149036235c2124c1190ae217ac2f4865f0d2e174c30680df049210bc2198909027624da49cc1e7048e1bc4058807d03a20464029812d11da26840a4817b0bd617a432f86970b8a174c306809701be10d412448ed8ae62bec13f890901fa23b2378c1d1024e026437889ab0bd6197c2e285b5024e04640298aaf156602a41a38305012e0004036424783ce074409381190142014c0c5818f12722a7c6a48247154524e60c581e7025a24e44d0c901042e268413f80fd1211268656d8d49157124062b88573120223d23dec9551a9635ac0938d4b1552035c09689a108622bac13f80a10ade15b427a85710a2a14342578c9516060fd43de443181ae049c218812d1a9a34bc5544d4d8862255406b8d4d031e34bc5844d4d81ae10c44d08955014202642be85710ade15cc6a58d4d19ca01f408c80a100a615b42b78b0501520d1c6b3c0970b861a5c2f48d6702f91a4635786910a0135360e68add03623574015832d0675352e06b8d2e9a3b357419d49a19a5e2c1a218c95501ae1464286823903ce0814218812d127215b42b987ab0f3b08f43ce4939831e2c92378c12d156110c60f3893903a209a42b98d1d086208f44d04431824e046404c80530ae215b42b786f11ae60e9c2158431155624fc64a8d4d012e170c34b8c770bd2352c4d54d738ada24d26a6c1271a99347649c80fd120315b42b98901134310cc479495581ae049c05080990ae21464286856d0ade15cc5508d2f025a08145668ad512aa257c1fa8ad1192a0cb4567802b074e06c4563821711e608fc4ba495f8ae215b42b98939047608fc4bd4955825a2b5406b8d2f159a14642868205024e2a8405080990ae215bc2b9895f158e06c40d6802b065a2b441fa81d3121315c42b6857312122684121895492bf04b456a80d71a5e2b340938aa10ae215b42b982171a3a257c4aa843312a535c65348cf71569339604c856f0ae6051c0a68ce49a97049c0c58d4a9adf12b427a4d6d80a600dc17f806a99eb0b9c166400989320612001c0530006197c2f5817b0012001467a400380a616d42e98002927315c42b68573127208f447a4d6b831e2c226b4c5710ade0d2c1a68a97192a2a526b2c0b31ac9091e0a68d69048e085c5594d698ada15bc30686970bd205fc6b3c49909e935260a88d4881cf01740734d6580ba04dc07246218d2e18826b1c0b31ac3017409480e49abf183c3174d5d810615bc2b981bd0359356e0a8816c9ab309fc1094d57810e34126aac74104dd35262b78573010e06e40d74d1d84fe2b2a2ddc5b10b75344610b819c94e710441b4842b07f117be2158a2a832728640c985ef0d41) (ReplayFast.packedGroup 6 0x5d468c8a988b47001c12385710ade15cc55585a315bd23b600382470ae215bc2b98aa10b462b1a306c007048e15c42b78573155a2b842d1cd15021d06760908125153605d4558406581021832004c0530102168c4aa400799f6001c05480a5001215c42b98b0514e2085c3da8007001215c42b980650e71050e4af8908823b085c0f388f4800f091c003811d0682050c476814306820d240ce8b1882870d041a283430de20674588411d828624e408e8b16927324e40a1800711da0d5c58949398286001c49c8143000e355c03e89ab00a615b42b784f515c612645828c671642073c1798d2294cf0d6458f49ab8286001c6ab800900a601f41a98b19160a2b8c14381cf012e240648085c08287050c003805f048e26862be80a312f7020c044833a828733ec0a145bf850e0c7a0a1c0071aae002403e805306b20d4c1ab834b02862c0456f8b11039e025c2e086a90bbe17cc31981a08697047408f8b06828701f4029834b012e050c2df81cf15d516fe0038d5702862b6a1a5c14305da0d640038d570b7e1a9c31b836115f60d4c1768adb15d600242b8856d0ae62c9410b842f12f5050e1ac80071aae017c004807d00a6050c04b84e9031206140f9814f069615c44d581cf15262c244d08aba935715c45738a8d156a26861d381910fbd050e17682470b7e1a9c31b8361089e09fc0a1434b960e073c572400799f6001c5828007048e15c42b689a1068211341a085710ade2bcc64a834b163d268608e807d000e26841238af300c225cc5698ae303a205344d541a183420c7a4d0c11d000e01f4029835306ae2c645698b13050e074404b85c30d2e18a437982cd05e62c82379c49b164118be31b8360801b1aa43194007800e091c2b8856d001a1132034c2170de500361ac800780fa18bc0038069001a2c1c5668b01023e0184123897316122b7418281cd0b7101a62b8856f068e0d0c034400d800e0474004807d048e014c2b8856d0ade15cc57984f500c2325424c8973001a268456a8ad7158e0c140e78217012e25ec2df86a712de18dc217836093430474004807d00a6074404b85c10d5218cc2dc8305063e2c722dcc0530b39001602980970b7e1a9c2d6806d000a05f2006c11d00fa014c0068ad7060a2b1c2dc81cf012d25ce04380a28b73091c2df86a70c6e0d84227813e801b003408e807d00a6074404b817d0b82063c0c586a9163a2b142ef85f30342352457340078c5e001c1ab8b00800f18bc0048053000d06b613f813c800f04741a0809b00fa15bc2b9835306ae2c4456781d1012e16fc2e086a70d5216e42ef85f30c660c7c00381a115be35740d68a6f03660232317c2c715e618bc5668345001201f41a98b03050e25cc4aa849b161125ce31389018d5218cc18f462f823a027c04d834500fa091c029856f0ae618bc4808097039e074456a8ac7074e06c4545802701c92406317835305da0d1412385bf0b82170c35386a90d2e18dc2ef862919c626841b08a9d089e027c28c850d01d2050c13f81fc8c5f0d4c08e809b05da0d1403e80530ade15cc5928097039e07444808ac7050e35740d682cb14ce06cc31789730bd12c9602985c10b861aa434b85df0c52338c1654a9d953a126c56a83a715152a7659283a71539338e08e800900fa002c14380ff042e2402633c281050e2c3c58c4b1799f62c12587c5710ade0cb6044832c9617017c0514a7194e235745714af38a2a14342b6856f15712b0617c835a833b02242b8856f03392a2608e807d151126ae029856d0ade13d424c89ab16412ae625784f480132ae40044abf848e345a001c1e700052af61a18b12957315c42b6824706b21132544c0b103ce343249ccd0315e5183602980970b7e1a9c31b82ed06b917a6018808c801315c42b780090bd2022464a8353065a2c54140828b161e0b9c58f8345015215b42b784f509320d7463389a08bd3002458f860d12722b942f4811d151117a60048b1b0bd22a2667d8b069357063c0be49558686014c14389548bd315b42b784f509320d0c054807d00a6073c04b85c10b861aa434b85df0be618a42f481a113422c543788ad513562c924d0c05312ab0bb416649398ade091c2b9808703620074051460d80122c6c58f860d160e15cc123856d04c600241398afa8c1b00241ab8b1505da026c1a180a900fa014c08e860d15ca073c2cec0970b3a16fa306c0530ade15cc68281b115aa05440e8860d1581092612480968013091c2b8856f12aa268400483f51271255600483f512a92686044819c92ab0d4c49cccfb1605002612385710ade00240448353033b0cb400f80a2801324e40e7819d07ea047c07e807d00a615b42b78625163202a41a380970b7e17042e186a70d521a5c31b85f30c5217a400484f50932268458886f115a2079c0a6817e80132c641a3809b013e002249cc3f5023e01f42b8856f12aa24e449bc08906a6007c196419d80ba03f41238939039e24dc1fa811f00fa014c2b6856f163202a41a380970b7e170c35386970c6e18a42f4819d09ea12644d08b110de22b4458e89ab831e346a4d0c3470152014c176836108560b3a0cec07d07ea2c64054811f00a60d1c04b85c30d2e18a42e086a90be6017404d800986ae2c44176800913420672004c053028e00340a682cd00122b424d0c57d03662584048804b066d))) (q (q (ReplayFast.packedGroup 6 0x34fc004410f8ade15cc0d84065800e292a004c0650012001c0878a4080cb01940048007149a043e02f810e81d304b422f40658012017c0038065021e2952032c00900be03a4032810f99da258203ac129014501960328075000e294c4b0828700ca001c5298a5714be0bac02c8217039e355c68585050ae214542b6856f0ae6043c0ea8d430366290c249814b1a2217d434b8629059a126427a835908921ed425a8976821f001c13f8a4a81d300246ab80070afa291c07480071aae341c52340e9807e011419e407586922af2032c3570de1003e01f830e8013003c0048aa91542074402b8aad0102046405080990ada15bc2b984f515662abc24c834300ca35246ae81b1153e29940a3818d00e901965568aaf068602842b6856f09ea12645598af31542001c520811901d2029c0328a6481d3074402b8007148210c40c6877b153d01d6053817c801315f468e800901d2003c050856d0ade13d424c8b09160a2b345818007149a01d40878a6d00cb00fc04e857d00c9043e1a18ce500ae001c526807d02320274053817d031a044468940e9801e04b428c850d01d2081403a800f01420274003857d12c2043c0a18449066e0c2c16a410f83a6171a074c129001d01d600780a115e5003e4b1800e80d3007400b8070801f003c03a8aa900d2067203ac34b00d334a40ba4065866e0c2c03a400f8a3214340078205000e01a45548aad14822a8c02d806506ae2682032caa1150e079c0cf84cb099228ec2b885630ada15cc0ba8aab15620e9c49a88f31256162c10a806480d3003c034810f00c20d5c2be80e8821f146428682050ae22bcc0ba810f023a2c0c5668b01160e2a4c1d383f512561f7c0bc84e9140104760ba8573042e05fc312811d15a22c4458d81e7074e23ca0bfc5710ae6050c47a896f04fe1ce406c8a90823b15f42b9862507ea2b5458a81e711e60e84591833b066e00fc039410f8a32143410280070ae215cc5228a3f149a112408e40698a32143410280070afa291c56e8ae1158e2a3402d81e700d20d5c074c909014501a6546857102ea2b7c57283a707ea24aa007c00f00ba001c0748af3014634a40d08a41000e15c42b9844900d22932074c00701d2068452040e382fe038a074c359000e043c07481a114b9043e00381a114a903a600780091a16043c35485e701d2068602e80e502ff005403840e986ae347c02e8007148a294c0a680e903ca05fc24d8a5e821f0fd41ab83410c66043c2df8b00821f0d0431985f30bbe0fd40d04079808a01e2007c05d001e025e051802101c9003e5708ae306862b1c02b8007148e0024685835906ae003c04b80a719da29a2007cae115be0a1c5518ae507ea0d0c6858900801300240e781cd1599002649c8adc800f003c0048007021d05d61ac8af2800f091c2b6857304ce07bc0038aa6821f002400382470a3214342b6857304c6099c1398d41040101961f983f118c5003e1238ce88013001c123831d0012019400780090de501962be897a801f091c5854009801e170400382470ae215b42b9809b06820d4c1ac819d092200245578a67163205d40878081153202ac1d38a0512de09140324491800e0d640ce83570682027c04d85c1048e014c2b885730b462aac03f81cf02ea043c04b8a95015602d42e18a7f0d2e03ac2e780db0b3e079c5674009800e0d640ce83530682026c00785c1048e15c42b68573001218345568b1b00fe073c0ba810f152e02ac1d38a0512de01961218d0c801316e46ab800706b206741a0809f0136170412380530ae215cc0328175021e009c05580b5030a12644aa80090c56073c3458ae5151a29e42e883a7092101962dc8d57000e0d640ce83410b822a8c0e780648b73001c1ac819d06a60d0404d85c1048e15c42b985b915a218345568b1b03a201fc2f545b9800e0d640ce83410136091c2b8856f0ae616e40ba810f004e06c447681cf1273074456348ed850e020417685c100a6002404b85c30d2e18a454e82ca8b73001c1ac819d0682170455081d10012126c559400f800e091c007831d99d22aa2007c007048e0c742e0800f000e091c2dc88ed0de233a455548ed8ade1704007857d0ae22bcc64a88ed1213020c19d48ed8b82003c379caf300c2091c05145b98b82003c2dc81cf00fe001c029834505da2afc0ce859c8b83001c12380a9063b33a4557400f800e0d640ce835706a60d0404f809b0b72073c03f824700a615c42b980970b861a5c2e7800f0b3e0c745578a6702ea043c54c80ab016a0e9c2488a828b3f001c12380530ae215cc5558175021e2a5401380ab016a29fc07580db03ca060a18ec007048e014c2b8857300ca2ab458d8175021e2a5c05580b5074e1244540400f8b7201fc0e7800706b206741a08053012e1704354859f06ae0d4c04d800f11da2b4c3798b18801f01fc003894b048e014c2b8857315562b3c588810f029a0c7405580b5001e00cc53f48ed800e0d640ce83530682026c12385710ae601945568b1b15a217ae0ba810f152e02ac0f385ea8b73001c12385b91aae33a455145b99212001c12388ed15e6018416389731a722b8c5638ae701020d0c0e883051a5206742dc48ed9212001c04d835306b20d5c47685a30c1a06740e886f2921302940548a708de702041a0800700a6025c2e186970c5201945578a670de6) (ReplayFast.packedGroup 6 0x21420f8b008d2715043494b07813204fa582c365076a0dfa581c41b0a8203641da80c9075632bc1bf4b0186de102a57dc013004605b2573c4dd03320874245860b8cc2182a572c5f30caa1212571c1cb15c3004c0118170948f291c2454ad58ad62b522d2c5a50d7d07ae0f5815b82b61a922ddc03100d616ec03d4a8b95160df256fc5230aa21a6c33785f509f6121a56ec15703092b6e17f819109021f2a06dcd6d19e6036a56bc4f909fa0ea256ac4dd03321aac302821882bb05740af852095a7311c1dc842b15a319643328454959f053c0c24acd84fe0752563c1d1024a3492562c12b01452b0609680a2957f0d5c16d46b98d721a6255ecc5f0aa52aee23282cc956b148c47e8c4c95672e440778b7a956335141fc4aaf8f7a0d72556c6690c192aae05680b116f92aa62a6852095270d3c5494aa78496076c1134aa388c6121a550c63b0cd92a7e22a86690d812a76211838e81ab02d408440d181aa00540684a9b8a36327a54cc36f0b512a5e1b7838e952b0f745414a9385220b5a548c6510d0d2a36659850f09252a2e322860c951310b4543c41108a92a0e20f836f07212a061b7839494ff15bc2c34a73884214bc1958a73080929e621783b908a929ce214858c94e317cc33084cc8bef194c2fb4a6f857a1252536c1a5045929a61d6845e8c1319043044a6788420cac2024a6588de00b252fc52f19721a64629858c94bb10b41fd4a5b8c8a1a8c65c4a578a5e32e252ac46f08da00b2529c36f0809293e1198586949b1d041364a4b876628f2523c6610be5291611c826c948711ac2494a4191fa154251fc1a5044d28f647e8cb894771a7465c4a0588ca1332500c083014526ae00a816c9343161419b49778842102a4b7c2890612321a280c49f0cbe14022e3c32d051631c2200c1270802171a0b9c52102aa00b4236817292c702d44b0c1270211023605380390119030e0848ce7018610124afc39f00a90b7623b82dc92ab00a405b80b90342129625284a90a41252e02380d5084e14b44804939852a0a4c2904909884a0cda480c27d0b0d23d61878129002a0392476c04719251f7e1868c688f6b017409a80a28e7309e42c346f7860601ac2db863306c11bce2358c9e8de310442f5407580ba01d235dc1c718b516ae13b85aa8d6f04e463c46b585060b2a359c4e501451ac61aa82da8d5f11ac26c46ad86aa321a0e4c1c90b0d1aa629485868d4f0e9c02a469f8512068234bc4270b0d1a562cb82648d1f04d469b428f8c3209b2146c28f051a1482346c11f0b8916ae095813c840702cc37b80e483f707ec289820286db15942d5436b86d60db2345c07f1a211a260548ac08d07074454446818aca34b233fc56518ad17a62948c7c80f701ec2f4467d8ad634ea224c007089119e6026816c8ce7159465e456186063222269c573192d1346294856080db014c036406b80a601aa037c05300dd133e2b384d0899b159c269448b8ace133a244c56709990fee2b483fa87ef15a41fb43218a4a1222166c525091505ee02b817a811b01ec04640ff80fa03fa02cc05905990b4604083208597016416542cf80b20b4206fc059059d015602a80de81bb015406e40db80aa036a18fc081063d0e06293838086ff149c1bf45538a46154a2c6c5650b1908662b5821887fb15a41fe43f98ad20fe2338c56918b108762b5821c843715ac10d45578a46155a1bec52706f9163e2b2858e891b149424644858a4a1212243c525090d195e34f86568cd71a7c33e464b8d3e192a2ffc69f0bfd175e34f85d68ca31a7c33845f58d5e17d22fcc6af0bf1178e35785e28c631a5c32845c58d4e171230dc6a70c61186630d86188bf7186c2fd45f18c3617c22edc61b0bb519a633586688cbb19ac32e464d8cd61932322c66b0c89198634686888cbf1a3433f46558d1a19ca2f3c6bb0bcd194e35d86828c771aec33c460f8c1e198231bc60f0ca918ce307863a8c53197c34045e58cbe1792312c68b0ca5187e354861e8af71adc2bd460d8d6a15ea2fac6ad0af517ce359857a8bd71ac42bd45018d2a14022f3c68f0a01177e05880551a0117762b48a728b2315942c845d18a8a156a2e7c087194d124e29584928307017c0c1418780be061a0c2c05f0309062602f81888363021c0d841a9810e06a20d5c087035506be04381ae845315cc11445998ada16621c8c52d0721101e2b8840689b315bc26c44098ae21022205c571081510162b8840485af018416b407780b601da048c0830121039602e80e4892f14ac24b44958a5612521cbc52d072d0e4e2968392871f14b41c743958a5a0e522aec5290ab9157e294855e845f15cc117422b8ae608aa113c573044d171e0428c4e821702140854109810a0422206c57108190b6603082d885b7018416d45c386360472087c087021d17060038d348b7f151465945b9852232022d1c04318d101ce02280728b3f001c52e458b800e296a2b1c00714ad14160038a548997001c52944c9800e293a248c007148d10c60038a4487e7001c52143f1800e28fa1afc00714790d2e0038a4c863b001c52f42dd88ea00b216ac1291a6d038e02e812901c501c601f805d00e1099e096813c848f18dc1af4215825a116c09f41a180c20b720cec12d089905fe1c580d482fb116c096844a82eb322c22541438d4e177208eccfb0013)) (q (ReplayFast.packedGroup 6 0x9c0d84d7f8bea1a6c50c41bb8376161a538c56714e11b662b285f50d36319a003c0070db10f0e1e183c513b535f61e183af112935ee2a185989af30ee43a94d77820a028a303c6070b1d35d609380a29ae7159c26d846514e123f647e85569adb14bc29a88669abb15ac2b388789aaf082c57a4d0b87860f144504d018aca159c4744c89877228f2631c3c5078e1c8a065c03b01950176258805c8c6b0a1431a4ac780ae2b1a4aac35712a9047e08f8d009633136c6444b038842318a4afc12312bd2aee1b28b0294bb104452e468b839e1a2a33fc5230cfd1b162118b18863f0d0c18f469582661b122e7c4db1575134e05d8d0a813f04e434a407b814a01ea04ec23109a5007e04e805b00c2132c2b8809f0ada007c226859e89ab13542e74d3b85160e5268fc35512dd33e6289822699bb169c6284cdb87b6117a668c14f030532be0ed81fc97d70f742df4bcd896a059426f8aa28bdb19bc2f640cb86f6032a0b8c027002a05c25dbc54d04022ed628e84ae975f147c1004b6988460e425abc54d05b12cd659a8b688ac32cd45ba856116ed2cd66ba8b3496ab0dbc20340d58266035259cc521051a11cc0164a598a5e336c2c6431f850a0c7a528c15703551bf601e82f709020a8236fc14f030d1b4602580908d970ed41dd83c113f11126646813c87e30064643405d8a62118c6578552800f347416f86fd000e112436f84251aba017402d83f114a1112602e86d105ce0bb45e640078dfa001c52c86cb05ce0bb468e845b089230a2307c4270729112622486cb01d6183c37e46cb94b21bf402d86ca961b104c1b3837c94b3347416f86df084a357467c8a508d8b100c085458b82da1252178c4210215001e16f8d1d0dfa162c17682f105ce109402f8b0d089203ac00386df0b0e1b1456681c317d5162e224858b0dfa03b46b646178cd2185a2c5c09d027e1b7c02d8a590b16109452846df8892016c5d786df167203ac0768b5496731b7c37e805d00b62ce41788bca8dbf11245d7805b0dfa017436f8b3905da347a36fc449175e1bf402d80eb0dbe0e9c5ab4baf80b62ebc02e8b390dfa183c5d7805b1ae62d5e5ab845b1a392ebe37e82f305da305a5cec123074e037237ec6fd00c22e746098305181d2e7613f8b2c967b108419d4b3b884a04fa596c09d0279294604e8a510b0d1bf602d80611a3a2d4404e86fd14a309ec09e46fd80b6018452884cb18b51b4e64f851b07291b3615e8c588d971b345b282e116e9112636586d31a761122368c05d00b62cec1708b3c8d9b0bac6ab444980b62cb4598401f8852027c04e805d00b6007c00d857107e22c3c66883a708921bf2365c6cd05f21b2c0308d3b17651b3636586d300c234ec5d746cb8d96019c17682e70d9a1b4c02e86d117991b2e36686d305ce2e74307c3a70d9510de21b860f0ba92e7602e8d3b17391b4e5da801b002233746bb8bb70da6016c5984d77976e0bb4175805b166d2ede0308bb71766018402d8b2f060a2ee25dbcbb71769300e1648c029ad314cc65c4cf9813e007c5878cf900112ed669d80611ad235dc5da8303176535de17882ed177535a6030805b1ad22cba368c3a70da135ce0308d731aee0bc41768c149aef30441818c0e9aeb0bc417682f3187d2c366ae8b0c8cf3070c33c46b98d7228626b9c06100b62d445aa82e916a535ae2a18cb29abb007c008852d0a560b12692c5c5048d14162e1850495af2b5c24e4b0988262c22366cd3b0d992ede1c68d24966b2cd41818305186d2cd6618830718651b365db8b3500c2016c5978d5d0d992ede59a806100b62cbc5d9830300c22edc22d8bb4966b2cd417686d385e62ef2366c6cd00ce1b4a59ac05b166a347402d8d6a9ae315446b7c5e70d3135b61d086ca9ad7116c6b4cb3305d22cc26b3c5a70aa135762278d1c9aaf0b945af4d4d88ca136c2434d4b88d2124a603c46309092fae5f5818b180d3526297858c9a8b08f46644d41850e0c7a69dc01b0022033269cc5430ab934d601b806b0542187c2d74aad89be2ab2596c061165a0bb4697c2f9175d2cb6030805b165e0b8459646c18d8219a46624d2d8a8e081c2ae4d2986ca0df2692c01b0022034a691c571196d347e0758bc89a3b027409f4d1b8a8e157268cc23f0ce6345e1358cbd8c321b0a363ccbd0d8d1b8e37186d49a2b11a42574d138a36147c0b04d11836206ac0ed8d0d846608a2685c12f01c9341e14182e30595341601f8c688c6b0d0c18f829f0c4218d2681c159030534061fa80fe80ab046c058805499eb0a642904cf3802e0332676ca4d0aad33a62f9866109112a9e1188aa699cb0c6c2444ce38e3a03244554cbd81921b6a371c6e302ca1b3a04bc05d012d32be34d866f090917862f08116994f15cc1188586992f14c42a84c9387be16a2644c29d1903119424242538a96094c2cc4c7d825625ca633c52f0aa1318e195833c98b311a464f4c578cda194c24442a985520aec0164c4f89be05940db4b25847e09b2582c41b01922c12583cb23160d2b5620b852703b2090c56a4aad82ca123222acaad08a92c8e212897a964319141be4b1f88ca122a58ec2b3193d2c2e20e8b0a9637020c0098087004605c40e54b1987b60e3a58bc41d0b0d2c5629182430cfd2c4e2958586962311942434b0b8112021421d840896130d9c1bf4b018112) (ReplayFast.packedGroup 6 0x1a6c32c8c47114919760b9862d114e22a4208865d0362361a32ec62d115205cc45388b3085a22c429784111b06159c18d88ab09b60db46b986810c1a08e40cb81db0cba370c1174ce99bb633ac6fe462d82e618b46cc8ce90c5a373c2738d471be5382626f85f499f305cc6a38cf89643320459086749c0b0d945014ce98c5a05cc6748d999a8e361a674c62d19d2351e0b98937011208cc70284eb1b32028a67cc231049e33e41a98d47065936d66da85509907320c6404e078a52293c702c40f0361380e2128ca69c0310945274dff8ca218526fec5370b1937ee2198a069bf305946304dd9897e1faa316c1731bb2361c3164d47805606aa316c62d02e6376420d85270636232468088e911b620541b384df0d5632d46a383f69bef0f1449d4df586a6171a6f4c0c90e49171e19680190122171a6e9c42508bd18b620d8527063636dc2b3841b0a4e05cc18d81b11ba61aac65a8d870836231446f83670c5a0fda6e9cd8f1b0f0a646d1462d886622e2314c6290c5919ae217858c8cc30fa422f4641859212dc1de8660836f14442cc41738c8206dc2108dcf09ce374c6c380890636202445788ad10ae1374233853f09121a1c328866b1bd222ac0b98893114a0b2424e84bb0f1537a627388ad179a1e2a320c1b70842374c1918d87011237d40b986411b9e139c44f88bd0dd2218c47083b10a820b246f48ac51af537a64738ccb096e1a8432f84a30dab05e43cb46619bee32e2320c41b09ce0c8c044831b0daa13742b385270bd617cc32086610912118423388bb113a327414d8c9e8dab373c27386d510262004403880b08ce0b246f488171af6096c0514de98a7e37a425b8df78d42197c24e4df5836e361c6fa4d3d88c614c469e4df59b9e139c6748df391c2218c40a88db02de1e5c0c481651b4b12d40bc8be099d3106c29384e70636363c6db8ce89b1f136c26e88109b030f144684c5787ca16fa0dbc4211b0e06dc2958ca703a929a62338d8094cb125c24982c114c906de53484211b0e0c6c40488af1156315c26e81b68db71b6c6c7888098af05943c541b788ca315c0db464d9b4a27d2229c6690c9a191429c8365085e114a0b9c4210ae605ca534c42114d214ac6538d8703a9378e6f186469be318542eb80f89bcf0ecc1e489be82e70acc19f8c9f1a4e14746c580610a560acc19f8c9f092e146c287804902e52a2e2938a8a836f119426d85cf05360cfc04584890bee06da534cd8714d1363e09d80a29aef191c2ed80f894d3106c2938421064602246808de7102a23a446d84df0bea1af46f8886314d2239c2948ca703762232534c41b0a4e34042f5869d0dd21084534888d194e14246bb840694d3218c1348d7f189a29a46c74df191b6137c20d85270af61864374826f111a35dc2c54def8a52329a6f6c31b1b6d37ae06c80f38c8e176c0794de9879231326f3cd010836108418d8de71bd2340420d85270ae6237c408888909ba08c435488dd0a5e28f41e6871c9bcf0c6c6f3841b1bd3149c6db4de78836149c40884dd1bcb15ec6f1c61904dd378629f8525096225e26efc3e1196533a62b388d908ce33a26e8c5311ba133d614b8cf49bbb0ecc1e28a06853300ac00c82989bb7119c244458b8462076c125822885330a64145858a9b0f06c420c81d31bb206c420782331b0e22a26ecc41b0361361e62e8d87080d325e2588c969baf0ecc45b4dd58c3208cc52282269b1f234c4468d8f10c5374e1bb8107080d0276289809c9ba312c42a94dcf84b237362a585989aff35fc4744dcb885e11526e4c311008a0c5a6e3c35309e9370627580a299f333e42cc41b18362074c1198dc10279371626d85f49b8703ec1fd4681914e22ac4408857115222c445788b3085a136c11f86809b83049c095822a9b7f089c098810a9b7b074c09e4dbb8ace119426d8db99906121a6dbc56708ca136c6744db58d36196462347f5898612dc3fa4a4f8ae6293a69dc089005a033469d4db3814209924ffc42f13fd36c611a86a89b5f02d40664dad8a46149446e4da9884e0ac46d480b5072936ae213852d149d363611f8d8c9b53109c15880cd072932262998c888c2f185c1374da79aaa32e26d2c3b913cd281626d8a048fff12fc3ff422384262ada0ddc53b047e163a0d8c223037606c20afc15f02a2124a6d1c353065906c61a981b100560cb26c4cd890d7d367e1598c589b3704bc05d810a9aff08fc4314d118aca35fa59ac3b31179088e1a9822288a70df41d482e108a52b4e2198d1895730ec445b4561966a1582111c1bb065a0a641458da3037a06e42e384951b4a1604111819706362b4a111c32d052e0a646cd8573192a2ae41118d9e9573068c6868d110a26060c55c4d9b8a86366a6d2c32d051606f419f4d9b8ae6148411185989b3315cc12d8d9895a7360c6cd88c911a6239c56988bc9b4706ec19680291b2d368613787410aa5367e290854509e9367665a86629b3735cc46288cf11ba2b4c45c4555819215526ccc5990a06161a6cbc1270215328665085569b030b2424e41bb9b0210840dd84069b2b19143518c669b27035c1d54d9187c2117a0ddc509084215c40dd4a3b947618526c7c3c51b1b2934626416b858205ac24a4d8b85660c526c4c69d143136066c081d31b0f041409e4d858cae1a1a6c1c5230a4e22c26c0c1270212)))) (q (q (ReplayFast.packedGroup 6 0x177607e85dc9d33107c6534e9783b207a274ac3b914bd3a4e030805f17ea0e9c5fe4bc781b22f1a748c69b0c7e34a251fc233147d3a3e15b8c589d1b12b40c24d91884a3642738c4db1ce12c7e26d8b1e9ccb109c7324e8b8ada2c4a4f7c41b13dd320626d8c80931315944c44a97883e2a5a744c2f9006e01aa743c043197d38262928e08949b29342a94e858ada161a741c32308093a0612a80a2867b020c044833c9cff0214044840a855f11b41578c9e9cfb08f443549ad8c322c92255c4ab0a4105a62378169092525364a689ac9cf722a458688c29cf306640da4e57885232ea4c4c56b0ace2622710c0891c41392e09c82289c6b112c2044b3588d6124c59a8e2380a2327a14cc2990659054e28e81531c9526ae01389aa9c430a2c01646d98a461b62663c0ad01b9287e663881694072c3c004498b9bea280c2178a1e929b262c11d894c9c0b08f4136415188d613640a881a893e30c9c19b465d8cba38144f841eb8a5e07ac52b47ad8a22385a39fc54d12ba148235fc6bf0e7d1e7e11e88ee8f3b1eb43ce879e9b33388c7104d89840202fc2904cc790f606644734c5585d60c145a841a98352136259ac46b09b2356c249495d83ba077c01647ad847e090c3d646038c060022489c52f18a91cfe4ae824312251cf639e873e945b0da42198cc692a312dc3c4490588521d0a479c51f03f91dae11e823f11e51d8672b876b08661d821dbcd7d076d1db63b6842b0ed1034e02780d291ff254412189048d7f08fc11e88fe8bff17fc35f40b7816e02e429042638256098a3f8c7f102f228b24f5c23d0f09278e44284331105264e1098e349323154c50c8d988e8736246a4473f8e86264a39ec73d07661cf41e6873e8eab1d541d983cd0ebd1d6e59a875a8e7b26441e0873c8eab1d541e089e2933739ec73c83cb076a271a3a1c99b076a1d0a3a9c3c907aa1d4a3adc9eb07821d6a73dc9ed0eba0efc4dd4e798e9e0ec43b34e77862e37241874e758e760c4a739c21303f539c62328488994b10cc6524bcb81b22f2a652c369194939be104855c9cdb151c6ef4e3f9c7e1aaa735ccbd0b1d39a62a28dde8cbb0d9c32e476f940e0f043b74e6787720f4c3b14c898a463222732c2b1066d1fce25f87f29cc70aac1ca4e6189fe0fe262fc4db02ca317a6fcc46509b637e2588c4db16210eae1b483aa9bf312fc6fc45f98bf2184a427c4df09b6213a3f7c4b1097e1fba62fc4bf1623154462f8b109cbf022c62743ab8a82036421583aa9cbb1a1418d8a049cb715142ae43ab87560fe2558c53906d210cc5588cba9cb30f946b54c47841234e2568c41107762b446234e57885a10bc3af4c838ace320a72ac5ed0329212623388489ca705e424f464b86b235ea1d5c64b075533d61a98cf50659394606c80f68c2b175c30a4a45885229146bd4e4f8ef60c526ddc5251b75393602380d29c97327c028816c89ab15cc26a43b7876e26bc1dd874495732ae44df83b50e95315665c8c550b1d392605f80e69c8f184c1374e458bea390e35e8e3c9c830c6c14d83369c7f32d41fc43b7876e0f443a94e3d8a7219aa71dc429047235ea154c2a9193d38e60f782269c5f38bc2054d678bea1af42c64cad849e32b264ec5331ace3272525c5331495379e1b38670955314ac2348aa89a17387c11349f993f2342c711875d0d9627b24fcc9f91bce38e24fcc9e513f20ef44d94e3993aa0ec45064e378a5e14d429889489c6b03940fd4e33876e22fa718c5350a662162717c351089538b6716871307762252716c3d1076e1c5a715ce2b119a10ac4604e2b885e10b445a4e299c521c6c1e088b69c530f4c1dc871691fb148c47e4e27845208ac0438e1e9c4b0214043822a9c470f4c1dc83cf0e8d388671083c107aa26fa710c74b077a1d8270fc1e103c600b2656c22b010e32b204ec09d1c3932b61278cac89ab089c26a85209c3b093c2cc4e1b9a2e163a70cc4331a91385e2578e1586ae321a0aac15502d9384e0ed8259045138460ed8259044d2ce62b9802d03c22ce2505c42f1989192e325865a8c5b05cc31689368ee3282c1e087709c1f137c02e4e0d88460f7422f43f786d20fda4ffc42d13fd24de49b842706a60cb4015802900320a5c69d4e0b9b520512703c23f0b2137f62a684730a4137d6219842d141937ce20c8415143d37b60d58c909b87106420a88c29b5314b42138ca6947b148c51e47b9897a1ee26ccc5310a66285a520c5231481361e18082fb05de30726b9c51d044d351e1d6855699f3317c2a84ceb811631c2316c17306de107c203862d06460414044800701451906233864099d305943c8462d856236a41ca8047067d171e20c88d48363106444341738c5a22bc0b981b11b0e171a0d8ce070361171e3168173114e105445585251bd906c631681730636171c67c81b10a56329c0e984251a8e229c4598809115222b426e8ce88db713742fa41b18b8e33e431681730636229c45888b31156136c23281b11bea22a42168cea836305cc31688a704d202241a981b10db610444544ce9885a33a24f7c415083227ba6a3c469193e0d4c156832c8d031a044fb4ceb891233ac6a44abd89b62af46404681877227a232ec36913d9171e31681730cba229c1a985c7082a06c232ec62d116205cc453831b1152197427388ad0d02366445546819ba2) (q (ReplayFast.packedGroup 6 0x2e0c5c38127029a079c02a8b7c831b23d40fd417b86ae016c0438c7d170e028c03a81d1025a049c5bd8b9303ce2aac4af85d30b42255c0a4817b031a2e524afc95f172225ce186807692af1dec5bf494d80b6028a02cc0590932126c5c0806980d20612486c27f17091bf600a8c6880db02a403644c5898a0162165cb8512922e440398b890ef62dfc02d8b071dc62e4c141890d068a09fc09e812916f60e9c16586270c3e1bf24a4c2c7075a243c1888076921f0114187490d85da0ba41708b27172201cc5c4462983e62e12262c62909890a5e1a8829692170c2c03c48fb825a2e4a001cb7b1566000a35fc3d5079e1d5a2e2c3cd07a627d22dec90f130a08ec4a445bb928a269c11d898286bb0d74486824312b10d7611f823d11f1091e487823f047a23ea116c6bf1299088e485824312ad01563458d0f00a90716119822c818b1c1c064880880f7074c03d899d0b02074c06281c50446355a0e2c1d30a52031410580e3151e016c75083a1073e2bbc57c812d0389031629481d3042616040628af5044701cc0e6c00f067d031602d80c51d423584281850b151e07fc1d0839f02562bbc57c81c586aa25ca069c3571d1a12b401581a080f714a40e9821301a606f4041807b018a14a429681d31c9a318c56c8d61151e071452483e715e907160e6844f01d600d42c08af10152071457a845f0dee2b041a2806115dd073622780eb006a0d0457880a90dee2bd40e2c053089e116c57c8347048e2be409180ad00fe172c2e28cc7173a073c0e68e9315de2ba41ab8ac481a714a429681d30426034c0688c6281a729ac0888aa5024e04f203dc1c5044626540e281d315b62b8c0e282230a562b84062858103a606cc19f80a90a5214b42dd807b0b7a084c0698c630c6603ac1ae8a8f068201d2571c1d30a52084c5784adb8a52084c535499585be16044ca833e8447074c11141c583a60714111c529044525ce2958583014625cc0418ae2956f1f141e287c8818b031429680d0818b006c01080270a06142c294850903a6084c7938dbd018a2a3c55b80a3026207fc57481830e1a079c5644ab79e4e3bdc0e98529042614ac0b88ab715e202a401480150a5a3c841628aed15b62bf26dec1291b793c9e77b81d30a52084c63180eb18f62a3a790cef7006a0d0416f8aaf955e01aa6abc5291aad318e294821314f5099e133845e8def02a437b4a499492318a77bc01503a63c82524c5290a5a29241d783b9116129262948a491ded3c961ab81a08fcb285425f87e49e470ecc4e04f21861e2672524c3b311a926664cc835c933b14a41098a48932b1604295852d00a20cec14582c48017002c165497592ea2f9c5ff818b16b125d64ba818f031a2d124bacbdd03222d22116c22d0262089a4b6c15302dd23de11e823f11ed1e7e11f879e925324a44b6823b132924d64ba893504762672618c2f718613c7e00384e5160e2b021bfc36507660dfa1b3c36701920dfa78ec2b715361b1278dc08901060acc19c4e358136026404480851c6936de2928db69e33106463243f986d20fe278bc087010a076c1164bb58a262ed278acb7f09022e22789c41d08150db6121836c9e23022404384d89e1f021c042823104553c362c282b3067e33dc24b4edd88d211b40d08edc9e1712f42998cf89e1300a41ba8ec592ee3b142024cf999f23202783c233037a324409880a29e0b00b40838e269e070c8c21c84048d5f021c04486ae9cd708f47358e049e0310642fa4c638a5214b463188a49dff100c63a4efd868a0d72631cc63116d3bee3c888cf02ca203a77cc16510113bde29688a89d4314b438b8ea11deb0f344524ef381fa225a778ccfd0c3904860908cc69ddf118c5724e8981523a22750c529117d320e26d8c82949b14d452643c393a20f0c4da4775879a1d8a3b6c03b1d411d863b0876d0ee93bb62a682049dd7066410e4e538a7e394a774c127027d1356096812701391006127864b158235ea112c225080213521ffc1651a990a5e14b83ff06593b9e0fe8201026a362407240d592ee03542024ee5884e0af41c74ee386b22b020adc2430a6a12e474b815b1431392e0998e4a9d2f05e474b4ee18a5a15c420f85869dbf10b46a44edd8566362c3bd84969db710740854ed994060a2c0044cb18a5e2af24d4cd2906ca32c210cc24303b208624adc0b50172101a479c51111e5243e4d4895b0486243a740ce810b313b5e21383969dab149c20d85f49da7059446e4ed180860552767c03500d503760c4818503ea0562058c0b101b902de05b80cc999b108c6664ecd87420f5a765c03100d53b2629a8533122d3b1e0ec821a9d8b04cc0844ec3826e34da760c71b0e2e10bc3924ebf869e0a440d04ebd865625da75dc41d0876101a543c42b150d169e2d38d689d730d0c1ae4eb7830205b275ac41908a9336e2118cda8703106c06483809b2b0d941d98d9506fd2b7e2928adf09f213dc6dc4d779aee0e02759c427067d3ac620a85f4948b17d422a861314893a461d98e9114ad169629d85a50ce53abe09f813d1d5b1094480424980a60922755c159030d3aa6091839f198d341e1a68d069d4f0d2414382ca9d4b02ec34a4ea382360372138c2710b0d1a9e09186a69d430a0c171837b053d2d5620f8b549d3f14e42d285909d3b14b46534cbd997a381274dc421080d) (ReplayFast.packedGroup 6 0x13a403a8ac50a722a3c2a2855d01a2218c13f80c901b222346bf8b9a951f14a42a68d2d0aba22345668a4f1cd621e2535ca491ba628ec2a783e894cb130c3cb4a45948a1bb4374813b1b81291652283ad02e528ee52288bd0e420f6c4578a3b11ce294620d80c919ba0dfa522ca491ba528ee5248ddf07c213446b588bd0a8e117c4748863083a09fc4648ad3111905ce51d8a49084a2944522817306760cdc025809114c701ec5274a4591d228ec52888af083610940cf852f148a298c13f89010e4203440648a7a94c7205443c819f11d2148c680888d046e08f462d8c650a56137c46d4a4583a62912528c19f0a5a3aba0cfc5730ae234fc0cf887901fa232251dc8e91492028451d88af0a5a108c6e98a510276049c1c182bf05561c8445e888d00aa298419d8879149e0242530cc510e823812528c423014224240938b55065a0dc423b8e62947723a42978a4906f2294414d8909027605cc446887914763812528c8bd08363a444744a4d85360c6c4844a498dda1ba47714a459b4e22324f2c4bb02f230124b0c52b163a241c159851b0a2a143c2378ed1062a05b4024807e8eaf0b140258c768ea7076c06089608e8f149429389b48e8b1d141de87528e8b1d141e083cd135d1d163a283b30e8d0ede1db8ab913661d5c1df89e493db109c1c7499d871a03424cac3dd01a10e2e1c580d080d301a41004985882e149c2b58a4492f314d44afc52312f1255e2b581d90d2125260a6851b1d791b0e3618cba8b2308f42c842dd85ba1362154c51d03be0774154447988ee11e46548cf2921b0dbc19580d50729241e159849691f714f4324863b15ad0d4666486bd03e21964730821a85170d4414548f5804e00ac53282c48fe722b4064871e8fbf0cfc210832d0671097e12f85988ebb08ec121898e813302640a044fb8bd613ec24246cb846a3b82353c0b51b2d1a2e49c82d88d071dac4834681931628ba325c3c5148118a62708c948397069411981ca8c4f3b6c74245e5884e1aa22efca4300a21bca2e9c8c50f1e20345e688c68b6b093c32545a1847629322cec4fb18c1131629988b4895b0cfc19d828b85160cb2255ca511dd911de014801901990fc606488a684931b2c12483cd07a627921e3cd810d010b2e0448351158109de2158ad084931b2c50686cb078e27b210ccbc9175203ac5a941f583ea1dcc3ae83af0ecd07d60fa8dd70ead07d61e28d7883e7144428f81fe83d7134c0ff41b986de14bc5418395075a0a6c67c41ad85623b5a0c8c24303b203641e081ea831f066410c418d897e1f820b3c7f3145504e609c844a82b3069426c4157805a11dc0d3814d865613620a4c51d0a1e07f2097c0b50215047e02087de80ff0ce464a8421067d01b622d8056806b062c0a4803500da059c2f285b480d305640c24001800206b45c2405988d6125202bc3511dfd015674d832c808b129c255402f9a1a2944117400580563c92001c34306b500060018b2700020b7c0978b8b014201a2001c001171e04bc5c580a106060be408f8b9080032e3c000834711f500065c78003000200bc5c0811900aa049c0958b2716fa2e1c03e81d1000a063c5ca400381520112000c045093204bc5c58b8f005e2e0402b8119000600045498b8d01021672001c02f170207440958b86800312640178b8100b22e4413b8b95031e01fc000800280b304bc5c5802f170204641848b951712063c01b824901020162097c12f02522dea0a3c2e10d6904be5c78345005e2e0402a8127025a04ac5938b7d17262e1c05483a70d05047e4b78b8880ff00bc5c0818f025a2e4c183806f0b5a16c42e58ac7170e04d40988b7b16fa0e7c5558ea2800709dc0178b8100ae0464670807d16fa04bc0988003170d016675f8b8c808b0534593402f805e06345c2402f96f600bc03f818503063a3424c81e5171601145938b85024e04b40958b7d15562e4c5c380590d4d01165ca830f00ee010c02282df17123c541418b8f068a131203fc017061e2c9c47d814f16fe00d40ab8b8300fe00bc08c812b170e073c5ca8b8f01bf0c140548347049101662e685d51a56357c02c814702ae2e0c34581b3159901660c28e8d09322e2c5ca834d05e60162034c3f118d100be0178b7b00d22c9c18780170c52060a034c02f16f62e1416581f319a100be03481e5005e2c9c08f80670596049c096814f159e2aac5c98e8d09322e2c35383a7069a17546af80de80d3060c00b814f061e0b2c593402f80d20604017411f972a2c9c08c8a6314c204b40c88b9316fe2e146688acf03e607bc0f681e503ea2dec5c38127159a2df455581b90bbe13845c185cd042e33fc08f80ff171a0fbc67a42cb96fe06445ca427782522aca0f3c423072906360f9818c80b30e9c06f402f830a0c3c5ca802f0086011478a8b89172a2e3c17b807703ce0c345c5834505060164313861f0541079e2568310831b060c01380e682f70d0c14282d0829b05ec0a68b8a82f7034c02a414d829a25245c8414d829a2e5202acb9500aa053603b8b8f061a0b2c5c540559702079c02a827f04ee063202ac1e703ca2e4402d8b95160e3b8c5c981d503662e3c1658b8b06ae05ec562894d00ea2e0c5c3812716f605345be839f00a9079e5c8805b172a2c1c7718b9301c62dec1cf890d03aa06cc5c782cb17160d5c0bd8ac5129a))) (q (q (ReplayFast.packedGroup 6 0x53465141a189c6067a0a6c14d0582069c10f837482af107421d8660813b138c04e4107800e3af40838156813b159c0cf4061883e0f7421d845e80bf1d3c3b3405b9c3a140c118809d020e0414313401f86de299a00ec007010639340168c4b055627b200dc54d03410046141829e800f1b3c0038d1d165a074c2128b2d003e017c02d801b002200740b680cd00c225d41ed82790d8e2c4c3718a7518b50c5e20f8a8080c3018402d83168ff70ee455545a78766169c20d87fa94630d946b849df8846117a3fdc3b31a511fde3fb87fb146213044ef47fb897612d44ed47f78f9e1fdc25987fa95f3147428985190a3e340c2574af183b22172347cec30d1e35ea369c2bd084e1b4a577c4b518890dfe20d80c906fd2bb6237814f09252a466408a911ce12ba60428d74945738ac51588c295c70c2c66c4ae185ca30c256dcc2d186e0b8461f4ad9986a30f41758c4295af03f455843778466089a124c3db08460e5a0fac24903e90dd62b8852106ee0dd40164ad387660f143f04ad1810e31e2346c07d0d192b361cf80b09457235c21988b693ab37ec51549c7885a10ac4e446978a5a1a5a493c231044d248e316888c909f1e6c0b288188e6723041d988b28e531ca4427873307661caa427c3b5079a24ca394c72912460f044934439883a10e420447979dc61662152c2a50f2d1d3e6cc89d507761d3a3b3cd990ece271c1e88a0c8da30cec36883369097213c42584dd14692b1e0e18d4a95730dcc0664aa59dca146c5374a658ad215ac4384a5981fa23a2529c88501fa21a2338c525190512b62c284ac843707c432c821b09fe19c2512c13319cd25864b0869a92cf1e7c4b349f18b3219a42148cc4939f379c6ce8cc48e831d0444e84c30f29272e273889c92a3119c7294351885a0d423a0c4b912a1097e095825e84db09b43a08a18935337a445947b98f7212fc261898c8f731ee43df435181fa10541a843f187e21c624cdc70f019221b24b0c63f161123ee39180c9116119f6434867d10a523a611d8ec691cf149c44045bb9a0a01e419f41d1811e03320e7c1d1039e2fba034c21300d10d761ae85ba87530da421983a88827262c512436788260d9a229c3b108a50c9e1938f0891c3137473c47ad8a361eb208bc419022d19ae1a48d408a0f141c33548db8ade36c20a3c345028d234e2138e629193107478148bd814a3b2a457c0ed1d51227e1ce8d06911b107c529487980b63a1a431c1df1b11205626d8b208f5b0dd43d647f58a7232923cbc42113e11c863a2899a8ddb08c465641dd83ba37f2375c4bd0fe91ba64de89cf085e272a21bc437198d1b560268cbe82370334068804f152d02c608d80b08d83100c63f468b8a222eba335c50f0a3a1454345465b87a6328466245e7992614442ad419f824a067c0a244a3885e3462200c4c10a820b24231817909410db629f8e96833f1004474819f10c614ec09288d3117a26a421786c10cd5067e1b688db1a5a239c0cf88c90bce128c44f45e7824a234c20088e9085a179a0cfc40111d20db446d8d2d11ce0494469819f08422c4c786889f117a10bc2f3c3cf080223a45328a58896f0614567846f092510061b688db0802128e0e989608803139c47088bd0a7a26a444f8abf0592100447384b719961a8434c865f11f6128c21482530daa218a200c4e711c234b43cb818913ca218a1b6c36d135222f21b6c6eb024a234c45e836d1a0223a40e988151c12390a1b6c36d11ce100412984e710c6238423184b1192e1a8432f8e530f2d1006214812511a61bac1b688e7155622f21b6c8bd06da1ba437684010a4a1bac09288d31a0223a421781d308aa137c40a436d824a234c43c836d1a5a218c39084e711d2223445e436d91c20db429e88bc86db0db4696886286db22f443c81d911c2118c6ae8525033e0494469836d046a1aa42f386570cb6177421088c88bcf0d94552436d90f207640f288e108c63574294852508f6067c375812511a6205426f836d11d2150c3cb816f02f2059425a8bcd0cda18ec2f3836306ca3aac4578bdf07be1284164889e86db10bc1b64ab39ade325a446c0d911192aae6a88d68954b22bc1b486cb119129ae2a28d1519a2352a34fc3190d3e0c5a524c0fb081529161b18d9303e528ee1ef8a989353049446983bb0e4105d60968174911b090c0ec8e9e88a7105c22946eb824a106446946e7979a37fc137469383b21a4a2d0c41501fa38fa21ac5b9066d09c62918d10848b118c729417387822f2a092ca491ba60eb409284e714d60f740b988e6824b29246e983ad024a239c0b9812511ce29145248dd3075a238451d889f111a332c3528619096e09b411c85990a06152c55288630b4221e2092ca491ba60eb42128a3b113e1ba41ee8721115e04942758d7b0256280419f87970836032414d80671aed04965248529154a21e445e88e1084a09144468125033e36c2092ca491476227c2128dd3075a238445e83dd0a522a9447482c90a7a113c547831b0b722aac19f829b00e6170409286a8848b23a429e8e6a824b21e445787210dce1bac068823708360324000827113522ecc5d680a7086a04941228d24955722bc390889f0662341468480c9176634bc5974a8f884a2a3a552c425149e18b4547c9090da20cea535c425115e1ba437684e711d229ac47388bd0e42) (ReplayFast.packedGroup 6 0x2ace58389bb1ba529c636a8394949321ac25e887493930f544e449cf937e1c541e088a4937f0ecc1e68716833b336c420819c936b228c25e88de936710cc6a2447f8a6628f423f8e9093030d64129496789be372a4a7c56b1c11240e20a8ad68eb30f041d9875890830f6c54c483b89a608123cfc09d1e3226323aec56519a91bee2b28567146d1ba62b389808daf10bc74a46cb9c0e2702306c4151075182e42a85b50c16276c52b869b0d3207c443582431d8e055c779460b8e4216d442a886b0486244a302c41b083226ca2f9c23514fd16d601e88a28b4b3c8c4da44ff9b1a26321d5c6e9085a10cc4df41578486314c30286730852055c763419b81b210cc2d2415781f62d52092c125120604943ae894e824b259c11d879f124100f601e81251a5a055c01e8125033608c477085430b6a182c63a8e1c8337138c0ab803d075617cc2a1856d0f12066c69b852d06de05740b78807158a215427f819e8757055c01e81250c1621ac44c885508320eaa305c42307ba31b413d856d0d5117ce01e8157024a15b411a85e48757225444b87131c5a0eaa27fc86b112a1c4c06c8199178105760ae81ae87f7076c09b8133076f00bc10242259b3608120d0c52515c904960ab803d11360494271887f007a149404e88991c5a0edc0cf419b888635ec0988b54824b273c7064081849e08c42a5808104a500f601e88a081030894553403d834200f41188b7a807b226c01e8b81158100f629181a1013a049401e82530852226420c860d0cd2017c662403d807a049444d85230342055c04e808110d6226420c86ab0c0a21540ec8807112e0dbc20f84e3033e11940cc8a71043a0c6c524408182ae1b2c44b403d9136148c0d0809d10d6182c271825309ce10a40e980fd082a1aac2f985a1196a181432a84fd09fe0fec10e8081007a2b9c0cf403d89fa1b5c420883f033612c4603836b007a121a305c89b013a105442a84e71bc22272092c89b034221ac559812504a61bec330412582ae2e0c42a81d909c604943058896970714b42118c8f100d2ace0d08ab316461982559c86b113621547648ab306d22252559c4e703b2148c04e89db15662272305c19906de10ec75d888d01f60c6c10e860b14092ace2318ab28cc319841294b818ada055c0d08b7f846a1a5a5bec56d1b552dee2f08156967310644af4b2d846e161a0d0c1a10e25275e25c89d69387106444c45e18ada1a5a0d0c145034210540ab85e1139a0dbc4648aab1d75178643f8895078214cc6d341a19142226c0d089c287fb17841fe49c38a4a02742fa869b18a2374427389c2964f066458f43ab81fa0eaa37dc43b0df52c863368653163d2bbe20c891a95d3109c296852119ea0e0c19b4ad1814204f2562c16511352aee21f859893b722844dec713078222523a6c9db0e9a0f044e04747939a1d241e089bc8d8f34f444e4661887e272a02dc43b00b5055e0ab8892876f136c75a8e3b1e31055e33083b702ad18260b28bcd0cee17c457741578d8e14a40ab86610e8e226c55d8421149e1824560c4e30d9d1826210841b013a15ec2fd88070c120a6c19f8e5f0f112aee27187cd083602742fa8665113222545438896800f001c5684aab800e2ba236ac0070da91e5e003879685bb001c16e42a9800e0aa2165c007059523d600388f48d67001c3594a81800e3c1a39fc0070e7d29560038a549403001c74049ed800e342a4e5c0071b8126ee0038ee29373001c710495d800e25724dbc0071c3d26c60038e26935f001c59c4985800e34ea48ac007158120560038ac48ecf001c50046b7800e1ada3abc00718f1028e00380a2805b001c016474f800e312a330c6610a8614a40ab856d0e9e10ec3b381db09c633d4484828d0ead1d9e0ab86610e9e10a444a8713157621523a7c00709d635ec12d84e3140218b463b46618e2622845288894857f10ec6e7425581921c4a0abc893057e108444d81570cc221ac15f87470ada095462b8db10ece22543a7889c8ecf0f94660474f8a7a0d943c48463013a201c42a8bcd03b233c212acb0b04a91986449889b10d60afc0ab84e30cc2226444a87cd10fe0ebc4c24661800e150c275843b16162b142cc4157857e19844da84e31372136c0ab89b308321d3a330c2bf09c6055c3a389f91136228420d809d033e136c2f5869d0cc11d3e4d989bb013a32244d7460989be02745458365112910e614d881484ab001c2108543087635ec12a8e8106a6030c21c42bf8e8e02743b3874f1a5a139c4358609136226d43e28915136e0afc4f6460990d61d9c3a78d2d112e1c4c44a83b50c111d3e44989cb10d6225c44c80fd1afa1d3a4f6c46303b214fc0bc84b50a01272e00387670a52109474284eb139e35ec4e584e304ba280425649cf800e2c8c21f8dc09397150c12f8d7a8f9b136c0cf47678d8e224a0d0c4db03411d3e4e7842b11291b8e21483e91ba51b3e26f84db10811b1e44d872109c6067c26d809d11423b5434d8661992e272a304c855112a182471d8aba8c1303f41b386091d8d0afe1b489ae844312fc25887cc834f30bc61283f517b1053629581a70a2205320d3c007065611ac26c81a71d7a189c651822105820ab4782410786de328c15582bf020d189e00386b714cd027604e856511450dd60d28d7302b1087e3ab8ca2829b001c357846b196e)) (q (ReplayFast.packedGroup 6 0x15543bc42018fba1c142aa87ea819b03340ea413588d62c72066c02f06ae01a4017854f160e0aa421182af0402257406681690e9e074c634821315a201946668aa9030a2c1c05181c3026a124a066c02f019a0aa2100c01505860fa423940cd857a033464f8c59040102d605980b5076d0fa6157852b160e327c28d85150a1e29c209ac149026a129a139c52b084a09cc18c835309ea290c0e18a7e8633074c63b86030d7509ce0e9852b18b2352c2748ac7055a112c62d420188de0614287851d0402081413981d4855301a42a783e915650606439823d110d01fe154807f07720602154c3c50766282425c87e0830327dc25c87d280ff27a425c87d080d30604017854f163a143c28a851b05661bcc6cf8b07055214ac1ab8069019a0f9c18c8311001e01fa066c0cd0da50d5e58e850f0a2a146c15986f3120e367c29581d309ea3b441ab8d8a8093362c0248ebf06710e0e1c18520819b02cc066804d08e5129e28e84a688e72c1c24b849305862952160c51d08e506060c0814483f7168c03c8496830331cc0c0802f04fe074c58384ab055a0b044ae82010a1e124c0b68aed0b5607ea255c497193e054c253c50f040111e61a9833888e7054c2494201896e08020c0c02f03020512225c57d161e350c19d418198b2352c02884690a9a0ab470b818103a605b21e1c54b04ba2aea1d5cce5151d0e263ac877513cd0e1e6e38a8e864f0eb455942b980f60752145c5650a4617d435e8d48840712c43ca41fd840607f4217828a84071fbc217820284a3269425c87be8443088412842b58ad61ba20fec1fd0fd900be01782ab8556236425c8792855712c4147c4bf0f290a2e3f184b9141d098e4ea8a1c84a31fe425c8a32816f11e405b4221896212fc3fe42038a9e12c43f241fd8972289a0b3c3c7097212c42e2870082c31bac11086eb13ae1f2a069c839138a1f1c62f89c0805f00bc06880d2805f00bc06984e903f209440e98b07084e058466f833e82c3109c296854d009e0e1c1558ed912ba1ce402281fc81c30dbc20f80d481a700bc58384e9014604ec0178b0709d2028c27081d301a6162c08281f681a700bc27484e103a6059c27380d3136a0f0c52f8429136a26241d584210786295c34e854f07da148c1938c870406181444d86cf0bd5034e0178b0709d2028c12881d302de13840b3854f0a9a2c1c1f38e7705a6034c3dd82b512ba058410280e10059092e5bd8a3c8407130c25e8ad90fda10bc3f141678a9a059c18b8ed70c1e145c28d851f09c22ba20b0c47302c107de0ed824b03ed059e01781d309c2080c0b3828b084e1b420b3c20302ce01e4017852d09ce098c4ef83ab1b32167c60c84270e71098e101802f09c2074c1c482ab09d20cb4368420382ce2a0c2b8802f0a5a3ab40ffc54f07d507de2c58aa71b3612aa0b0c18119de058204bc54d03fe038404b416782ce00bc1288b0709d2028a0b3c1ad02ce14b42a681f7062e399430785170a3e138467a41f78a5a153458382a705720e0c4ae852109d23b620cec705097e1dda0b3c51b0562183a06bc2b1062100be13184e7149200bc274812d089a2104225402f8a9e292413184e716f6084c2968b07005e08e40b3819d030207dc101874f01ae3722101cb07008a0754032800f0ef624420fccb07014506760b38b070a9e13a401782130f6a2eda0b3cb070a9a2924131854f09d200bc11c84e716f6084c16980d30f6a0804345895d10c6035e1d68cb912261a9414787c2805f2924131852d0a9a23cc0c084a701a600bc2b8836f111a107c29081df130a0ae40e68314805f2c1c2a68a4904c6153c274819d09c2084c479802f01a606042738b7b02ce1d3c0f982b91b92035c18a83ad00c632e43d986990d4619242ec8a4501ee1d820b3c54d1492098c2a784e9033a23cc2708213005e034c25384e716f607e40ff851904060eb465c87b30d4619a43a98167150e376451042038a5a2c1c1888dc9054e1cfa0fcc52d03f201142be8ed900ca080c1ca48f38a9e292413184e109d2084c2a681fd03f623cc5da84d305a6264a431c2b910c60c624c9c0551cc90676273819c90c701041c947539456297a326c7dd097e27ea0c6c18d08e212fc32644718fa20ee43e9418d9bba0ecc1e2818c84c713a43a98a490a9e098c1f3847084c7098c3a9854f10c6139c09c486389ce112c09b8e7284c713a413147bb8632003c3ef47b38fd21eec489823d12e212fc3d9426389c21d4c2a783e71492098c238c0d31ced098e3a9854f07ce084c0fa8af715ea139c2a6847110c63b9c0ed826303f604a44c944719832153428d851d08e208042698055081a28aa5c3c25701452e160fe87b504012b0600783148ea71d4c22d8ab28ea713842748ac1084a142c28c851f0ea6101c2c38b8383aa071c2564b7b8a5e2dea560cb0709d2153c109854d15822c1c40a402f83b600ba3ddc7bb097e265a3e1c7c3097e269a5c0c787097e22225bdc5330fd3284c25f87e895cf0a2470a4ac5889604cc2054a49828a1ee42a78ab3075a084c27389b5122608f456281db14912b1627389b5075a244c11c84e90a9a2c1c560c07503fd0eae4da83ab098612f44ff87ec8fab076c657802f83d600ba2d2c7d5158212fc2d24ac18f8e0ecc3e24ab79b1e067a1e1c54f0faa0f0c25f8ab68fab130c25e83c90fa9) (ReplayFast.packedGroup 6 0x5cc1bfc5351aaa15420d8c6ff02ca1c1a0c8c41911f905ce444807f0a6a154434d88830c7e05cc388837f110105ce03f85350aa21a6c337859d0a5a06c42118a4f0a6a154444186a10cbe05cc43f87870e2221a420081911116139c44841b1836201fc26d856711f916764448d4d0afb1e1c0b288048303060446b4555952e1cb2267c6c513420a5c66d43fb89ba3c020b9c54f041a05cc3884101882a1c62010c0210201095e12b83fa88db153c305416182c21fda1d4c5390751008e27b84ce802f008c00b437584660dd2102c46d040914861b888d28a3b159c52344fb8a4a13ea28cc4170c95145e0418a8089ff3b7458e44cf8aea167200bc01711e912ae210890c894f0ef478544799c4a27b21c3c38707660f3439b43878e6a0f044b4431987aa0ef43b242d3985e30e41738b7880ab015419b42b9883228a2155c415133d0aa620a897884c71064411425f84be16620b9c3db01ce05ca130ce670edd094620c897c81cf039c37a837316d1091e1b484330b41088642e83c510ad080620c893a83a324bc1e08730831b14cc29a892e81a70ac421385a9035a0dcc0e8833e80ff063403f80d3084e0ac4732833f1d7e2b020fec2b7092d063603f818d01a607f42c281c705620cfa0fec02f031a074c27381fd04c201fc0698e8f0552153c1058aeb0d2d07f60c682330ae61a5c03f41bf8962091a0cec9ff04c5059e29a8531128101fe1288167075a2acc03f4167805e0674128818d01a613ac71b80a103a609940b3890705662c7428e81bf06ee0b4c19181fd040106fe0df847882cf06740c681d309d6094415c802f1c6e08840b3835306310946274819c83fb0944489419d81a60e1c0c6819d09ce074c15584e703f906760ce80d31b3e13d20cec18d094e06742b98233028a01ec62d419d833a00bc6b682a90955067632687e914a20672255c54f1226163c68b873c894f074c0c64101846600a400a89b10202028a128c02f048e12e43ce41fd84a207f42988da6848f091c2de428f8a162be20b3c251005e059c65c869918a607f425c84b103761e920fec28f11b106360fe80d3031a123e2758387920e0acc58e8cf708da1f7a155c38707110a2e298828a831b06341554387896212fc3eb83cd0e0507f60c6838703f911fe529867c84a30944225c4b1097e1f020fec0d3031a07f46e38e6483fb112c0c681fd01a613d4110835305a507f60c680d309ea0d4c16981fd14bd112e0c6807e85a7241c1598cf706710aa6017835d05a612fc3e182a904761eaa1f4c4dd146d0b4e017879d097e0d72154c7b7097e260a0c6c0d31b3e0632125c56709ba17aa0c6c18d01a6092c25f82a90836106445583db119d0aa61548ab30832106c4fa424b81a6092c20d84190f160f6c3c8424b95660aa420d84190fa5063655b824b031a00bc41284bf0efd092e125852309ce11fc2fa861305a60fa425f826f11110fa62918b8109561e6a154c2b11cca2a6415442d3805e1e0c25f885e8497092c0c6c4e708fe034c2748ab5075a2acc73b82d3031a0ac43dd424b8896139c23f80d3005e153c29186ab0ca60fa439484e708fe092a1f4cda91cca0c6c1f4447f8aca159c3ff86fa889700bc4a184bf0f510fa66db84cf033223e2145c5330a6a24c2069c74101a61b341f4844b01a614b4017854f0c1615cc1198ccd051611fc2bc840f194e129a23fc02f01a6112c1f4828b091e153c30582330ae6333402f8535013a28f465c869918a61f3401e89dd13a21b2c4c6428b807a153c30582330ae6333448e891f15de246c49084db051610a4216892312310fa606986cd07d111c60708a8287d30fa41938517089600bc1f4803d08fe11c427f89dc88ff11fc01e891d123e24842328a570d361a141d5451787d2034c211802f0896153c74e860a87d3112c23f848f094e0fa2255c23f18c9129e01e809d0a4626d43dc823f094e12fc78c87c8894f1e7c4e843e9805e0fa2247c44b005e153c3058da901a50fa648e84bf07d111fe367883d09ba2762239cc5516a60bcc607444b88961b3406942f195da05b2126c52f0b1d034e069878b0986224a069c0d307920ecc44a40d381a6139c017824d0986228c43f8d8d10a90936017879b0f0e36343c14153833e137440440d382a6074c44980d31a963164028816d029e054c14d84e70a5601a42868ead0c0a225474888a282a7074c0698153049a130c273802f0fba1e8c3ec87810f6214bc1218607031d09360e980d308e6054e6a58c5900a214ac65382311356356c0a98c9b124e09341784473898600bc06984e718b2352c3c180510a5605b4239814f151e10942dc84e915e62402239c19f0efa1e6c3c28ad50f21034e27385a5005e034c239847f13ba24740e984fe88ff11cc261879288e712fc25e87c5136a12f404e8895083611fa069c0d30896226a069c4bd097e1b3c0178d6d013a148c3e280d30836292a238c4bf097a1e22225c4c3097a1e4a1f4c02f0f4212f43d24383857a125a1abc52b091e0e0a156c5330a6222ea102c2ad193d01a62348d150512385a017c02f00d20acc1f44069805e01a410284e3193e11b42758356840b00bc48383e8826f04dc10243e980d2139c3a043b788361064454435799ee1f7a161c2bd193d0aa664a8310819b2b4c2384069805e01a413980cc8403080425c8a2313fa))))) (q (q (q (ReplayFast.packedGroup 6 0x55e50c869b0d321594292847d031e189c76a85f504c6055c20c88428c4f11ec55b418f94321a6c0f885650a4a137c780819f031e217223eca190d361594292847d105a20ac26d8f0088fb286434d85650a4a137c780887286eb10941228a190d36167c0cf4159865605641ba851b0c4d11d620a8419108d0f1e411881d10420f14544424589c21e842b78a190d36159429287b1046a1a5c3d1824513de17d2122c7b10f4208d43d1856f0d2e286434c8c530d42197c3d98245078e3b7c23e88a8878f033423a83c688fb286434d863f0d32314c350865f1dbe2c34468879108fa394a122c8c7048a1e3a3d9c85d1dbe216a3d1cd230a121e8a3d8c7a114321a6c2b285250f6217d46e187a5076d1ec626f8a190d42197c4008813048a1df23d0c1d309c2159450c869b0a4a1e842fa866f08f610542e987ab884a1ea619586d08f4b0dbc3d1c90514cd1e8627084df0a9e20043d18da90f411e8e409877d02b6200a3d0c425194e031410780d114f51e7e09d86b2872f0f6c1cb479d8052042a27cc17911b113de4b08c6686ff148c1bf84f909ee2b923cac4e1033d1e0636c884f15bd1c0629685690ad6233474c887c8d5f0a6c777414d8d5e053223ac4b504890ff62968700865311d4194409783be025a0f1c41507f90076023801c829b15bc0a641b9883e06e205ac1e301690206040858a8eff049c5aa4771818a137c67143fb87f623f23b2c19910e51ca629183b314611b2e29686ca87a71dc41dc83d30ec913f627e8e528d9715bc365402380461ca44af4397952e0e5a3bcc085011210223b4c3c919391d460ed883b04510f063b483c1077a1d423b4c9c90ed11dde43787759c0a220a3b9c36f062e258c340476f818a2eaa3b5c13b13951d9e07486b28ec735b44af476195ba38e23afca4300fd1d6620e840687770eec5054437824610da0e6c07303991d4e3b38c768bf3097405141cd8b0a07320dac1b50bf209aa3a7cb211a9913c627880a28e9b0764775474782ca17ba3a0c179178d1cfe39f89330a7a251a39fc53f0a8228520c3caed030d1cf616489e48e6f1bcc03f431388320c4a39ac2c9090d173e2118266859b0b342e7846314711cc62b58567130d1cbe09585988e5b022436847278e4e3c42395c54f0b7a1d32394c4f90bdd118623081a88b8b106c2e247278a3639fa154c2a9066d1c2e474870b189108ee14d84aa844708ec47b82228e17065c07d89488e1310b468c412f9bda1c0c097470585623aca381c1ab06b91a0e027804718e10996113826506bb089c0988c90845b0d7434185a704591c062138a7e8dd72a4c16c86e980561ba2243c463093a2a8424343fb92f20fea11dc97f134608ec49f46e988ea06a2341c9350d06090c3b589528d9f15946b346ab8d9e361c3558c2b05d23082367cadb15c2309c1758c1e8d570bd41718c3286bb24a447f823d047e23c20dfc35d037e08b2345c571162d17be2928db889b317bc510432986521362340ce2f080d104e4c58681082610ac50d403180620bea183ccd90ac100c601882c486030fd45b742fb8d561a2c18382fb06022d7a355c68b0d560bf417a8b748d572d941818c2a8d171a2c35582f705f22dda355cb7105fe30fa0cdc24303b2066a325c6ab1691017e02f8d990c951b2e2118c8c8d772fec0778bc48d572fd41768bf88d1730b4613830516c119f62dc85048ca70a2c520403185121582000c03300620002326c2f905ce2f3a320c56309920b8426546038c06190418282f7169d19065ac82f9181911ce23986408c9738cc3b983bf141919065ac8c1705da304a305c06701e9181e31f8b048c0b14e45344603982e2d4c17f8c0a8b8b10544f9439788460e5c66d8e7501d2333a2dec3d5077a1d8a2d2c4151199168620d8415114d167e33786851902390473844cf8562133a2aac5330c8113ee29983b914810fee6fb892486ff154c34d869d0cde13ea189c41514390aa675f8312834708cc0d141e1882a22120e8c56707f507162b385231b89068e0f081a31922071409740d38ada0ac42678696806b067c01a854f01a61ca415480d303a200d41d6872b077a0ee439385a10e5d0aa606981d10e6200d41d6807f0e5614cc26d8567157a257c14d84150aa9074606980350a9e1ca401a80d303a20f4c1ea83c1075a245c2d0892c83a300d4069807f07aa0f041d6891703a2105454c892a83a3074426d85671c62257a108c56712bd034e06989cf0069034e069803504220aa42cf807f0ace0eb466982b706fe13744bc840f15360e3a1bfc52d0e120ee438584cf18b50aa601a80d3042201fc29a8567075a153c1548707077a13744bc85a506fe1d322d2ca990201168615b8a9b15390dfe2b383ad0a9e136c55e895f0536105454b8747077a1d7a069c03506fe273c1d680d30b3f1c4c1de871686ff00d410883c11de90846108803507aa0f041d6854f06fe3c744ed437f80fe0aa629a85671172136c55e829b152e0aa445a42119c5200d60cf803500fe35542ab403590a601fc01a821100fe0dfa2cecc7f0c5908463c3887f0e22019c29a85510d461764728888282e705e416484a082d30fac552403582e6153c108807f028a075457f852b006a070c62d40359a9606cc01a8169030d00d623d82df1836125c5f38bff00e62d6401a8c16880305e4445417380fe) (q (ReplayFast.packedGroup 6 0x31a4032801918d215cc0158183086204340bb85fe821b0064634802b0ce6060c21885710a2a14342b6856f0ae6353c08785050b860d2c2488c950b82049410b84af0936074c0868199107d05de28a850d02ee19f42574673803231a418e45ff91de1ebc0bc896483d314ec0f485ff0ce5193666b84690a8a334470b4591997a16421b6c24306d917de0ed87610ea1178e11c82dc86ef076c1bb45d980fe09c22e2c525113516a673e887e851f08242a3821280030004035404581ba01140f6828e8b4b151473743fd87fa1e2225ec463096a17ba0cec4bd033a284a2bacf250629157e03f852f12bd0ee61dc8db48a43066447085f7163d147e1d7842f082e145e54f8e3c8a1716e466c833689e314ac62d41ad87b606b226cc69918a63b7a25fc3430d110d361708efc8017172c67e83a7069a002c5ce44bd833a136223fc12b025a35ea0f9c0a300ea04ac0f9447d8a8e157a0efc1df19550d462888350864b00bc33f40e9884a0f6c66d80c701d20c94226447786562cd2149c6b11d7e0b641498404809314ac6cf82b3120e2c7410289ab0a3614542878a5510f2012223ac4dd0d9d11c642284dd142111b62a68c591a9601a40288eb68453141c66c8c9e83d7076c0f5822888c3149c455444b8aca259a1fec165100d0fb601e898e878f15946e543a988ee14821bac1750efd0c9619286d086bb0f74660421f87b606b4341821e86a3146c28f8ee6865312cc39a42dd83b628fa12cc41f04b10b16689838e80432e1c0104265884e0cda131c133000d09661b786808493106c38a42478aca1c3c38b82470e3108b62a582590fa9088e14d8a908443028427a421f8b522ae40d642118656087a106c36f04071104741403187da00c20e5c4df0e8d06fe20d886c81ab03f452e405b80b600d4271805b006a13840df80d5097e12c4583805b006a112c0e587a711ca231c6c683ad15661c2446841cb88420cac0ac86d0837f016c01a84e300b6035425881cb006a12f423d846d040612c410684e10a9e06fc47288c710ee0d44468420d896200d455984e1075a23946c6888a840712c4195842109c2399419b88ad0536169c45d41cb806a13844304117846606940e5808f0652020c4db835d09e1040e11981a503960ca4041808f136e11e46d9851681ab016c01a84e300b6040c06a8d6d0aa61a643528c530c32045c0ddc26f1121045e30c811704de3b7c4424117910e06ec42e40d580b6040c06a8035084211d419584e11c6e154c34d86a30bc619a4101836f111a11c475e8429075a03ec19d808b022e331446b41178d72045c111420380b6040c01a84e11c6e154c35286190d3607c406a847519460a6c2a7822d006a080c43e88910e16219a101c3b70eee1ae4748842f1151070604782c48207035402d803509c238dc21281c10096040c2a941e185920ef41d441038d32314c34d81f10206078410181bb14b221f2101c86710a226cc42c41e188fe22420e0c233034a293c285826482af069413241038d32314c466885b03762212025cb23084a0cac2308ca30676012c0e0894905ba040c35940d581aa016c083c4e30069035602d80351ada03540ab82031032109c2a9869b0cde137c0f083751c6a041a101c15700b635b406a85530d4a186434d80350406084440042038aca38243d28dc282af016c6b6803502ae0834651829b1032137c459841b06fd055e02d8d6d01aa154c35286190d4619a40ab8203078e08465928804840700d421087a882af159426f821081ab055c0c7805b006a055c1fe82371646041c06a881903c3154c34d85a50405035602d803516460ff411b810714321a64629864903c2138406a41e194321a64629869b0aca016c704822103760782110c41510b5035611080d51035088612483bd0441092641981bb103d088611081bb106a20dc5168832844320844138a2d103d055e02d80350f56055c106c5c50aa61a6c40c82039c1206462b488cc82af153c02d80350f56159450c85a10d36382410680d10edd03560dd883080b7016c03f84bf09c2080a063c2b119b61b1412482971a120ce202dc0d500b6109c2968c8f018e098c26d856702ae064206ac05b1b5238c413184db018e016c110842709b6159c4af8553157a370c34d829b06de1a143078a0506360352110c56716721d94407419191ae35b459c40c7818e03d6583876a818f016c131815710ce35b426d856708f6154c55e895f0d460a6c2d285d906de0c5c54b88c911821b1406383ad0b6a1c9437a847701b2321c32680f480b7098c2b384db00b60642108c3b70ec5016e110826309b6159c0ab8e31042222cc02d85a112bd08461318e310836136c108422188fa098c26d856703230edc4bc82210322217223ecb070ed6098c0ab84650ace22cc6b6886710fa076439488c088eb108471a815888c310841958d230a1210144bb81330d65098e0e9826286eb109c1b7832b09563b1414d802708c21212131c263033e055c71884e31032137c3808da912be169425584e10536383c472426382ae098c0cf83b709c6235c45983c50aae1a6c1ba88190aea38221bac8d7078a1e02131c19f160e1e7a122c23518ba1b120abc1d302ad063e158839682af09141ba815704c611ec23e818f08ea189e55b827082af0dd4122815704c736a43138a190d36159429283b70be9) (ReplayFast.packedGroup 6 0x4b4224401b8006015c5cc833117e62e8400d8bd5015e2fe4048800317422fec009803f16923a242d785c90195006e02b8b990112006c5fe840302661a5467380150052030404886c10d6e28fa00dc05717322fe4037803f17f611441a3808900062e84009833117e600ec1bd82f500fa0d6c31c8d210c4218c444f829f05460f645fa828100b60d3c00d895d170901f65fc8bfb00ae2e6418d806f06622fcc17a8003174200ec6938451068e03ec0098095012601f40de8cf7178a2fbc5ee839f029610dc1b581e280af015c046c06f0149015e02b834f00062e840888aab17a9015e03b82df17ea2fec0018ba100262fe4053811117aa01f45e280b300ae2ff4228808c8167004c227808d014b0b2c5fe408d868a002c317407d824e3a9463980bb1db6117a037cbfb00062e845a48033002602345fc404f861216e2021c5a3092500de01b890b006e0a2470a8bf9169202a40018ba10066113c00982df061201ac2d685b7160e172c319804306c20d04051404397f6000c5d0812d17fa22bc0948bc4806f2acc5f9844f17f2116c5fe8347019e25cc5a440119d121ef425f40038006358c5e240038006013c06f8bf48007000c5f9806f17f6004416f82fd00850046001806f00222b24565803717fa04b422c8bf90e762d240528b991a1207240038e4d058a007201bc07d17aa01bc5fd8011089e004c1cf8acd0baa321431b85b307ae0de401b8013117a39345cc407d800601bc3538a9701a1013e0018bf300de2fec008844f00260b8c027837908460e3c05c8d63178a0e84766864f19fa172c0058ea701622ff42488bf6809f013c5cc807d01662f1203ec06f17f6000c5f982e3058e0e8473a8894809f0044675800397f2000c5fa806f17f6004c174807d0c7216c40278bf706622e6445e803680fb000c5fa806f17f60ba41a28011089e1cec5a480a906b5013e0378bfb05d2348403e8ea68007013c00180e51691000e5fc800317320296009806f17f60c0c45e85b70c660294008844f06b60d0c5fb80890b81000e0378bfb00262fe40758b4901520c0c00186390b623b3c67b8bdc81d7013c072c30b18d1000e5fc806f17f6004422780a90606000a06fcac915962552037c011084a01bc06883db071a10d2037c0110e762d242278bf517f2192c1a280a906b601bc31c40d788ae0722067c013019d000e1988002816702cc726400380062fda067ce890b6e18cc344406f9692004c2d888bd00de2e6467b89748023004406840439a622d22008c01317f200445fd80cf01be1d2c06b8bf500860a245fc801117f6033c22886ad17f9010e0728b4917f200445fd80cf01ae2fd45f98a970082004c74485b70c6612fc02140e5819e34c206fc2f506062fcc5a4804f18d1035e0088bfb17f20ba4067807d1129033e00880d700220ac454b80bd084e18a419b40bd9d7e3992046c34708a21bda03ec39d07422ff46b28bc48083114464c8bfc80232fe41bc838d070a2fcc00880378e762d22008c04100262b2456580371d1216bc30f8011053e0a8c5fa8281050a2fdc5ff80891d7e12045ee895509521b52021c5b917ed010617082f917ea047c5a440398826016c0ce401397f2004c01c800f169100e60208b3b00262b2c0948039178a0514075894b174101060208039008604f201cc013001e00e45fa8129178a04b45fe83a71692192c35d80eb174203441ed8894808701040098ac9159604ec0218b4900fa34240488ba1002a03ac0728bc480fb2b2c564804102761122021c4491a4d0106009800f027e04a45e2814500262d240758ba103a6342201cc013001e004c5a4803900822e8403e88ed0d7616e4021407d802601045d08d09008e2d2401c807d025231ec0678245027d01f60098041174234245a4803917e600dc5648acb178a1aec10a8bfd17fe048c02183330892049c0958bd517e201f467b81bd12ea073c06f4043808e05fc19b4041969203ac5e28d6100523c945a480eb178a04a469b80bd15922b2c1a884a48073004c5648acb051200e45d080eb01e22f145fd81290612347c69b84d306a216e45ab8bfd17aa10345fb83f517fe00bc182855d139900e66848335089204a44ce86ba8027010401c8bc500262fcc5a486bb01d626745d040418026243c5f940399ac62e845cc84d30959004e00982df05f201dc5a4401397320a6c00980390b82029c02081b313320232020c1d5008209f45648acb1376161c22e8dd28083075413e8ac916922b2c09f8ee902522f5435d811117420e2c2c3403981120ce2009cb99061e004c00a804300822f745d08bff090201dc01c85c1050617fc5fa8621061a0a8c1bd8bfa8bff029c31c835b0222113c7748bd4850700e414182a10c3a26ec67e8bfd028e0e9c2e1cd61178917061a389bb17f914160078b98895b04445ea40bd817a358224dceb917ed124634a8bd488c337fc5e64431805e1ae212ac25511250fa656884ac80ab1094568845b12c601520b5c51502d6081464f82b318d215c42b78da30a09086e21680fd043506d611e81b4860f338c02d88fa85f70c1c17d43af85ba21d210bc3b5075e1c6a0c1c52508c105de2728aab0b1504963cc8ed3102d043e42788de821b0fa44264025803200942b9856d18d2043408780091a662052087c5710ade0064014802b192a26e4320410d8032))) (q (q (ReplayFast.packedGroup 6 0x2e605a852b1ba611644dd8089023a24042c381c303a9002667d800906a63b6205ac0b509261454546845d0a1e14ac4808e6f016a2a3429584930a2a11744808d4b01720302067c087046d032e29b853d143502d66ac80b481832b4409e83c309e902d62d580b5092603046a5850f017214ac0ea84b7027a293c0a4812d04be0882060c0c1121e09f403284f0818309f424a851509e102fe110813c817302e42718272817310942b7852b1202075205ac45d08b2374a059c8e30fce0b243e74087810e02e405a862d016626ec210872c817706c438e40b988421c9c4a481050d65021e05a832b010e26ec31640b58166108436840b3846610842b8807b0b0d02c637a8e490c1d02be29c842f0a4e1b3a056c3db153203a2055c0c910ad02a64f18890814f1d7c3b440a5833e01fc55e40938a660af439b83b90636166a048cced0aae08e44f886a280c3011c6d74055898e015403f8723006e1c6c0308094806f00dc389806b87c22aca030c4db0ace149420c80a480ab0184049806100aa1c3426d852500da1c9429d8ec10d9d018602a841901221c6a02ac5850b06131c0308723014e092420c841507521c6c38c806b099e0dbc52782350e261c5c253829b152e01540f340a780c21c8c26d8271012b01b4392406189b6159c263852500c2025438d806d0e4a02962fa86bd1c7a1c5a04ac4c700c2024e26d84650ace36dc52681a080c3151c2c1857f08f6092420c84150e361c641ae83dd06de018454a811b0e4a024c0ef406b8122131c12484cf082a1c6404a87170e26136c11b82bf0e4a024c29c806b0e3d02462638249082a1c6404a87110e2e1c3402d85410e460184392823f012102560cf85850b0608d465387070e1e06640d8874e8127067c20c871b0e22024c0488239047e08f4386870f0a9a08cc383824900ae1c8c54a83dd016a046a049c5390e2d02462c2858f0b3e1af203ec19f0e3a01b4392853700fa19ec5348716811b0624000407d8cde167c58c84270e2901d60bc800080db01b403a807d0e4501b603681070e46311c036c70d0d92139c38f856d03a61bfc0c481790002083c13c806f1ad601b434b871d00920f9203ec6c909ce1c7c298854b005e138c0cf84670aa61a6c35286850c3201f40e982530e0e272c26e825709160664387407d84de1c4203ac0750e3634b46b58711075a01f412e8dcd0852021630b8cc480fb1b244e540758d9201c61e189ca80df14a421281e500de1c942b685431a721ce4737406f83ca01bc2b9850d0e1e377c2ae824300ee353c1a5406f8e2e1504294842500262404388406d8e1a1c7c23d81890dfe06c40b78da480d706c41944057833e37e437f4053847208fc11e870d05ba1c3a027c469193e25bc5354041849a006c24582390e1e065c1bb403f8a9e138403f8213006a153438884e70e4a286434c8c53049a006c11c87d50e1d00ee3bd8c9f1c9e0a542ba403789821bfa019c433133d00a60c48be0803708f419240118a8a352c008864c802708fc70d40119966352c62c846905760c2417884ae801b139c0c440038f1a05944054001802600a45a4800d05be000c5d0803317f202a403585b70c66000424d400d97f200045fb800d17e60a140018ba100522d24019801301520be474480111a6a16b42d7844f08f6186c00d803d063e271c5fe400d95ce0032014c00d121600a45fd8bf9001a00045fb80031742004c5f9803b050a0bd41bd829f0c6a187431183ef0c3618940bd84c717fe01fc1ec844f008100a64b9800d800e04a409f800d000e04a45648acb1a6e0d440018b6917f604a40008ba1027a34dc269858b19822f5478988fb0eaa03f41c3400d800e04a40008bf700062e840098d6109a6005405f8215027e2f545fe840d061e0fd4325874907b60fc2003cbf5178a001c1d383a117fa08545fd4007806e2f140008bf717ea014c753804f0b9a003433583ef000e2ff41fa8bd5024e0b7c37e810a800f2fd40008bf7050e0d245e28053059e013c2e6800d05a2131c33583ef09323a9c01b812d000e015c036803f17aa042c5128015005208c423c403f80062e840888b99007e074c048406d86b2165c27a4057825a050422d8bf905d22fea027cbf5178a000c5d080ad0026013a029c003174202b4009862b190a013e5ce80b102422ff45ea8bf1010a1ada01bcb490c96000c5d0803300022fdc5fa834900262fe40548aae8037187c006831f05420fbc23d803d0889002e5628444800300045f9808900262fe40058b4900a602a474485ad0286006c01b8bf5069e0a445ff8075178a028c1658aab023204ac5fe8bd501b62fc41a3868d039e090426b80ff07de0cb201bc01300022fcc0058b491d1216dc31980a900020d345f9401b80062e8405580ad0b85002e2828003174212b400d84d3178a01b45fe8003174202b40008bf300262fe40058bf5069e2aaa005c2e1068a2e741d385d51abe1ad2000c01b00062e8400983311732013c5fa8bf9014e04445ea80731692192c00085ad09a62f14005806d17f9006e03880571732023400d8bfd17f6000c5d0801306622fe45f982f508a20dec03783d7073e00dc6398bc480df000c5d0864f0b9622bc037407180ae2e6400d8bfd17f6000c5d08bf5073a0cc45fc8bf3028e3bc43b6406f80e22f1200dc0571732006c1998ac91596) (ReplayFast.packedGroup 6 0x5e40408036803f01f403788d100da226446784b300223c7c27183b7116e2afc1648c39003e28aa03ec06f11a201b444c88cf0966118c40784df0022138c46b85651df617ba036c05d11aa004427188d70aca01bc468880f0f2201f403683b7012a233c77d84df097901f600881350f2201bc468885d02f2233c77d816f096a00a2037c4e10023067c02e88d500de234403e88730172029c2928011119d02e6407819900ba23542a2855d09ba081c44380b9119e352c2738163036a235a05cc80f19d21482053c06f11a21e4402e88d510ba029c45485d1116e004444c8037119e3bec0b78067098203645a380e31785029e03e887315e221740cf806f11a2203c02e88d50ace22dc1b285410022233c23286570d0e2c9a03ec06f11a201f44678c590536017446a846901721b846a585730b7e0eb42a2880f033e13742b38529135625b466b89af06ae0d8c1db8a8b115101f603788d1101e021c6e184e711ae067c2b3805d11aa01f40fb8887014b3824723407d806e021c46185bf075a15142ae885d041236a445483670c7a19243fa88b680df12640cf880f0f22029444c84bb00de01f44398199014e0abc16c88b7059230240af81ae814f067c233880f09ba0edc45485270a3901f602e88d50f22226425d819f0932203c043807d040a370c46b82d90a6e029c4548527145611d2053c427057a111451585bb05a501be3c880a5113212ec0cf88cf1df601bc6dd80e910e502963c8819f00ba235404a88cf1df612d46dd85e7076d0256370804881030b7c25d806703f62d2a03ec4eb09fe226424c820505ae02542a1807d1b9e095c223407d8f22126442e818900f901be407819908f61e4477d84b50e9d017640780a511a2020446784df00ba067c0378567096214c4070408181020176271805c8103017405288d10a62203c0cf807f0ace1374040895f081e370c0678e8a81030294468819f08ce01fc295805d0a62203c24780df1132036c2a8869b0d42029c32f808110ba1e440b988b681bf01fc0cf805d014a2344298880f091e037c053869b1b32154206fc8990a56017405288d10a9e02046d4885d0f22335c36f89f9116e0f8c16c81791805029e34281f108ce13742b385310a4621cc06f8af10332087434884cd01f603f41b1831b12ee230a02ec8d70aca02944688531101e029c46784b109be01744af829b076e370c04384ab00dd029e46b8565014a2344298880f014e1cdc379819f01ca1374070c0e912bd029627380a50f22203c46788d70a5e37e43ca40a589ce029c62c406f80fe203c0cf84dd0ace01bc1db8dc3119e067c232880f10e6066426e841f06de03ac34384cd063603841ca88b7053614cc05240eb80fe067c34e865119020a6c6a38a9681cb01fc407819f10e6066446b80e50a5e0edc6e180eb119e06e42a980e11cba1a6a075c80f01ca0edc6e1836f11ae01fc0cf84dd014e1b4c77280e1075a0c6c633869b0d0a376c62c88d081d3021c6e140a7901e235c2a780a7033e01fc26e82b3057a0edc4fc86d881cb067c26e85d911ad029e14d88d70a5e153c15982bd11320edc45489f9014e296c73d40a78656053445b8151014d037e43981d3101e14c401784e3033e0664233848b0d0e1a74714855081b70eb42a78907154a27e204ac0950ae210843548d6b039a00dc3c883ad09c6067c27388d109d622dc06d889900da13fc45483b7054a233c1b28575096a10e206dc2df0976019c164829316d502562b884210d52150c69c82791cdd01f64f282c9116d01be4af8533116d01b62a3855a80af0acc6cf803a80ab01540958b0b1395015621d841d0b3214442028353161610ec5558815036e3aea029c3df11960f7c1ed88d51be60eb42b48455085622fa01fc0870b3900de036872500fa025401f872301b61c5c02b8539007e1c8c01b842500de1c3469680770e220c743548e1b00aa067c02981d481b71b2402b80c19376364203ec07d0e4600fc38e80090e361c9436b871680fb109c03e871d05860e0c369851508de19e4354407d8bce1c4c03e871b08321c9421385650a4a036c0cf84e10e3e03042598da911b6039438380df09be1aba072c7190a4a1c5c387824701fa137c5588707047a236c38840db8a4a136c02a85e51dc215cc12340c18e26051403ec4270d92002438e803f0e460f7401b85bf0e3e1d9c03e40958e3a002402bc3b70e2a1c6c2c487171d82085c28b40419bbe0a3c268403f8a9e025401f80950a9e010438f84e70e4a074c02b40958a9e030402b80948183025406d81d30181037e581836f062e018475e40d7842608b201fc723008200fc38f4041833e119426d872300b6035c3888dd10d361a643428c5300da1c94020805681af1c8c0cf846509b6016c6e8869b0d0a122c0cb8aa70e1e2c9c0e9870680af1c8c297870700ae1c8c06b87110e0e016c0178a190d3605dc387894f04921e9408040d78e0e1c8c297805701ae036e25884e10e3d035e134872314321a9430c871100b6035c702870e81af00bc50c869b0aca1c1c70480870201030638880530cfd01a6638800f055101162a18ddf08da13b423484f30a86377c69c8cb30a5215b42498c5912de01a40f780451af60a5c06b8c768173388c24940b589ba1762004c0b908ba02d429580c103aa240467b8009067d03060e1816b1625)) (q (ReplayFast.packedGroup 6 0x48c3528619005e138c40388a303a621fc702826d0bc621aa0b3c1670362201a0b3c8a109c604440d98855001227e403e88a308ee313426c889680e3138c0cf807109c6059c0ab81230d360edc0e2416789c6059c0d5c157032306c409b416789c601c407a819100fa0f140b34191802a138c03f807101ea22a4440803b0121059e00a807f00fa0244444410787921afa038cb2300e2041a07ac4e302ce03d407d41678a86152c2a4815711c6082c0d0808c82af005401a40fb81f6152c083c015020d05562318467146903ee1db85431b0603ec2a1854b0a92238c0d08189021700040e9820a81f7150c40b854911c61e6407d8651179a055446e40fb8a86205c271824b033d00560e9801481c3067c26e877d006301fc0cf819112a2200200ac1550029009e2b48eb0802b138c09e80e10b1200c416f800d0ad2148c00a812303a61a6c03e8411156e17d200ac0e1027a139c00a858900620b7c006805b02ce01fc01d855100fa1a6c32c80fb10e900560e9824f0462038427186ed09aa00540858027035500c60e9803d09ce00c402d885f11b206243c98abf0e7a22e207dc5dd117100c607d854f02ae006401e83a918d200c20abc03d09ce260407d854f05ae055c03c83eb0d55055e01e898109ce0b5c2a780fb07d6158207dc66101122a3a070c0e1084206d422180fb0e5a055a07dc2351636272a070c4e301f6108464787790a12140c0708a0081f7108407d808704a6016c0da82b500fe01542038ab7036d03ee2738253010e016c0da805501f6108455b807f0076059c2a8869b0d0a07c415a81b70ca6101410082b904a20c6c3a68849091106de1b783b707f506d62b6852b04fa32da067c5710a56033c65b40eb80ae03aa0c0c5651c8903ae0c080eb036906060da8181028d06d60d881d4826704cc3ab41b1801201ba0d7c17f0f0d068643281790f3106762218dcc8323067c40984dd0322067c2b3807f007623f20c8c009083200420c2c5690de1060600483e482ff10044294155809a00240aa80491cb10556024804d02aa04dc271800913f20f8c0bf820f183505fe03f88a082ab139c09b804d09c6002416f82291cb227e41f182df041e306c608807f016601fc25d88e2826f152c0aa82c102fe097409b8dcc82ff13ac0fc415595da139c0c2404d857a14ac0bf831706de0b0c24b850f009a05520bfc4e309d60a642cd41558ada05520bec1230d3600bc29185f504e20642091c17d005e155c09185310a66286401d84e1142d05f609184e7055904a6451824310d50256094847b007a228c04a86a50c320ff40e9826f10fd04a60c0847b007a228c04a869b025205fc270817c830311ec01e802f1146224c3a2852f1622067c12a84f7112e012c19580870dd208420bfc4230a5a00bc2a788a3100e1b2c527887f13b616a4676417d89be1b1a094c66f025100ce01989a682f72c1c23f89ca82e713ac591847f014504ae1ee8146801b23340b9817b007a232c0be8d2d0d1e139c00688c5116a00dc42d878f0256231a0bec5431bbe05120bdc057112d05ce44b817b02e604f446281d3004620320bdc17f02f605f44628a6509ce231c2988dd10d36138c0cf84db12be103c2cf417f8a9e138c06b803482fb138c03f417b912e05ce09a848e82d7138475f41578882110c0514075926601d43f3401599ce042c00a815682bf28fc0d282391baa1b0a09fc2750289033626e819e8047016c01784df0046059409f837f053600bc09f807d02be033447e85690ad61e3c043878482bf057c3c7856909f61e320afca97075a23f42b38ca3033d008e02d802f09be04fc011415788f21e74115414d88c612d40e540bb8176338c06281650235052e53d8a7d0b0d05261aa85e8828f09fc6374143819200da055c0ab006d05061ee85ce81a720543cb4069846a2b445558069160224545aa4069846a071c1f44025804a280a01dce29001200ec03489cf0b7a063c4de403b80d2273c06982611b320adc1d68aa51d1e00ea069c06901a6050a034c9cf00d20f4c18c89bd031e01a418c89bd07a6034e06989ce80d301a4714411d8466384c70882631b9d01a626d89cf00d205041d6807f04e219c414d8a9d06e204741cb83c0823b13ac196890880d30eb40a383ad00fe153c0348a9900be01540a4406988420eb42a781f50e420154399811d07120acc6cf8068823b159c0a0811c82930eb41b78a9715323b9414d89bd078232c42de41478eb60c6454c89bc828700243954141864e04fe20c807c80933c6c024413d827a140c02a856d18b613ac271827d170504f6212897b139610fc397412b896a1d02094c19f00fe3532082c1051c19048e017855282430ea415e803f04c9047e230826a80cb081c032411d89b6157a08dc0c90f150466274896e822311ac161410595a210940be82668203378c58240ff8e7211ca075c3830da6074c074c9ab1aa5032e29880ca81cb108410640e18842080a06fc28b0e7d02e620f8772814f26b43234095805e2862040c7f1127901f6008806f83a60512036cb8705b9015e02b890680bb08e41bb401f8a6e386a009c23302ad0046008806f11a2017446a84e311ae14dc00f8a430bbe01b44438acf12da356c0098e1b10ba08e40c08547045e0534112406d8022007c521805d11aa01bc69686df10ba01b444c88d10f22) (ReplayFast.packedGroup 6 0xb60278a7e804300841588427066e0ea42708da28043013c0238705011e109c158833d066e15c454c831706de28ec152832307b60774016802116fe084c04b85f900b1011e07082b1092e03fc18b87051946031c2b88061008e337c12c4047809e011c2a584e7016d03fe07f89371cc903fe15884270e0a0cdc007816b06290386024816e819f013c596405986de330c02c8b5512b6042201fc03f1cc90146301803c8063047c01e8009025201c408383b7019e01fc2ab86a10cbe00c42348d0101c223f2021c421001900c6067811f0a9e06c403f8129007a002408380311a9631644d5805100860a6c0b6814f026203fc2ab4131807a021c21087ad1d8a0f8c2dc85608063047c06781b100fe04a4038803d0012041c2918e370aa21a6c350865f00fa067c09881d1006104c60e8877c81c306c407040ff8d3618fc34e81070a46003458688a902a60612067c11f03621384027811f0de611ac2b78129007a00240838cd9019e010c06b80fe819f01c471b86f3053600240678cb9001a1a6c34c863f18a601c458688a91dbe22ca094c04f023e0abc094838315f626ac098851b0a2a143c36a86d282630b0c08f41298362047e02d80b5816a03de04a885e81e71a6c073c00d0a46009a066c04f194d02d601e804f00b6217c05a801511be1e4c2618425194e2c5443a40b5802a237c3c984c3143201f41e786a30cd22c5443a80871512003202cc1390262101a020c29d0079003601b8041016a00342c4803d019a063c45383cd01cd010605a803d019a232c02c8040816b02d446583d501cf016444284c51b4d036603b8b32816b033445a80d907ba229c58286470bb602d407b40d981b2151c65940d9916a0efc066885b01b203cc1ee80e7001216fc46288c709662f4a079c8a707e203cc58240f7914e0fc41e580f8819b01640a240a1809e380a02cc1d3019a016405088cb02461a6c337807d01ee067c00484e10ba503de05088cb002a23340e9880d019a01f42978009118a37e43c740d5809e3802066c44f00b202844658015005e28ac32d8036814334b402cc0a11196016c46281d3101a216c06688a7001201f400a88cd0aca14d402480d50a3213740cf83c50aa21a8432f869b0c7e370c3c784e1118e05e407b805902c6064a07bc29b09fa0df206bc6f3065e2cd206ac03d09861e3a066c015119a36a43668871118e056c3c740a1828e0eb4050803d019a0f7442d8037114e22d41f88b0501b2191c3c785db0c15033645a80cd02f62332066c0a1007a051c1d6807d10b600dc1dd80d90cce175c07b80b580ce1e3a050c2df01420032053c165032902860a383df07c2229c03e851f1169027626380b480f7153c03d84e301ad01ee2c4809500b601ec01a409583ca016c44481e5006a138c0f2805b11be08fc29a8e1a80f7138c4a2404f8a52356403d8afd005e013a03dc5290a5614b403d816f024a034447d8a7480cb0284359404f8b0214ac2c185290a5a0344183814a808b08f4632403d812a019401e889d013a228c2da84f30b7e0114027409d912a025401e889d00ca02745f58892813b019421280cd10fe027442a8037014e2c12066c09d10aa162404a8def025221ac01b86930c0e17f204ec09d10fe34b404a409d912a02744498101006d027601e889d012a2fac032c0cd00fa00dc44a805d8776198c6298e3c807b03540e9805d007a067a02ec09501d6226c0328789096a19ec02e895110a9019604a80eb1136149401e8065013a1f342fa405d819a14dc01e80d500ca0254075889b0b8a118c0cf84db0a3a047c3ae819700b9047e2d4875c807b00f4066410584721d7201ec03d01aa074c43f403d8f12225413480d5007a10cc0a2804b112d00f6134853701aa00f442a810510d616a465e8cba820b076c0af403d812a03ac2e2889b04d2035401e81e502f208fc06d81e910d6075c00940d5812a03ac032809d11361e240a6880680cb0194066c8a3007b0254075803c80cb0354066840f012a201c42a81051b6216ec03241058b1202544e1841b020a224a06ac11f019a0354435411f812a03ac2bb889b112a1e2406dc4630486076429b8179096a0db40f485fd0c02255c32f83a30941035620780950a52293c043860c819b103c04a80eb11361e240668def0dce21fa066c0cd0f120254075889b01aa09a42d4811e81ab215404a887f1386106c1ae8892819b1e2404a860901d6226a04ac8a1019a035444d809500b5035600480cd9386228406a80db0a4602740b381230d3603342fa41679142035403f809d10aa14d44af80cd819a201a06dc0db0362226a06dc0d51142148c04e847b00b600f409186990d3a314c4e185eb09b6274c4f08e3d1129035606a889b1142016c06a889b1142036c04a816700fa228409186a30cd229e444a41679386059c45040db81aa228406d83ed005e22542998da081b7228406a889b012a036c0db81b50b6906de20783b70a5a17ca0dac8a101aa226c04a807d1142225421787fa81b7228406a80db100d059e04a889a81b7226c04a802281ab22840b381b50012138c0d981230d32314c34d86590c7e11ac45189c3036e035402c8a6f01b60a6c449837d161a0d8c5398896836f002403e84e31146048c34c8c53010e3b7c44b40d5801201f427188a302a221ac18d832b01aa225a0dac8a102ce)))) (q (q (ReplayFast.packedGroup 6 0x3dc011802d11b2005c018885f000e025403888ab11be056c43a80a1010e00cc0084017805a008c01788b9002e001c03888ab11be106c6ca83b30aca1dc447e4017804600b445c81230d32192400d88d902de00bc00a854f007a0ef416484e311be28b400b800d0a0e0cac61b8a8f07d5005e01e83bd145a0034195808719461e9400b81a8805b00545218009002203cc00a801b005e138c4c886a50c321a64629802d010e05dc0068edf037500b6017801509c6006c00489910d32314c34d865900220544195800d005a00540a8832b025100be00d80f7004600bc25c80f311b100ce09c800c8037138400ac049002a00ec0194015801a01ec024803b003600540234049809201ee03d801b03a603ca024c07b0036074c091869b0d4600ec1db80150a46067c03f809d101201f4024803d08a6202a03fc19f1a021b6c40c407b828a00ee004801a806b001c01840338036001c1b781ff1dc9006e01a801b002a008c01d811f006601ec00688df016e2d5203dc1230d3a008c37d8523082a01ec08685ea80f701fc011827101fe11c2019c01b002a01fc03d800d082a189c019407b806e005400d803b006600d41b78d3f023e048c350865f084e00f403f80f70046019c40888b9033e181446c854d010e020443a85bb03322d3201dc007006b006c00a803b156e048c34d80230df600d201dc015003601fc01d8023031a154434d86fb156e00d676a88aa8037006c00a80338046237a00dc01b03a600d200dc07b003600cc0348090816f10a405b409180fe153c37187428067006c11a809100f6153c0198b23038e31dc1918aab014610f410981f30eb100ce006803b046a01fc003802319c613dc01b888112d629844f3401b83a601ec027800d012201fc50c869918a61a6c32c80150046039400d82ab01fa220c01983f881cb008c70c89708123035403dc07d00f60244006857100fe039411a8421001d039650c86a50c321a8c334802301ca1dd44b840e5883229e2048c07f09b2286203dc07f14321a646298130802b055c00a83c31646272a00ac1ab004600540388a29140e001c273803d0aaa289a00ac1ab00e200ec0ab81230d36196400a807f004601ec04886f912b2265c2ee800d01ca17e40ce80a28123152c04840f781ee052c0a68107026e055a0a6c4e3020d0426006842d14be0f3c084414b836203da09cc3c514ae1a8c3348a888263021c094cedf001904262358b1d0079041e3cd81070dae1e32083c07d001203de011879281e7012401840e788d62c7401840a98466076c04381a51b7e29b202dc33b03820cda013cf1709ca01b2011c0e7028a009c2b780230042071c011802700b6138c07384e1055a012c07985790246109419d831b001a1a9430c80f704de02a207bc69918a61a6c32c858d07ee2302073c1d30045009e01181d3028a039c02d819f09b6009a073c05b005e048c34d866f033e320414d8023046a05140e38c70805b21f42ee88c080470424073802d00b600bc00a810709be008c0cf827101ee04a408dc415001903de3d580f6820f039c0cf84e100b6042408d880902520034003803d020e048c34c8649102607840014129805e1e9208dc05b020e04242b281230d363b5424185a71015041e08d847b00b6048c34d866f005e2024094829b09c2328c409800d15461dc4083412980b6048c34d866f005e0c8423184e11025046e084805b024600bc3d2800d01fe202a084c02d002a2064016805b01ce00bc091869b09be19bc00a847b021e067c55184e111c9039e016805b02461a6c337802f002a11ec6a6810f0a5e016c01781230d36119426d85670d0a2ce41d5807c807f1014006402d80b6048c3528619005a113c01180e7046e042408d8427007e201470288188237042407382370bc2016c091802d089e008c07384190d4619a44178a7910510426016844f0046039c401802d089e008c038881900b600b4227802302461a9430c8e05100900b6073847b00fa08dc2128109005a2ada084c0e7046e016c013c1230d36148c027802681e703cc09140e788f601ec07341078c7e26fc58440e7810e039c00640ff8d32314c70c40e781ce016c091869918a6206470c880a81cf021c02d81230d36137c0734027804e003207bc5a102f9038601e82d90d5503761f08146818f0ec401e40c181922c141da8dea817b021c00640b987a22a2205bc07f0e85015e2128056816320643cd88670c122392056cb3f07ea2d72049c11b0dfd023e0608007076d015602a800c809f013c3454081809e057203ac04f01b90186027873880af013c6464039809e24e2010c04f18b50076027828c801f013c2c340078bce015c0108007001e0054049400f8042087c003805b031a003c1898261001a0ac421380391972018434d4007806e008415880b1043e0074007800d1cca0c6c04784e7017a238c1078189000e01d413b8080811f023c13b88be812f01f443d85dd117d024e02d80f6811f21cc49e8a0d033628ba01fc04f1d09007600782b1007e382c1ed81ad015a1b1463881a306e60072030c659066e0c6c1fb88b8807f0ea4271803e801f003c2738a9907b60ac404383750171003e1b782b1062e109c382800f062a3afc030840a80b307b45da404782461a64629807d01263b7c46040218562109c0238705001e008415483db00dd) (q (ReplayFast.packedGroup 6 0x74c072816f01ce03cc014401983a605bc07280e7003205dc01181610dd62fa404180488033074c048816f01ca039c00080cb002200dc0158019004605846348b4700ce02cc243402b83a605bc0728023006e058416c8be90166019c03b8b468047001c007c0d1010e008c016802b00020f9c0fa8a8504f605d40078bbf005e010a016c0090046074c015816f01ca015c0688a7704f60082015c0050046074c0248001005a00cc6c1802b02de002407b807c80670004016804b00fa00cc015804f0091012e00080090096008c02b80d1173d008e0008023076e360c01580fc804700cc011802b00aa00140248365064e2a2a011c0471b0600ac011807d000200b42b280cc80470134002829b1b0600ac00480110046006c02a8c710af6022c2fd8c4e806300c405180bd16a500c60188b58821701b45314109808601ec19b410797b631041fa8c3a82072cc45de80a3176503fe5b683f516e503f6016807d009203de0fa83c680c32eac0308ba519b22e9c05e8ba880c302645d4405780c203dc07e805700c2002404380bb02de03fc2c285bb04f2396c5f28b450a1602dc5f140ff804203f603080f70012018403b80fb8126338c04d831c81ef037404340618256074c0048423000e1b442dc80f7000e04ac0e98009084616ec072816f07e6018207bc1d30b7603940b78be3168a02dc5f240f596f20c045a140e1899602f42b1403f80e200fa025c04b01c9037e00a8071072101fe0958140806302dc60b402f80fe00bc215803080ab15942b480550059034e069804d004600140008009005a00442b280a481a7034c2b280d7800200b2069c07d005603367808e46807b0b8401e40bd85d600f205cc2e7007902de176803c816b0be401e40af860a00f2051c2f300790286177803c80cf019c01e409d897600f204dc4c10079026617b803c812f0b9401e409585fe00f2044c3cb007902161df803c81070b2401e408187de1132006c409001901ee195800c80e3107c006406d883a0032034c5710019019604d806480bf3c5c03640538bee07aa027c417015d0136000804b81fa074c023802d007606c46d6856500560014022402b8056074c01184df0022013c000802d08ee035c066804c80570004016804f008e012c01184df0022002409a807d0056017c042404b800200b40278053009603540264053808e03f403e8001005a00ec2c88048809f067c26e84db004606c4008404d801a01340e9802309be1374008819f001201f404b8135007a196433280b9006d01362bc803b008e08f456b8048805710bc0244005882a003405a804f00560134002805300d208da029c02b06de02d44648b010276028a002c4e1016a04f4026802b01ce02d420785790196014c008811b005a039c0388429000e00f4259858d0d7a19bc2cf8005180d01c61b78007007a12cc4468b5514ce0c6c4b1819f0446079a029c0090169013620a80bc8057106c01940058476067a000c00500020644015403591020294404402b89c600ac00280010a9604f427581d3013100ae01a80110056139c09e819f01ca01ec6dd801101ce12d400d4035800a000469681d480570014000854b09d6034c0418089167900160028a63006a13ac051825b0056107c22180fe8057001401a84eb0146047412d84e3036208cc0e984e7005603d40c180f701be08240eb81330aba08ac0cf8197013900ae5be800589c604f408180fb0a8601346d68091000a00ac02983ea805704f408180fb09c6164c4914005800a139c27580a0800b040c2a1807109d6253405b81030b2a0014271813d01f601342a180910022067c28984e70e06089c0158197163e1a1c32880810536039404a408186220382002c13d020603ec289851109c6139c5718081152e0e4c2c28005025d026604c80d282070754271824f0dda3874787813281ef037c72589ca81bf166412d89ca816f08c40ea40a18d3e0bec01e409d801a15a4073801101ee037c0508d85163d0206288838f01f500d60d88233163500060bd84e70312139c01a81d3000100d627184e701ce067c04e8467006a00ec01180b70a7e076426e80811b0600cc24586870cae0d9402440818046006c27380e701e6001c0268161010205bc014400181ce082c079800081ff03d42cc40fd81aa01ba013c117004e040a00bc007002d004600888dc812f004404b40f780220552079c0110341014e00880528167004405940e78022238a072c011024902de0088a1e816b00442e340a18022197204ec0110e61025600882cc812300444254087802223ea040c0111da501fe0088df480f700446f9407180221bba024c011117d011e008888e8077004443d403580222192019c011116100c60088a1a805f0044517402d802223aa011c011102d006e0088798802f00443ed401586de0032008c02d002a004400b801b0046237c37281230d4a186445c802f001a05640e988751c0a2222017c1230d3619640118415086610c41fc823901fa0eba016c1b10021006e2718014802f004400d801501ee008c01a8071002e00b446c86e510be237c0ac815b10e900b60738014802f004400a856f001a005c004807d003600542b78011001a005c0c3803500e203dc2a7802d10ce23940bc810a805b042400a4017804602d442f8007012a01c4455805711be04e403e40118036) (ReplayFast.packedGroup 6 0x1040268031010a01fc289806b0026036c02e400b807601b40cf806f0036026c0398041190219d4322803d0066002c00e8070806700ec03983ad083634a4026401d807601b4037809b00e60104640866d0c76119429b801d0939006e01e801b006300ec039808100fa147c026402f8076106c3c54029818e00a2016c79b13d601ba00cc03b00320312003c00708360092014c083186d008e5b58d3117710076041804c802b01341b4836500e601e406f80150dea007461b839b17a100761d2839917a5005e03a801680370214008c07f00550036023800b00220464005807b011e00442dc807708ba116c014800d024e030c047809103b600e470a4011802e01ec047800b004601dc00880d10012006c0488059005a0a6c00e845d012600646718031018a016c18d84e1152231aa016c055005a02f40578b2e805b2cdc05b8bb88057014400b4019808e04f40158009003200943cd8565083600b200cc017036600240b7809f008e023c01b802b00320344033802f02ca22ac0448df104dd00be03b8b28805b09bc3098e090f2500ae01b80730032034400b809f00a201bc015802d000a019c03b8b36805b023c027402b80fa013428f80010079006602580370056138463584dd0ace024c0d9802d003200240458ce30176019c0188e5507fd00ae3f9809300121b9c6714019876e3792008c0110055005e0248018801b005c0064019808e00bc01f8063003202ac3f9808d02f2024a00cc03f010201dc01f806301a200cc5d1813d0102025416d8018806700fc03180d1010204f40518060803300cc00c40a3935202ac11f804b828601ca01ac4290866012a016c527004900ae01a802d005500d65af8c2b01463072001c003006902a6001817e8143000c0d7409f80060a3a04cc00311cd025e001857c8027000c0094095800636ca002ce6d0009024600280031cdd023e6ef8004811739a400240878006027a042ccb3000902061f0800480ff151c002407b8a8a001203cc3df000901ce001888080e3000c445406f80061e1a036c003111101ae001885280d3000c402406387ba001202ec00310d1015e27c885e80ab001402a806b008d01565de80551766040c0508097177601cc5d8405595ce2ec404a8077166101460018208809f000c002809b01d62222026c0031105012e036845e8033006401b40478006051200cc005008e2d4c68d8018808f011c024cd1b0009011e00280030e76038c03b8ba9179203b460a83e1028900660018063028a006416a8218803300144ca8005182a11f400c8ba90dea2f24077873b16a5006607880ed16a6038c5e44015800a01c400a838f054e16fc0a48ebf003100fe6378004807b000c448403b8006008c0a24007800e008e03f8004800f01f4003805d006d001e002800301d601f420c8589084e159444188b9014a14944058a6310de3814022823d0c26184426d821b18a6067c0038023001e395a012c8a50076009401e88a9000622042518856807b00044594025800a05cc459803b10ae00ec45280250a4a1e2c01e88ad0c12036c40480d510d900f600185a500090096012800480771e2c002803d115203ac01f88ab000a05cc4598003110200ec45285650a7210cc0528809021639ac436403f8006001401e88a91cda05cc4528881007e011c4d4899b0a7239aa023c00502e622cc0018881006e21b40428067008703e430a8e04807f001407588ab007a22a401f804308b60014736809b01d611745318ef902de2fb2021c005000616fc0b980be807f0014736809b01d6035477c816f17da04b4002800315a205cc040807b0ea500f6001844f028900ee0028025000a00dc3c586dd01a2103c047809b00ce16ec002800315a21054034840f0d522cdc0ea81150226071c5558b96804f000c0548171004d003e29b85391175000e002800301d6001401b800f117222ac0608d2d10bd009607588aa8043026c5564003800a000c007814701a20f9402b84250b76009401082791cb62ea42858032800700140008525028e0eb400780dd03a634b41db807d006e034400188a51166112c404400388f605bc064803b000609fc5cf403b8a3e03044334033965602dc5d34031800a026c0758ce2804b001400780d101d6003c07d835e801f00140a383df001e081c095813f191609ec01285e4805f396c002400f800a00bc0a383df00f2396c66c800e805f00140a383df00ee00140a383df005e1564028402f800a157413d8005028e0f7c0148696805b025404b8b66802300440578099017a2d6a008c01116ca00f45b5402b986602e45ba4029863a132404c85628037038418e4017802e006c014802b012a03fc5a0402b98460fd45eb4029815e0264056401b803602bc04c8b6280372dcc04a8c28802f03d40d380b5020d004605a80b71841003e0188b510062304c0578c0e801716fc002400981d60016005800900de001402380110016003c15e810900e201a40028121019d0046008800b001e0444090401181ae00ec024823d1205002e0088525000a034c023400789de002a002c017001e074c366800709c200140cf801101ca006c04d8dba8017109c00a807b0016008e03d8018802f074c00b80e90045005e00b8009001e07f40b44023802e1b4c0074019802a00fa00bc01101ce003c1bc8019096a005c0b040198032))) (q (q (ReplayFast.packedGroup 4 0x22b40208089001611ec338819f004e1fcc0218876801f00ec001802b006e019c005809b001e004411c823d004a00ec01b8041011219c40cf82dd133635da008c01f0015003e29b800b1cd600ec2078a63037d000e015803b00221594007800b000a0edc03e8003014a147c4054011807611ec007816f001a000408788190162239426f800508c612d41db8ac30bdd003e00780811565003e01b803b00fa0edc0068525001600ac008801b0aca003c00e819f09b6011400a886f04660414029401d801e01f401d802500ca002c02f8e6b0a3e21ba00dc03b0016000445981011181005629281808027019c01b400b8076026400580690026002403684df002a022c1db807d000200f40c0804c802b01bc009800900da002c034807108c612d45e6866d18a618ec000803d009a003c71e849f00fa00140544013802600240364013807601bc02780730082002c03484df012e123433b85f1006e019c0ca400b8002002401e806f00da002c27080710a6e006c009803b00de01b42708071096a118c03980150066190c32a865f0642127c0c5803701a201dc0648b36802b00ec039804d157e00a2009c03b00de01b400584e100e212d4231803d0a6e159404c8031010a01fc289806b01420054009850103b2017200dc03b09c201c401e809900e6) (ReplayFast.packedGroup 3 0x1f409e8499000e000c00580110012237c002808f10be015c288850d1ba608fc00b80871801004601d80070006002401b806719c6034406c400f8076000c00488ab0002237c28f88b8800f00ec0018009115600dc1da88b8800700ec000800d0006026c00388b311ca0104231800f006e022400886430caa12142bc89a91aed004601d8001070222ca007c0030025001e01d80030136003401b8067000e004440488ad001e2f32008c007000600dc033809b001a010404480111026118c00a84850af200646bb4015806e19d432283808023026c010800f8bda029a003c003005600dc033809b001a003c003803b006e)) (q (ReplayFast.packedGroup 2 0x1c0178d290c7a314c06a802d0b1d001e01d80030f161e341b280010f360014063856500121e4c020877d09be106c54540058006002c000879b0f1a011c04080050f0600d468c4003800e000c004800d11b1001e0018499001e01f40038081013a00dc00480671172020c01d8009157e338c0114007801e) (ReplayFast.packedGroup 0 0x760004004800500061e2c3c9879b0082011c3c680c70a72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24674 : (runProg 6 (evenMask 217) (s24674,get4 s24674 0) p24674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h76 h78 h80 h84 h90 h102 h104 h107 h116 h119 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u38 := (R u102 Z1924 102)
  have u55 := (R u119 Z2825 119)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u72 := (R u88 (R u80 (R u71 Z368 71) 80) 88)
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u24 := (R u88 Z1182 88)
  have good : Claims4 f s24674 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5193 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1391,(R Z5791 u107 107),Z1391,Z1391⟩,⟨Z2334,Z7601,Z2334,Z2334⟩,Z3577⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5342 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1659,Z6148,Z1659,Z1659⟩,Z2576,Z3799⟩,⟨⟨Z637,Z5430,Z637,Z637⟩,⟨Z1835,Z6576,Z1835,Z1835⟩,(R u57 Z2948 57),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨Z958,Z5573,Z958,Z958⟩,⟨Z2162,Z6888,Z2162,Z2162⟩,(R u126 Z3205 126),(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5214,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1481,Z5827,Z1481,Z1481⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7801 u116 116),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3635⟩,⟨⟨(R u71 Z331 71),(R (R Z5361 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1735 u38 38),Z6244,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2637,Z3862⟩,⟨⟨(R u7 Z722 7),Z5453,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1894 u38 38),(R (R Z6684 u104 104) u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u121 Z2964 121),(R (R (R Z4795 u26 26) u76 76) u90 90)⟩,⟨⟨Z1049,Z5631,Z1049,Z1049⟩,⟨Z2198,(R Z7097 u28 28),Z2198,Z2198⟩,Z3326,(R Z5090 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5254,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1564,Z5968,Z1564,Z1564⟩,⟨Z2441,(R (R Z7846 u104 104) u116 116),Z2441,Z2441⟩,Z3710⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u102 Z1757 102),Z6392,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2682,Z3885⟩,⟨⟨(R u80 (R (R Z808 u72 72) u78 78) 80),Z5494,(R u80 (R (R Z808 u72 72) u78 78) 80),(R u80 (R (R Z808 u72 72) u78 78) 80)⟩,⟨Z1977,(R Z6774 u104 104),Z1977,Z1977⟩,(R u57 Z3034 57),(R Z4834 u76 76)⟩,⟨⟨Z1110,(R Z5674 u107 107),Z1110,Z1110⟩,⟨Z2252,Z7203,Z2252,Z2252⟩,Z3384,(R Z5122 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5322 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1601 u87 87),Z6030,(R Z1601 u87 87),(R Z1601 u87 87)⟩,Z2507,Z3757⟩,⟨⟨Z531,(R (R Z5408 u26 26) u90 90),Z531,Z531⟩,⟨Z1819,Z6472,Z1819,Z1819⟩,(R u120 (R u119 Z2852 119) 120),(R (R Z4288 u26 26) u90 90)⟩,⟨⟨Z859,(R Z5523 u107 107),Z859,Z859⟩,⟨(R Z2055 u56 56),Z6859,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z3123 u116 116) u128 128),(R (R Z4869 u76 76) u107 107)⟩,⟨⟨(R u121 Z1279 121),Z5704,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2285,(R Z7499 u116 116),Z2285,Z2285⟩,Z3451,(R (R Z5158 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5198 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5797 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2345,(R Z7671 u116 116),Z2345,Z2345⟩,Z3593⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5346 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z1689 65),Z6180,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2584,Z3806⟩,⟨⟨(R Z646 u78 78),Z5435,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1846,(R Z6596 u116 116),Z1846,Z1846⟩,(R u121 Z2952 121),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5583,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2173,Z6893,Z2173,Z2173⟩,Z3211,(R (R (R Z5076 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5226 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1496,Z5839,Z1496,Z1496⟩,⟨Z2401,(R Z7809 u104 104),Z2401,Z2401⟩,Z3645⟩,⟨⟨(R u7 Z341 7),(R (R Z5375 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1741,Z6260,Z1741,Z1741⟩,(R u119 Z2656 119),Z3868⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5472,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u102 Z1903 102),Z6734,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4803 u76 76)⟩,⟨⟨(R Z1070 u87 87),Z5646,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2210,(R (R Z7132 u28 28) u104 104),Z2210,Z2210⟩,Z3339,(R Z5098 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5298,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1578,(R Z5990 u28 28),Z1578,Z1578⟩,(R Z2450 u107 107),Z3716⟩,⟨⟨(R u14 Z453 14),(R (R Z5393 u26 26) u90 90),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1773,(R Z6410 u28 28),Z1773,Z1773⟩,Z2729,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨(R u1 Z814 1),Z5502,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1990 7),(R Z6808 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3055 121),(R Z4841 u76 76)⟩,⟨⟨Z1119,(R Z5679 u107 107),Z1119,Z1119⟩,⟨Z2256,(R (R Z7252 u28 28) u104 104),Z2256,Z2256⟩,Z3413,(R Z5131 u84 84)⟩⟩,⟨⟨⟨Z162,(R (R Z5327 u26 26) u90 90),Z162,Z162⟩,⟨Z1606,Z6056,Z1606,Z1606⟩,(R u121 Z2535 121),Z3762⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5414 u26 26) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1823,(R Z6534 u28 28),Z1823,Z1823⟩,(R u120 (R u119 Z2857 119) 120),(R (R Z4298 u26 26) u90 90)⟩,⟨⟨Z897,(R Z5542 u107 107),Z897,Z897⟩,⟨(R u57 Z2095 57),Z6865,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4875 u76 76) u107 107)⟩,⟨⟨(R Z1363 u28 28),(R Z5756 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7550 u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3501,(R (R Z5164 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5202 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5803 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2351 62),(R Z7750 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3614⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5351 u26 26) u90 90),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u65 Z1698 65),(R Z6196 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2607 u116 116) u118 118),Z3835⟩,⟨⟨(R u14 Z657 14),Z5439,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6632,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u121 Z2956 121),(R (R (R Z4786 u26 26) u76 76) u90 90)⟩,⟨⟨Z986,(R Z5608 u107 107),Z986,Z986⟩,⟨Z2185,Z6897,Z2185,Z2185⟩,(R Z3234 u64 64),(R (R (R Z5081 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5235,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u126 Z1530 126),Z5855,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2412,(R Z7823 u104 104),Z2412,Z2412⟩,Z3661⟩,⟨⟨(R u1 Z398 1),(R (R Z5380 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u102 Z1749 102),Z6284,(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z2668,Z3876⟩,⟨⟨(R u71 Z745 71),(R Z5476 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1957 102),(R Z6743 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u57 Z3020 57),(R Z4807 u76 76)⟩,⟨⟨(R Z1075 u87 87),Z5664,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2244,(R Z7147 u104 104),Z2244,Z2244⟩,Z3353,(R Z5105 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5313 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1585,Z6002,Z1585,Z1585⟩,Z2459,Z3727⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z5398 u26 26) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1791,Z6428,Z1791,Z1791⟩,(R Z2743 u55 55),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u65 Z843 65),Z5511,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2018 71),(R Z6841 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3092 u64 64),(R Z4848 u76 76)⟩,⟨⟨(R u7 Z1146 7),Z5687,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2260,(R Z7276 u116 116),Z2260,Z2260⟩,Z3427,(R (R Z5148 u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z5332 u26 26) u90 90),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u80 Z1635 80),(R Z6084 u104 104),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u121 Z2547 121),Z3778⟩,⟨⟨Z561,Z5421,Z561,Z561⟩,⟨Z1827,(R (R Z6550 u28 28) u104 104),Z1827,Z1827⟩,(R u119 Z2865 119),Z4367⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5553 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),(R Z6874 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4885 u76 76)⟩,⟨⟨Z1373,Z5766,Z1373,Z1373⟩,⟨Z2297,(R Z7588 u28 28),Z2297,Z2297⟩,Z3515,(R Z5176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5207 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1469 u30 30),(R Z5813 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z7763 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3619⟩,⟨⟨(R u71 Z324 71),(R (R Z5356 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1704 65),(R Z6216 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2613,Z3858⟩,⟨⟨Z705,Z5446,Z705,Z705⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6656 u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u121 Z2960 121),(R (R (R Z4791 u26 26) u76 76) u90 90)⟩,⟨⟨Z1032,(R Z5621 u107 107),Z1032,Z1032⟩,⟨Z2191,(R Z6961 u28 28),Z2191,Z2191⟩,(R Z3260 u128 128),(R (R (R Z5086 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5249 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1553,Z5864,Z1553,Z1553⟩,⟨Z2429,(R Z7830 u116 116),Z2429,Z2429⟩,Z3691⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1753,(R Z6364 u28 28),Z1753,Z1753⟩,Z2675,Z3880⟩,⟨⟨(R u71 Z751 71),Z5487,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6754 u28 28),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R u57 Z3030 57),(R Z4818 u76 76)⟩,⟨⟨(R u88 Z1103 88),Z5668,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2248,(R Z7156 u116 116),Z2248,Z2248⟩,Z3372,(R Z5115 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1592,Z6014,Z1592,Z1592⟩,(R u80 Z2484 80),Z3735⟩,⟨⟨Z503,(R (R Z5403 u26 26) u90 90),Z503,Z503⟩,⟨(R Z1815 u107 107),(R Z6454 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R Z2770 u118 118),(R (R Z4266 u26 26) u90 90)⟩,⟨⟨(R u65 Z851 65),Z5515,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R (R Z6846 u28 28) u116 116),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,Z3107,(R Z4862 u76 76)⟩,⟨⟨(R u57 Z1248 57),Z5694,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2268,(R Z7375 u116 116),Z2268,Z2268⟩,Z3437,(R Z5153 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z5336 u26 26) u90 90),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u88 Z1643 88),Z6124,(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2556,Z3784⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z5425,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1831,(R Z6558 u28 28),Z1831,Z1831⟩,(R u57 Z2939 57),Z4448⟩,⟨⟨Z926,Z5562,Z926,Z926⟩,⟨Z2136,(R Z6881 u116 116),Z2136,Z2136⟩,(R u62 Z3191 62),(R Z4897 u76 76)⟩,⟨⟨Z1381,Z5772,Z1381,Z1381⟩,⟨Z2318,(R (R Z7592 u28 28) u104 104),Z2318,Z2318⟩,Z3528,(R Z5182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5194 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1392,(R Z5794 u107 107),Z1392,Z1392⟩,⟨Z2336,Z7614,Z2336,Z2336⟩,Z3579⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u1 Z1663 1),(R Z6152 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2579,Z3801⟩,⟨⟨Z638,Z5431,Z638,Z638⟩,⟨Z1836,Z6580,Z1836,Z1836⟩,(R u121 Z2949 121),(R (R Z4763 u76 76) u84 84)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z5576,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2164,Z6889,Z2164,Z2164⟩,(R u126 Z3206 126),(R (R (R Z5073 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5215,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1484,Z5831,Z1484,Z1484⟩,⟨(R u126 Z2386 126),(R Z7803 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3637⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u87 87),(R (R Z5362 u26 26) u90 90),(R (R (R u71 Z333 71) u72 72) u87 87),(R (R (R u71 Z333 71) u72 72) u87 87)⟩,⟨(R Z1738 u38 38),Z6248,(R Z1738 u38 38),(R Z1738 u38 38)⟩,(R Z2638 u55 55),Z3863⟩,⟨⟨(R u7 Z723 7),(R Z5464 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1899 102),Z6692,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4797 u26 26) u76 76) u90 90)⟩,⟨⟨Z1054,Z5637,Z1054,Z1054⟩,⟨Z2200,(R Z7128 u28 28),Z2200,Z2200⟩,Z3328,(R Z5092 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5270,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1566,Z5976,Z1566,Z1566⟩,⟨Z2443,(R Z7849 u116 116),Z2443,Z2443⟩,Z3712⟩,⟨⟨(R u65 Z431 65),(R (R Z5390 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1758,(R Z6395 u116 116),Z1758,Z1758⟩,Z2686,Z3886⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),Z5495,(R u80 (R (R Z809 u72 72) u76 76) 80),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,⟨(R u7 Z1981 7),(R Z6777 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3045 121),(R Z4836 u76 76)⟩,⟨⟨(R u88 Z1113 88),(R Z5675 u107 107),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2253,(R Z7213 u116 116),Z2253,Z2253⟩,Z3385,(R Z5126 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5323 u26 26) u90 90),Z141,Z141⟩,⟨(R Z1603 u87 87),Z6032,(R Z1603 u87 87),(R Z1603 u87 87)⟩,(R u57 Z2509 57),Z3758⟩,⟨⟨(R Z540 u76 76),(R (R Z5410 u26 26) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1820,(R Z6476 u104 104),Z1820,Z1820⟩,(R u120 (R u119 Z2853 119) 120),(R (R Z4290 u26 26) u90 90)⟩,⟨⟨Z864,Z5526,Z864,Z864⟩,⟨Z2083,Z6860,Z2083,Z2083⟩,Z3124,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u121 Z1280 121),(R Z5753 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2289 u107 107),(R Z7524 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3452,(R (R Z5159 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5798 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2346,(R (R Z7743 u28 28) u104 104),Z2346,Z2346⟩,Z3594⟩,⟨⟨Z247,(R (R Z5347 u26 26) u90 90),Z247,Z247⟩,⟨(R u65 Z1692 65),Z6184,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2585,Z3823⟩,⟨⟨(R Z647 u78 78),Z5436,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1848,(R Z6612 u104 104),Z1848,Z1848⟩,(R u121 Z2953 121),(R Z4777 u76 76)⟩,⟨⟨Z973,Z5586,Z973,Z973⟩,⟨Z2175,Z6894,Z2175,Z2175⟩,Z3230,(R (R (R Z5078 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5228,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1497,Z5842,Z1497,Z1497⟩,⟨Z2402,(R (R Z7810 u104 104) u116 116),Z2402,Z2402⟩,Z3647⟩,⟨⟨Z387,(R (R Z5376 u26 26) u90 90),Z387,Z387⟩,⟨(R u102 Z1743 102),Z6268,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u119 Z2657 119),Z3873⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5473 u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u102 Z1905 102),(R Z6738 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4804 u76 76) u107 107)⟩,⟨⟨(R Z1072 u87 87),Z5649,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2212,(R (R Z7135 u28 28) u116 116),Z2212,Z2212⟩,Z3341,(R Z5101 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5301,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1580,(R Z5992 u28 28),Z1580,Z1580⟩,(R Z2452 u107 107),Z3719⟩,⟨⟨(R Z464 u26 26),(R (R Z5395 u26 26) u90 90),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1787,(R Z6412 u28 28),Z1787,Z1787⟩,Z2738,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u1 Z817 1),Z5505,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1992 7),(R Z6816 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3057 121),(R Z4842 u76 76)⟩,⟨⟨(R Z1127 u118 118),Z5680,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2257,(R Z7253 u28 28),Z2257,Z2257⟩,Z3422,(R Z5132 u84 84)⟩⟩,⟨⟨⟨Z163,(R (R Z5328 u26 26) u90 90),Z163,Z163⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z6062 u28 28),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R u121 Z2538 121),Z3763⟩,⟨⟨Z548,(R (R Z5417 u26 26) u90 90),Z548,Z548⟩,⟨Z1824,(R Z6536 u28 28),Z1824,Z1824⟩,(R u120 (R u119 Z2859 119) 120),(R (R Z4299 u26 26) u90 90)⟩,⟨⟨Z909,Z5545,Z909,Z909⟩,⟨(R u57 Z2100 57),(R Z6867 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4876 u76 76)⟩,⟨⟨(R Z1364 u28 28),(R Z5757 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7557 u104 104),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3505,(R Z5171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5203 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5806 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2354 62),(R (R Z7752 u28 28) u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3615⟩,⟨⟨(R u7 Z302 7),(R (R Z5353 u26 26) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u65 Z1700 65),Z6200,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2608 u116 116) u118 118),Z3837⟩,⟨⟨(R u14 Z659 14),Z5441,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R Z1866 u104 104),(R Z6636 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u121 Z2957 121),(R (R (R Z4787 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z992 u24 24) u28 28),Z5615,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2186,Z6898,Z2186,Z2186⟩,(R u119 Z3254 119),(R (R (R Z5082 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5238 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u126 Z1535 126),Z5856,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2413,(R (R Z7825 u104 104) u116 116),Z2413,Z2413⟩,Z3663⟩,⟨⟨(R u65 Z415 65),(R (R Z5381 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u102 Z1750 102),(R Z6288 u116 116),(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2669,Z3877⟩,⟨⟨(R u71 Z746 71),(R Z5479 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1959 102),Z6744,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u57 Z3021 57),(R Z4811 u76 76)⟩,⟨⟨Z1076,Z5665,Z1076,Z1076⟩,⟨Z2245,(R Z7153 u104 104),Z2245,Z2245⟩,Z3355,(R (R Z5106 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5314 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1586,Z6004,Z1586,Z1586⟩,(R Z2475 u64 64),Z3729⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5399 u26 26) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1794,(R Z6432 u104 104),Z1794,Z1794⟩,Z2744,(R Z4162 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5512 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R (R Z6843 u28 28) u104 104),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R u120 (R u88 Z1223 88) 120),Z5689,(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2261,(R Z7288 u116 116),Z2261,Z2261⟩,Z3428,(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z5333 u26 26) u90 90),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u88 Z1637 88),Z6108,(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u121 Z2548 121),Z3780⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5422 u107 107),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1828,(R (R Z6552 u28 28) u104 104),Z1828,Z1828⟩,(R u119 Z2868 119),Z4392⟩,⟨⟨(R Z915 u90 90),(R Z5555 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 Z2119 121),(R Z6875 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4887 u76 76)⟩,⟨⟨Z1375,Z5767,Z1375,Z1375⟩,⟨Z2306,(R Z7589 u28 28),Z2306,Z2306⟩,Z3519,(R Z5177 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5210,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1470 u30 30),(R Z5816 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R Z7764 u28 28) u116 116),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3620⟩,⟨⟨(R u71 Z326 71),(R (R Z5357 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1712,Z6224,Z1712,Z1712⟩,Z2623,Z3859⟩,⟨⟨(R u7 Z716 7),Z5447,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,Z6664,Z1871,Z1871⟩,(R u121 Z2961 121),(R (R (R Z4792 u26 26) u76 76) u90 90)⟩,⟨⟨Z1041,(R Z5623 u107 107),Z1041,Z1041⟩,⟨Z2193,Z7044,Z2193,Z2193⟩,Z3317,(R (R (R Z5087 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5250,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1554,Z5890,Z1554,Z1554⟩,⟨Z2430,(R (R Z7835 u104 104) u116 116),Z2430,Z2430⟩,Z3696⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1754,Z6368,Z1754,Z1754⟩,Z2676,Z3881⟩,⟨⟨(R u80 Z794 80),Z5488,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6756,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,(R u57 Z3031 57),(R Z4822 u76 76)⟩,⟨⟨(R u88 Z1104 88),Z5670,(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z2249,(R Z7163 u104 104),Z2249,Z2249⟩,Z3375,(R (R Z5118 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5319 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1595,Z6016,Z1595,Z1595⟩,(R u80 Z2487 80),Z3737⟩,⟨⟨Z514,(R (R Z5404 u26 26) u90 90),Z514,Z514⟩,⟨(R Z1816 u107 107),(R Z6456 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u62 Z2777 62),(R (R Z4274 u26 26) u90 90)⟩,⟨⟨(R u65 Z853 65),Z5516,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2052 u38 38),Z6856,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R (R Z3118 u116 116) u128 128),(R Z4864 u76 76)⟩,⟨⟨(R u121 Z1274 121),Z5696,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2279,(R (R Z7390 u104 104) u116 116),Z2279,Z2279⟩,Z3439,(R Z5155 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5338 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u80 Z1644 80),(R Z6130 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2560,Z3786⟩,⟨⟨Z599,Z5426,Z599,Z599⟩,⟨Z1832,(R Z6560 u28 28),Z1832,Z1832⟩,(R u57 Z2942 57),Z4484⟩,⟨⟨Z938,Z5565,Z938,Z938⟩,⟨Z2151,Z6884,Z2151,Z2151⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4900 u76 76)⟩,⟨⟨Z1388,Z5778,Z1388,Z1388⟩,⟨Z2319,(R Z7593 u28 28),Z2319,Z2319⟩,Z3534,(R Z5185 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5195 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1393,(R Z5795 u107 107),Z1393,Z1393⟩,⟨Z2342,(R Z7616 u116 116),Z2342,Z2342⟩,Z3589⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5344 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u1 Z1666 1),Z6156,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2581,Z3803⟩,⟨⟨Z641,Z5433,Z641,Z641⟩,⟨Z1837,(R Z6584 u104 104),Z1837,Z1837⟩,(R u121 Z2950 121),(R (R Z4767 u76 76) u84 84)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5580,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2166,(R Z6891 u28 28),Z2166,Z2166⟩,(R u126 Z3209 126),(R (R (R Z5074 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5216,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1490,Z5837,Z1490,Z1490⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z7806 u116 116),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3642⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u102 Z1739 102),(R Z6254 u28 28),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u119 Z2651 119),Z3864⟩,⟨⟨(R u7 Z725 7),Z5467,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1900 102),(R Z6704 u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4798 u26 26) u76 76) u90 90)⟩,⟨⟨Z1058,Z5638,Z1058,Z1058⟩,⟨Z2204,(R Z7129 u28 28),Z2204,Z2204⟩,Z3333,(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5279 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1568,Z5980,Z1568,Z1568⟩,(R Z2448 u107 107),Z3713⟩,⟨⟨Z436,(R (R Z5391 u26 26) u90 90),Z436,Z436⟩,⟨Z1762,(R Z6396 u116 116),Z1762,Z1762⟩,(R Z2689 u56 56),(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u80 (R (R (R Z810 u72 72) u76 76) u78 78) 80),Z5498,(R u80 (R (R (R Z810 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z810 u72 72) u76 76) u78 78) 80)⟩,⟨(R u7 Z1984 7),(R Z6796 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3046 121),(R Z4839 u76 76)⟩,⟨⟨(R u88 Z1114 88),(R Z5676 u107 107),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2254,(R Z7217 u28 28),Z2254,Z2254⟩,Z3388,(R Z5128 u84 84)⟩⟩,⟨⟨⟨Z158,(R (R Z5325 u26 26) u90 90),Z158,Z158⟩,⟨(R Z1604 u87 87),Z6040,(R Z1604 u87 87),(R Z1604 u87 87)⟩,(R u57 Z2512 57),Z3759⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5411 u26 26) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1821,Z6484,Z1821,Z1821⟩,(R u120 (R u119 Z2854 119) 120),(R (R Z4292 u26 26) u90 90)⟩,⟨⟨Z877,Z5527,Z877,Z877⟩,⟨(R u57 Z2086 57),(R Z6861 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4872 u76 76) u107 107)⟩,⟨⟨Z1341,(R Z5754 u107 107),Z1341,Z1341⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z7526 u28 28) u104 104),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3495,(R (R Z5160 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5200 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5800 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2347,(R (R Z7746 u28 28) u116 116),Z2347,Z2347⟩,Z3609⟩,⟨⟨(R Z270 u38 38),(R (R Z5348 u26 26) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u65 Z1694 65),Z6188,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2586,Z3830⟩,⟨⟨(R Z649 u78 78),Z5437,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1853,Z6614,Z1853,Z1853⟩,(R u121 Z2954 121),(R (R (R Z4784 u26 26) u76 76) u90 90)⟩,⟨⟨Z974,Z5592,Z974,Z974⟩,⟨Z2177,Z6895,Z2177,Z2177⟩,(R (R Z3232 u55 55) u64 64),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5231,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1498,Z5845,Z1498,Z1498⟩,⟨Z2404,(R Z7813 u116 116),Z2404,Z2404⟩,Z3649⟩,⟨⟨(R u1 Z389 1),(R (R Z5377 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u102 Z1744 102),Z6272,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u119 Z2658 119),Z3874⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5474 u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1923,Z6740,Z1923,Z1923⟩,(R u126 (R u121 Z2997 121) 126),(R Z4805 u76 76)⟩,⟨⟨(R Z1073 u87 87),Z5652,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2242,Z7138,Z2242,Z2242⟩,Z3351,(R Z5102 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5302,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1582,Z5996,Z1582,Z1582⟩,(R Z2453 u107 107),Z3722⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z5396 u26 26) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1788,Z6416,Z1788,Z1788⟩,(R Z2740 u55 55),(R Z4022 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5508,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),(R Z6827 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3059 121),(R Z4843 u76 76)⟩,⟨⟨(R u7 Z1141 7),Z5685,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2258,(R Z7267 u104 104),Z2258,Z2258⟩,Z3424,(R Z5133 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z5330 u26 26) u90 90),Z164,Z164⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6068,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u121 Z2541 121),Z3775⟩,⟨⟨Z550,Z5418,Z550,Z550⟩,⟨Z1825,(R Z6538 u28 28),Z1825,Z1825⟩,(R u119 Z2862 119),(R (R Z4300 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5550,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2102 57),(R Z6869 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4882 u76 76)⟩,⟨⟨Z1369,(R Z5759 u107 107),Z1369,Z1369⟩,⟨(R Z2294 u76 76),(R Z7564 u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3509,(R Z5172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5204 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1458,(R Z5809 u107 107),Z1458,Z1458⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z7759 u28 28) u104 104),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3616⟩,⟨⟨(R u7 Z303 7),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u65 Z1701 65),Z6208,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2611 u118 118),Z3839⟩,⟨⟨(R u14 Z670 14),Z5444,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6644,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u121 Z2958 121),(R (R (R Z4789 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z996 u24 24) u28 28),Z5616,(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2187,(R Z6899 u116 116),Z2187,Z2187⟩,(R u119 Z3255 119),(R (R (R Z5083 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5239,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u126 Z1541 126),Z5858,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2418,Z7827,Z2418,Z2418⟩,Z3665⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u102 Z1751 102),Z6356,(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2670,Z3878⟩,⟨⟨(R u71 Z748 71),(R Z5480 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1968 102),Z6745,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u57 Z3022 57),(R Z4816 u76 76)⟩,⟨⟨(R (R Z1098 u24 24) u30 30),Z5666,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2246,Z7154,Z2246,Z2246⟩,Z3357,(R Z5107 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5315 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1589,Z6008,Z1589,Z1589⟩,(R (R Z2477 u16 16) u64 64),Z3732⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z5401 u26 26) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R Z1813 u107 107),Z6440,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u119 Z2758 119),(R (R Z4190 u26 26) u90 90)⟩,⟨⟨(R u65 Z847 65),Z5513,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2021 71),(R Z6844 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3094 u28 28) u64 64),(R Z4860 u76 76)⟩,⟨⟨(R u88 (R (R (R Z1229 u72 72) u84 84) u87 87) 88),Z5691,(R u88 (R (R (R Z1229 u72 72) u84 84) u87 87) 88),(R u88 (R (R (R Z1229 u72 72) u84 84) u87 87) 88)⟩,⟨Z2262,(R Z7322 u28 28),Z2262,Z2262⟩,Z3430,(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5334 u26 26) u90 90),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u80 Z1638 80),Z6114,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u121 Z2550 121),Z3782⟩,⟨⟨(R Z570 u28 28),Z5423,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1829,(R Z6554 u28 28),Z1829,Z1829⟩,(R u119 (R Z2877 u87 87) 119),Z4406⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5558 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),(R (R Z6876 u104 104) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 Z3181 62),(R Z4888 u76 76)⟩,⟨⟨Z1376,Z5768,Z1376,Z1376⟩,⟨Z2310,(R Z7590 u28 28),Z2310,Z2310⟩,Z3521,(R Z5178 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5212,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1472 u30 30),Z5817,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2377 126),(R Z7798 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3632⟩,⟨⟨(R u71 Z327 71),(R (R Z5358 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1726,(R Z6228 u116 116),Z1726,Z1726⟩,(R Z2634 u55 55),Z3860⟩,⟨⟨(R u7 Z719 7),Z5448,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1888,(R Z6668 u116 116),Z1888,Z1888⟩,(R u121 Z2962 121),(R (R (R Z4793 u26 26) u76 76) u90 90)⟩,⟨⟨Z1044,(R Z5624 u107 107),Z1044,Z1044⟩,⟨Z2194,Z7045,Z2194,Z2194⟩,Z3318,(R Z5088 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5252,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1557,Z5960,Z1557,Z1557⟩,⟨Z2431,(R Z7843 u104 104),Z2431,Z2431⟩,Z3707⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u102 Z1755 102),Z6380,(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2680,Z3882⟩,⟨⟨(R u80 (R (R (R Z805 u72 72) u76 76) u78 78) 80),Z5492,(R u80 (R (R (R Z805 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z805 u72 72) u76 76) u78 78) 80)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6759 u104 104),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R u57 Z3032 57),(R Z4828 u76 76)⟩,⟨⟨(R u88 Z1105 88),(R Z5672 u107 107),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2250,(R (R Z7165 u104 104) u116 116),Z2250,Z2250⟩,Z3380,(R Z5119 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5320 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1598,Z6020,Z1598,Z1598⟩,(R u80 Z2493 80),Z3739⟩,⟨⟨Z515,(R (R Z5406 u26 26) u90 90),Z515,Z515⟩,⟨(R Z1817 u107 107),Z6460,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u62 Z2781 62),(R (R Z4276 u26 26) u90 90)⟩,⟨⟨(R u65 Z854 65),Z5519,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6857,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R (R Z3119 u116 116) u128 128),(R Z4866 u76 76)⟩,⟨⟨(R u121 Z1276 121),Z5697,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2280,(R Z7491 u28 28),Z2280,Z2280⟩,Z3441,(R Z5156 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5339 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z6132 u28 28),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,Z2566,Z3787⟩,⟨⟨(R u14 Z609 14),Z5427,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1833,(R (R Z6562 u28 28) u116 116),Z1833,Z1833⟩,(R u57 Z2945 57),(R Z4590 u107 107)⟩,⟨⟨Z940,Z5566,Z940,Z940⟩,⟨Z2157,Z6885,Z2157,Z2157⟩,(R u126 Z3198 126),(R (R (R Z5057 u26 26) u84 84) u90 90)⟩,⟨⟨Z1389,Z5782,Z1389,Z1389⟩,⟨Z2320,(R Z7594 u28 28),Z2320,Z2320⟩,Z3574,(R Z5186 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5196 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1427,(R Z5796 u107 107),Z1427,Z1427⟩,⟨Z2344,(R Z7623 u104 104),Z2344,Z2344⟩,Z3591⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5345 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u1 Z1672 1),Z6172,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2582,Z3805⟩,⟨⟨Z644,(R Z5434 u107 107),Z644,Z644⟩,⟨Z1838,Z6592,Z1838,Z1838⟩,(R u121 Z2951 121),(R (R (R Z4768 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z967 u84 84),Z5582,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2171,Z6892,Z2171,Z2171⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R (R Z5075 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5217,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1495,Z5838,Z1495,Z1495⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z7808 u104 104),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3644⟩,⟨⟨(R u7 Z338 7),(R (R Z5374 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1740,(R Z6256 u28 28),Z1740,Z1740⟩,(R u119 Z2652 119),Z3866⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5471,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u102 Z1902 102),Z6713,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4801 u76 76)⟩,⟨⟨Z1067,Z5642,Z1067,Z1067⟩,⟨Z2207,(R Z7130 u28 28),Z2207,Z2207⟩,Z3337,(R Z5097 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5285,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1574,Z5984,Z1574,Z1574⟩,(R Z2449 u107 107),Z3715⟩,⟨⟨Z440,(R (R Z5392 u26 26) u90 90),Z440,Z440⟩,⟨Z1765,Z6404,Z1765,Z1765⟩,Z2719,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨Z811,Z5501,Z811,Z811⟩,⟨(R u7 Z1986 7),(R Z6804 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3048 121),(R (R Z4840 u76 76) u107 107)⟩,⟨⟨(R u88 Z1116 88),(R Z5678 u107 107),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z2255,(R Z7225 u116 116),Z2255,Z2255⟩,Z3390,(R (R Z5129 u84 84) u107 107)⟩⟩,⟨⟨⟨Z161,(R (R Z5326 u26 26) u90 90),Z161,Z161⟩,⟨(R Z1605 u87 87),Z6052,(R Z1605 u87 87),(R Z1605 u87 87)⟩,(R u57 Z2518 57),Z3760⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5413 u26 26) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1822,(R Z6488 u116 116),Z1822,Z1822⟩,(R u120 (R u119 Z2856 119) 120),(R (R Z4297 u26 26) u90 90)⟩,⟨⟨Z887,Z5531,Z887,Z887⟩,⟨(R u57 Z2089 57),(R Z6864 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4874 u76 76) u107 107)⟩,⟨⟨Z1358,(R Z5755 u107 107),Z1358,Z1358⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z7529 u28 28) u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3500,(R (R Z5163 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5201 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5802 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2348,(R (R Z7749 u28 28) u104 104),Z2348,Z2348⟩,Z3613⟩,⟨⟨(R u102 Z292 102),(R (R Z5350 u26 26) u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u65 Z1695 65),(R Z6194 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2596,Z3833⟩,⟨⟨Z651,Z5438,Z651,Z651⟩,⟨Z1859,Z6620,Z1859,Z1859⟩,(R u121 Z2955 121),(R (R (R Z4785 u26 26) u76 76) u90 90)⟩,⟨⟨Z980,Z5597,Z980,Z980⟩,⟨Z2183,(R Z6896 u104 104),Z2183,Z2183⟩,(R (R Z3233 u55 55) u64 64),(R (R (R Z5080 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨Z35,Z5234,Z35,Z35⟩,⟨Z1499,Z5852,Z1499,Z1499⟩,⟨Z2407,(R Z7815 u116 116),Z2407,Z2407⟩,Z3651⟩,⟨⟨(R u1 Z392 1),(R (R Z5378 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1746,(R Z6276 u104 104),Z1746,Z1746⟩,(R Z2663 u116 116),Z3875⟩,⟨⟨(R u71 Z742 71),(R Z5475 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1955 102),Z6741,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u57 Z3019 57),(R Z4806 u76 76)⟩,⟨⟨Z1074,(R Z5663 u107 107),Z1074,Z1074⟩,⟨Z2243,Z7145,Z2243,Z2243⟩,Z3352,(R Z5103 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5308,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1583,Z6000,Z1583,Z1583⟩,Z2454,Z3725⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z5397 u26 26) u90 90),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1790,Z6424,Z1790,Z1790⟩,(R Z2741 u55 55),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨(R u65 Z840 65),Z5509,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2016 71),(R Z6840 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3071,(R Z4847 u76 76)⟩,⟨⟨(R u7 Z1143 7),Z5686,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2259,(R Z7273 u104 104),Z2259,Z2259⟩,Z3425,(R Z5136 u84 84)⟩⟩,⟨⟨⟨Z166,(R (R (R Z5331 u26 26) u90 90) u107 107),Z166,Z166⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),Z6076,(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,(R u121 Z2542 121),Z3776⟩,⟨⟨Z555,Z5419,Z555,Z555⟩,⟨Z1826,(R Z6542 u28 28),Z1826,Z1826⟩,(R u119 Z2863 119),(R (R Z4308 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5551 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),(R Z6872 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z3155 121) 126),(R Z4883 u76 76)⟩,⟨⟨Z1372,Z5761,Z1372,Z1372⟩,⟨Z2295,(R Z7568 u28 28),Z2295,Z2295⟩,Z3512,(R Z5173 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5206 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1461,(R Z5810 u107 107),Z1461,Z1461⟩,⟨(R u62 Z2360 62),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3618⟩,⟨⟨(R u7 Z317 7),(R (R Z5355 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u65 Z1703 65),Z6212,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2612 u116 116) u118 118),Z3854⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z5445 u107 107),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6648 u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u121 Z2959 121),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107)⟩,⟨⟨Z1023,(R Z5619 u107 107),Z1023,Z1023⟩,⟨Z2188,(R Z6930 u116 116),Z2188,Z2188⟩,(R u119 Z3257 119),(R (R (R Z5084 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5242,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5859,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2423,(R Z7828 u116 116),Z2423,Z2423⟩,Z3689⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1752,(R Z6362 u28 28),Z1752,Z1752⟩,Z2674,Z3879⟩,⟨⟨(R u71 Z749 71),Z5481,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6746 u116 116),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,(R u57 Z3029 57),(R (R Z4817 u76 76) u107 107)⟩,⟨⟨(R (R Z1102 u24 24) u30 30),Z5667,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2247,Z7155,Z2247,Z2247⟩,Z3359,(R Z5114 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5317 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1591,(R Z6012 u104 104),Z1591,Z1591⟩,Z2481,Z3733⟩,⟨⟨Z493,(R (R Z5402 u26 26) u90 90),Z493,Z493⟩,⟨Z1814,(R Z6444 u116 116),Z1814,Z1814⟩,(R u119 Z2761 119),Z4205⟩,⟨⟨(R u65 Z849 65),Z5514,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z6845 u28 28),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R (R Z3097 u28 28) u64 64),(R Z4861 u76 76)⟩,⟨⟨Z1235,Z5693,Z1235,Z1235⟩,⟨Z2264,(R Z7372 u104 104),Z2264,Z2264⟩,Z3434,(R Z5152 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z5335 u26 26) u90 90),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z6116,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,(R u121 Z2551 121),Z3783⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z5424,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1830,(R Z6556 u28 28),Z1830,Z1830⟩,(R u57 Z2938 57),Z4408⟩,⟨⟨Z917,Z5560,Z917,Z917⟩,⟨(R u121 Z2128 121),(R Z6879 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 Z3189 62),(R Z4893 u76 76)⟩,⟨⟨Z1378,Z5769,Z1378,Z1378⟩,⟨Z2316,(R Z7591 u28 28),Z2316,Z2316⟩,Z3527,(R Z5181 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5213 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1478,Z5821,Z1478,Z1478⟩,⟨(R u126 Z2380 126),Z7799,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3633⟩,⟨⟨(R u71 Z329 71),(R (R Z5359 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1734 u38 38),Z6240,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2635 u55 55),Z3861⟩,⟨⟨(R u7 Z720 7),Z5450,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1893 u38 38),(R Z6680 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z2963 121),(R (R (R Z4794 u26 26) u76 76) u90 90)⟩,⟨⟨Z1046,Z5626,Z1046,Z1046⟩,⟨Z2196,(R Z7085 u28 28),Z2196,Z2196⟩,Z3319,(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5253,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1560,Z5964,Z1560,Z1560⟩,⟨Z2437,(R (R Z7844 u104 104) u116 116),Z2437,Z2437⟩,Z3708⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u102 Z1756 102),(R Z6384 u104 104),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2681,Z3883⟩,⟨⟨(R u80 (R (R (R Z806 u72 72) u76 76) u78 78) 80),Z5493,(R u80 (R (R (R Z806 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z806 u72 72) u76 76) u78 78) 80)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6771,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,(R u57 Z3033 57),(R (R Z4829 u76 76) u107 107)⟩,⟨⟨Z1108,(R Z5673 u107 107),Z1108,Z1108⟩,⟨Z2251,Z7167,Z2251,Z2251⟩,Z3382,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5321 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1600 u87 87),(R Z6024 u116 116),(R Z1600 u87 87),(R Z1600 u87 87)⟩,(R (R Z2501 u104 104) u128 128),Z3756⟩,⟨⟨Z519,(R (R Z5407 u26 26) u90 90),Z519,Z519⟩,⟨Z1818,Z6468,Z1818,Z1818⟩,(R u62 Z2790 62),(R (R (R Z4278 u26 26) u90 90) u107 107)⟩,⟨⟨(R u65 Z856 65),Z5520,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6858 u104 104),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R Z3120 u128 128),(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R u121 Z1277 121),Z5700,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2282,Z7497,Z2282,Z2282⟩,Z3443,(R (R Z5157 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5340 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z6144,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,Z2572,Z3789⟩,⟨⟨Z625,Z5429,Z625,Z625⟩,⟨Z1834,(R (R Z6564 u28 28) u116 116),Z1834,Z1834⟩,(R u57 Z2947 57),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩,⟨⟨Z943,Z5571,Z943,Z943⟩,⟨Z2159,Z6887,Z2159,Z2159⟩,(R u126 Z3199 126),(R Z5058 u84 84)⟩,⟨⟨Z1390,(R Z5790 u107 107),Z1390,Z1390⟩,⟨Z2332,(R (R Z7595 u28 28) u116 116),Z2332,Z2332⟩,Z3575,(R Z5189 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24674 ok24674)
