import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s31540 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008892084880637959) (lf 90117) (lf 90117)) (node (lf 57727112224777) (lf 900814488306352172) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731143) (lf 1103466580228128776) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 936849887495585812) (lf 811091) (lf 811091))) (node (node (lf 95118293082253) (lf 1008911878976176192) (lf 95118293082253) (lf 95118293082253)) (node (lf 91880723694654925561987088) (lf 1026922976333217844) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769429) (lf 1103496268921569316) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260675) (lf 855785095410728998) (lf 3260675) (lf 3260675))) (node (node (lf 1515669) (lf 900805692213346332) (lf 1515669) (lf 1515669)) (node (lf 106115691421881) (lf 1117009263874179126) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913040483) (lf 134705744511064) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 104459510775870) (lf 3211569) (lf 3211569))) (node (node (lf 12953329821) (lf 116553870114856) (lf 12953329821) (lf 12953329821)) (node (lf 57729796874309) (lf 8412724209487914467392) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 666609715228344332) (lf 66527500738633) (lf 66527500738633)) (lf 3391835))) (node (node (node (lf 1089541) (lf 327691) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 102266124582956) (lf 1417261) (lf 1417261)) (node (lf 6510223437) (lf 1103466580496564236) (lf 6510223437) (lf 6510223437)) (node (lf 958565) (lf 7305631313796454940698) (lf 958565) (lf 958565))) (node (node (lf 385055) (lf 1008922874092453972) (lf 385055) (lf 385055)) (node (lf 11363716796102272647188) (lf 954875276826345524) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120410684874907) (lf 1103478677137915946) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 936849888971980842) (lf 3244301) (lf 3244301))) (node (node (lf 102265051635850) (lf 8043645193033766928412) (lf 102265051635850) (lf 102265051635850)) (node (lf 9445602263833815416992) (lf 8043645209526441345082) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 59930430971941) (lf 7674566185375712411656) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440955) (lf 1044943972181147718) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 864793387331960872) (lf 11208532131) (lf 11208532131)) (node (lf 127556839325832) (lf 9150611991234194735176) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040960227) (lf 693631314334793740) (lf 16040960227) (lf 16040960227)) (lf 3457381))) (node (node (node (lf 11074183301) (lf 112155286732811) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 112161729380396) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229187940496) (lf 1103478675661520916) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1693419988264583256) (lf 8560226083593100328986) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288604689) (lf 16643981323) (lf 3288604689) (lf 3288604689)) (node (lf 105015911276699) (lf 1035951066443415604) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034767) (lf 1103512762401538096) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 936845484885573680) (lf 3277083) (lf 3277083))) (node (node (lf 103914386186389) (lf 8486457122796149047324) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042054213) (lf 8043735281518988918842) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 7674638242969750470664) (lf 61029942616103) (lf 61029942616103)) (lf 3342661)) (node (node (lf 55528894341157) (lf 12885426216) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 8486484175180238897236) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 909828289194442764) (lf 7315693613) (lf 7315693613)) (lf 3252619))) (node (node (node (lf 221195) (lf 119856096297014) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 105557411676212) (lf 3288719399) (lf 3288719399)) (node (lf 12544308434414017740820) (lf 134702523744288) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007277) (lf 6494001601647080685604) (lf 2007277) (lf 2007277))) (node (node (lf 29139004465171) (lf 7822194192156302082076) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356244511) (lf 900825483422728246) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457315872) (lf 16442392644) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408169) (lf 127555697705028) (lf 3408169) (lf 3408169))) (node (node (lf 4228112411) (lf 126454307012636) (lf 4228112411) (lf 4228112411)) (node (lf 15503794375) (lf 126456320278586) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266394310) (lf 7674737322161552801800) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178833)) (node (node (lf 88858040197222780681601030) (lf 14227767336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323533) (lf 126458467762266) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449747505) (lf 828750302298767380) (lf 7449747505) (lf 7449747505)) (lf 3539325)))) (node (node (node (node (lf 286731) (lf 1026906486276390940) (lf 286731) (lf 286731)) (node (lf 10920940892388331929608) (lf 1035922479140732972) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14966989007) (lf 1103478674856214536) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 936830091722784788) (lf 2023669) (lf 2023669))) (node (node (lf 112710479093893) (lf 1008916274136809479) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879678096) (lf 954868679756480564) (lf 11879678096) (lf 11879678096)) (node (lf 1549304248486494280) (lf 1103512761596231716) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3482023) (lf 936849888703545382) (lf 3482023) (lf 3482023))) (node (node (lf 10805747849) (lf 1116978477548355612) (lf 10805747849) (lf 10805747849)) (node (lf 141300197744817) (lf 14630469686) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504023779) (lf 5460866824533992112136) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 999903577189843006) (lf 3375413) (lf 3375413))) (node (node (lf 123708011454621) (lf 126450682724392) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259970569) (lf 125357211287616) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032745) (lf 666609716570521612) (lf 8121032745) (lf 8121032745)) (lf 3539291))) (node (node (node (lf 4630585349) (lf 94561624227851) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 8412580083304722071596) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858317001) (lf 1103478675124649996) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007269) (lf 828753601236353050) (lf 2007269) (lf 2007269))) (node (node (lf 1187979) (lf 14228217940) (lf 1187979) (lf 1187979)) (node (lf 1396180759832092722) (lf 1035940071326974004) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 990912328639266970) (lf 1103509463463952426) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162383) (lf 855785096081817648) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 9150449837458353291292) (lf 1286173) (lf 1286173)) (node (lf 6644342851) (lf 9150449853951027707962) (lf 6644342851) (lf 6644342851)) (node (lf 107598678076773038304280612) (lf 828752500516749320) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162431)) (node (node (lf 11476983971) (lf 981886979388424232) (lf 11476983971) (lf 11476983971)) (node (lf 12175202411205714526218) (lf 9150539935839179931724) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040681643) (lf 7010483400919983849484) (lf 16040681643) (lf 16040681643)) (lf 3539303))) (node (node (node (lf 1122313) (lf 119852807651339) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 9150539918246993887276) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 1103496267847827476) (lf 5704933395) (lf 5704933395)) (node (lf 1153058410315284712) (lf 828759099197227040) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10805715085) (lf 837755296490520604) (lf 10805715085) (lf 10805715085)) (node (lf 855787295844221082) (lf 1117018059967332404) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1576312652513787934) (lf 134703731900490) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3490077) (lf 1044931877553242160) (lf 3490077) (lf 3490077))) (node (node (lf 103914654638221) (lf 8412697168098940895260) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926681115941660810297348) (lf 9150539925943575281722) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 101164197117960) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260743)) (node (node (lf 125905692565637) (lf 1026930672914726952) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 9150593983432754987092) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941677) (lf 1044912086343942156) (lf 1941677) (lf 1941677)) (lf 3449251))) (node (node (node (lf 1269899) (lf 136348770959414) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 119852807667764) (lf 4228243499) (lf 4228243499)) (node (lf 134154714497172) (lf 936836691678330912) (lf 134154714497172) (lf 134154714497172)) (node (lf 1941693) (lf 792723700276658212) (lf 1941693) (lf 1941693))) (node (node (lf 46732801187861) (lf 85765531271196) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576148511) (lf 1035933474257109046) (lf 34638576148511) (lf 34638576148511)) (node (lf 141302345490641) (lf 1103496271203270726) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195179) (lf 1044943977549987910) (lf 3195179) (lf 3195179))) (node (node (lf 35736342749213) (lf 918828887084204072) (lf 35736342749213) (lf 35736342749213)) (node (lf 1035941177416278210) (lf 109964048269376) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1908841) (lf 936823495189987336) (lf 1908841) (lf 1908841)) (lf 3375445)) (node (node (lf 15436406946) (lf 14630469672) (lf 15436406946) (lf 15436406946)) (node (lf 8707854109071898132620) (lf 125359358771296) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657385143260479568) (lf 7674566191972782178324) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 85764591550475)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3489988619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994466657705893576714) (lf 918828887084285996) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714443) (lf 1103490769484300296) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 8191291198819703324692) (lf 2023651) (lf 2023651))) (node (node (lf 7526974222789667537028) (lf 954875276826345483) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959857203) (lf 1035933474257109044) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 101166210834470) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 1071957877524906022) (lf 3178761) (lf 3178761))) (node (node (lf 101165808386184) (lf 7527109337371195686940) (lf 101165808386184) (lf 101165808386184)) (node (lf 106115288670369) (lf 15033172022) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892579) (lf 5682263782215928414216) (lf 1892579) (lf 1892579)) (node (lf 3506485) (lf 999907975236206660) (lf 3506485) (lf 3506485))) (node (node (lf 123708011454609) (lf 105557411676200) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333745161) (lf 112163608428616) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108608659657) (lf 6125012663782550487052) (lf 128108608659657) (lf 128108608659657)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 981879282806915083) (lf 2483200005) (lf 2483200005)) (node (lf 11068262641749675245580) (lf 7822320301741961707564) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724066449) (lf 909804098797781004) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147447) (lf 792718202718519322) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 14630469643) (lf 1187857) (lf 1187857)) (node (lf 16644571321) (lf 1008922871206674484) (lf 16644571321) (lf 16644571321)) (node (lf 14832853149) (lf 134701986119728) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 101166881636400) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 8412616103305648078876) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 8265042167208377647162) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425509) (lf 747672309497905160) (lf 128108474425509) (lf 128108474425509)) (lf 3440961)) (node (node (lf 15235113123) (lf 12482723880) (lf 15235113123) (lf 15235113123)) (node (lf 13893214411) (lf 9150593979034708475980) (lf 13893214411) (lf 13893214411)) (node (lf 130857723052202) (lf 7674566187574735667212) (lf 130857723052202) (lf 130857723052202)) (lf 3408241))) (node (node (node (lf 9740205152082650513412) (lf 136348770959412) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915460010125) (lf 8412724198492798189612) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794259) (lf 765696607303057434) (lf 1794259) (lf 1794259)) (node (lf 1007707) (lf 936849888300892192) (lf 1007707) (lf 1007707))) (node (node (lf 11879456905) (lf 954848888546983964) (lf 11879456905) (lf 11879456905)) (node (lf 12685107373) (lf 864793387331960886) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 134705074077790) (lf 14967070927) (lf 14967070927)) (node (lf 3244321) (lf 936853188446388286) (lf 3244321) (lf 3244321))) (node (node (lf 8117288054694580748428) (lf 8412724189696705167388) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217785703672605851654) (lf 9150566947541339553850) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643271) (lf 1044936277747367944) (lf 128108608643271) (lf 128108608643271)) (lf 3195211)) (node (node (lf 125355399856260) (lf 1026932871938015272) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124497688531386436) (lf 125358553464916) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1957999) (lf 828747003763834900) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 42333143965709) (lf 864793387331960843) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449600047) (lf 136347495350324) (lf 7449600047) (lf 7449600047)) (node (lf 1827027) (lf 1103473179177041956) (lf 1827027) (lf 1827027)) (node (lf 17249018049) (lf 101166076330020) (lf 17249018049) (lf 17249018049))) (node (node (lf 10182981059645553156100) (lf 981870486713958428) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12886466746) (lf 1117002666804314166) (lf 12886466746) (lf 12886466746)) (node (lf 141302345375905) (lf 1103512763877933126) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326251) (lf 114361558040656) (lf 3326251) (lf 3326251))) (node (node (lf 53330676293661) (lf 1035922479140667432) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 112163071557696) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032807) (lf 5682263784414951669772) (lf 8121032807) (lf 8121032807)) (lf 3490133)) (node (node (lf 26940786663461) (lf 1035953265466703912) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465227) (lf 126459138850916) (lf 5436465227) (lf 5436465227)) (node (lf 1657384043480219696) (lf 828753600833699860) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 85765531074571)))) (node (node (node (node (lf 1335435) (lf 119852807553035) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 11543167020) (lf 11611234467) (lf 11611234467)) (node (lf 1712209) (lf 1103512759717183496) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 6493974574551758274586) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 13690830859) (lf 253969) (lf 253969)) (node (lf 12483715234) (lf 981894675969933364) (lf 12483715234) (lf 12483715234)) (node (lf 12765696388194831515674) (lf 936839990213214246) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293449) (lf 936839987864404006) (lf 3293449) (lf 3293449))) (node (node (lf 85231410240267290920763402) (lf 8412553052910864777244) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9445602264933595545776) (lf 15435874358) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859747) (lf 5903651732698609958920) (lf 1859747) (lf 1859747)) (node (lf 3424567) (lf 127550328864836) (lf 3424567) (lf 3424567))) (node (node (lf 2885984291) (lf 123151745204264) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035209) (lf 8265123239698251857992) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542600) (lf 693631312992616460) (lf 128108541542600) (lf 128108541542600)) (lf 3490145))) (node (node (node (lf 10000343173) (lf 11543085067) (lf 10000343173) (lf 10000343173)) (node (lf 11068532859376786243596) (lf 7822338316140471222316) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8265082710607389065360) (lf 1103509461450686476) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023655) (lf 1044936278955327514) (lf 2023655) (lf 2023655))) (node (node (lf 5435957261) (lf 15033524320) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909018) (lf 1008926169741606964) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832804045) (lf 96764875702320) (lf 14832804045) (lf 14832804045)) (node (lf 3227925) (lf 855780690787549232) (lf 3227925) (lf 3227925))) (node (node (lf 1279039888305586188) (lf 9150503880653881835548) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1017928978064261315) (lf 7822338323837052616762) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1099008066820260004) (lf 765686709349597192) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3547567)) (node (node (lf 55528894275619) (lf 1008911876090232872) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893198019) (lf 126457528238156) (lf 13893198019) (lf 13893198019)) (node (lf 893029) (lf 7453250294686092181516) (lf 893029) (lf 893029)) (lf 3506545))) (node (node (node (lf 13490069641) (lf 102258474139659) (lf 13490069641) (lf 13490069641)) (node (lf 8707709976289488486540) (lf 125355869110316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 46734814781461) (lf 1103509462390210586) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105589) (lf 891800691847757856) (lf 2105589) (lf 2105589))) (node (node (lf 14027202705) (lf 1035913683047612444) (lf 14027202705) (lf 14027202705)) (node (lf 12684992669) (lf 1008908577555300406) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018337) (lf 1103509464806129726) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 108863999754308) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615890572) (lf 8486529180390187106332) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 113812943986883) (lf 9150593969139103825978) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407277777063) (lf 936823494653018120) (lf 131407277777063) (lf 131407277777063)) (lf 3391821)) (node (node (lf 30239724216359) (lf 1008922871206674472) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306155323595) (lf 8486511200076538052698) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040902862) (lf 7674539170375017906196) (lf 16040902862) (lf 16040902862)) (lf 3416479))) (node (node (node (lf 81000834017446539126980612) (lf 1026922976333217803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605737) (lf 918836583665713204) (lf 35737416605737) (lf 35737416605737)) (node (lf 2023647) (lf 134702523777060) (lf 2023647) (lf 2023647)) (node (lf 3187075) (lf 828755801064947750) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670533) (lf 1116978477548339228) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356162593) (lf 981901273039798326) (lf 35738356162593) (lf 35738356162593)) (node (lf 9445746397716005126304) (lf 999913474740699216) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3457325) (lf 122058139484248) (lf 3457325) (lf 3457325))) (node (node (lf 10625756967207516225564) (lf 102258474123304) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 57730333745223) (lf 116561118134336) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273269289) (lf 6272559594774731063308) (lf 57731273269289) (lf 57731273269289)) (lf 3227993)) (node (node (lf 57727649128487) (lf 15435874344) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214727) (lf 16443179131) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 828759098391920660) (lf 974899) (lf 974899)) (lf 864776899690758172))))) (node (node (node (node (node (lf 286725) (lf 1008892084880637963) (lf 286725) (lf 286725)) (node (lf 57727649128457) (lf 918828887084269612) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 1103469878763061256) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 101165002588180) (lf 811059) (lf 811059))) (node (node (lf 112710479126669) (lf 1116998270033264704) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751766673) (lf 12482723892) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865737) (lf 134701180977188) (lf 66526426865737) (lf 66526426865737)) (node (lf 3318163) (lf 101166210383910) (lf 3318163) (lf 3318163))) (node (node (lf 1319049) (lf 981870486713974812) (lf 1319049) (lf 1319049)) (node (lf 106115691421873) (lf 14227767350) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778806339) (lf 134706147213400) (lf 6778806339) (lf 6778806339)) (node (lf 3244337) (lf 891817185730150462) (lf 3244337) (lf 3244337))) (node (node (lf 15100813469) (lf 119852807651368) (lf 15100813469) (lf 15100813469)) (node (lf 44535120437257) (lf 8486511185782886891584) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738601) (lf 7305577262904345001996) (lf 66527500738601) (lf 66527500738601)) (lf 3440987))) (node (node (node (lf 872488965) (lf 1138728) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 7822284272944942678060) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448785) (lf 1103469879031496716) (lf 5436448785) (lf 5436448785)) (node (lf 958549) (lf 7674566195271317061658) (lf 958549) (lf 958549))) (node (node (lf 647199) (lf 1026937269984591883) (lf 647199) (lf 647199)) (node (lf 1387172460461588500) (lf 981896874993221684) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999920078253867210) (lf 134701583466538) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260685) (lf 101166478983210) (lf 3260685) (lf 3260685))) (node (node (lf 119857237680266) (lf 8265006121918684200988) (lf 119857237680266) (lf 119857237680266)) (node (lf 1597507) (lf 8265006138411358617658) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 720650713075810312) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473723) (lf 1044949469739286608) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 900822184887795752) (lf 11476967587) (lf 11476967587)) (node (lf 1044949476249747592) (lf 125357748158536) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960203) (lf 6125039685380314759180) (lf 16040960203) (lf 16040960203)) (lf 3506533))) (node (node (node (lf 73735) (lf 112159514787892) (lf 73735) (lf 73735)) (node (lf 103915460059277) (lf 8043735273822407524396) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 792714906532446228) (lf 1728595) (lf 1728595)) (node (lf 1693419988130267224) (lf 8781587012478017601562) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5436088337) (lf 16644137080) (lf 5436088337) (lf 5436088337)) (node (lf 105015911211163) (lf 1117015860944044084) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034719) (lf 134702926594110) (lf 53332690034719) (lf 53332690034719)) (node (lf 3375389) (lf 96762929381424) (lf 3375389) (lf 3375389))) (node (node (lf 121506572230805) (lf 9150539909450900865052) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042086981) (lf 8265096210403906191418) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 792708307113869320) (lf 57731273252903) (lf 57731273252903)) (lf 3162439)) (node (node (lf 55528894275589) (lf 918844280247222312) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388921925) (lf 119860995244116) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315497005) (lf 936849886958714892) (lf 7315497005) (lf 7315497005)) (lf 3375481))) (node (node (node (lf 352267) (lf 123154631229494) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 109955995058228) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486509076) (lf 134700912377888) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007261) (lf 828753601907441700) (lf 2007261) (lf 2007261))) (node (node (lf 46731190509587) (lf 8412490002516081475612) (lf 46731190509587) (lf 46731190509587)) (node (lf 35738356211759) (lf 918839882200645686) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457250336) (lf 134705073340484) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457321) (lf 130854232637508) (lf 3457321) (lf 3457321))) (node (node (lf 6375596059) (lf 136349911810076) (lf 6375596059) (lf 6375596059)) (node (lf 13893165251) (lf 136351925076026) (lf 13893165251) (lf 13893165251)) (node (lf 9076870068535266394278) (lf 891787498916200456) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211601)) (node (node (lf 88859811084653856798556166) (lf 1008926169741606952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472298815690) (lf 136354072559706) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7315726385) (lf 7010483405318030360596) (lf 7315726385) (lf 7315726385)) (lf 3383707)))) (node (node (node (node (lf 548875) (lf 1116978478823964700) (lf 548875) (lf 548875)) (node (lf 10920940892388331913224) (lf 1116987273641361452) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16040730831) (lf 134702523547656) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 7674737328758622568468) (lf 2007267) (lf 2007267))) (node (node (lf 112711552835717) (lf 1008916274136809483) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886352016) (lf 981890277923356724) (lf 12886352016) (lf 12886352016)) (node (lf 1549304248956297288) (lf 1103478676869480486) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3514795) (lf 101166210547750) (lf 3514795) (lf 3514795))) (node (node (lf 12416458901) (lf 10469425180) (lf 12416458901) (lf 12416458901)) (node (lf 141300197744801) (lf 1026943867054456886) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876195) (lf 5682227753418909384712) (lf 1876195) (lf 1876195)) (node (lf 3391797) (lf 1044939574134636606) (lf 3391797) (lf 3391797))) (node (node (lf 12953329809) (lf 136347495333928) (lf 12953329809) (lf 12953329809)) (node (lf 57730333810761) (lf 126456722931776) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047028777) (lf 8191020978444014092300) (lf 7047028777) (lf 7047028777)) (lf 3162463))) (node (node (node (lf 1409392645) (lf 837764092583575563) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416805) (lf 8486367059599694495788) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085573325) (lf 134702523580428) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007253) (lf 747682206444732442) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 1008926169741606923) (lf 1695889) (lf 1695889)) (node (lf 1396180759362289702) (lf 1117004865827602484) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15101305051) (lf 101166881873968) (lf 15101305051) (lf 15101305051)) (node (lf 3211535) (lf 101166881472560) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 105563585773596) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 105565599039546) (lf 5033746499) (lf 5033746499)) (node (lf 107598678058756990325784612) (lf 8560027915313891016712) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3350935)) (node (node (lf 12013854883) (lf 1008908577555300392) (lf 12013854883) (lf 12013854883)) (node (lf 12175256455500821782538) (lf 116561923440716) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15235375275) (lf 720652910756888588) (lf 15235375275) (lf 15235375275)) (lf 3162479))) (node (node (node (lf 9740061023700435124228) (lf 119856096297012) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304007577765) (lf 116559775957036) (lf 130304007577765) (lf 130304007577765)) (node (lf 1745107) (lf 936830094608564244) (lf 1745107) (lf 1745107)) (node (lf 1153058410315284664) (lf 792721501253402656) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11879456909) (lf 864776894657396764) (lf 11879456909) (lf 11879456909)) (node (lf 855787295844155546) (lf 15301640244) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101321435) (lf 134704134553680) (lf 15101321435) (lf 15101321435)) (node (lf 3522845) (lf 104465953226814) (lf 3522845) (lf 3522845))) (node (node (lf 121506840682637) (lf 8486484144393913319452) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115943860034904068) (lf 116560715481146) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214755541699262988326) (lf 891813890416492552) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3293511)) (node (node (lf 94569074278532) (lf 1117002666804314152) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928551710733) (lf 123159530176596) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676941) (lf 5903651739295679725588) (lf 15906676941) (lf 15906676941)) (lf 3473785))) (node (node (node (lf 1400971) (lf 442379) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 123151745204276) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269653364884) (lf 134700912541728) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1810621) (lf 8560081973902582349860) (lf 1810621) (lf 1810621))) (node (node (lf 46732801122309) (lf 837755296490618908) (lf 46732801122309) (lf 46732801122309)) (node (lf 11732412989545260630046) (lf 12885426230) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025113761) (lf 134703462678598) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 936859785516154954) (lf 3244331) (lf 3244331))) (node (node (lf 53328528793629) (lf 954857684640038952) (lf 53328528793629) (lf 53328528793629)) (node (lf 1646665) (lf 8265060184905422045248) (lf 1646665) (lf 1646665)) (node (lf 7047274597) (lf 8191291192222633558024) (lf 7047274597) (lf 7047274597)) (lf 3391829)) (node (node (lf 15436406946) (lf 1026943867054456872) (lf 15436406946) (lf 15436406946)) (node (lf 1062970472097464460) (lf 126458870415456) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1657385143260479536) (lf 720657310145576980) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 774704900767711243)))) (node (node (node (node (lf 1138821) (lf 102258474024971) (lf 1138821) (lf 1138821)) (node (lf 10994520702001000833034) (lf 954857684640120876) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14966972615) (lf 1103496267042521096) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 8560226080294565445652) (lf 2023603) (lf 2023603))) (node (node (lf 7527046280383705464964) (lf 981896874993221643) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 1116998268757737524) (lf 3557187603) (lf 3557187603)) (node (lf 12765696389844703002698) (lf 134701315031078) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211529) (lf 891803990382641190) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 7822257242551085383708) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 1035953265466703926) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 5903624711100845686792) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 114355115524164) (lf 3522869) (lf 3522869))) (node (node (lf 1008911880453062800) (lf 112155286749224) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 128107132035271) (lf 8265096218100487585864) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915977) (lf 6272586616372495335436) (lf 136904835915977) (lf 136904835915977)) (lf 3342687))) (node (node (node (lf 4630683653) (lf 1008900880973791243) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786292772) (lf 8265042159511796252716) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085556881) (lf 1103496267310956556) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798647) (lf 855785094605422618) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 14630871130) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 1026937269984591924) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 1103490772168654896) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 999900284157935664) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305635348) (lf 8486403079600620503068) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235342531) (lf 8412616119798322495546) (lf 15235342531) (lf 15235342531)) (node (lf 1099008067021611234) (lf 7305658325498614562824) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3473729)) (node (node (lf 8338730055520019054755) (lf 918839882200645672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 123158993305676) (lf 120410282221763) (lf 120410282221763)) (node (lf 129757540335786) (lf 720652912099065868) (lf 129757540335786) (lf 129757540335786)) (lf 3441009))) (node (node (node (lf 9740205152083120300038) (lf 425991) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 6936768500368374268044) (lf 9150593961442522431532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728707) (lf 134702523695130) (lf 1728707) (lf 1728707)) (node (lf 1007675) (lf 101165807894560) (lf 1007675) (lf 1007675))) (node (node (lf 14026940553) (lf 981870486713860124) (lf 14026940553) (lf 14026940553)) (node (lf 12685107357) (lf 900822184887795766) (lf 12685107357) (lf 12685107357)) (node (lf 123160269373646) (lf 134705745166440) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277089) (lf 104465953390654) (lf 3277089) (lf 3277089))) (node (node (lf 8117414157133615939732) (lf 8486511165991677591580) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736542807803314182) (lf 119859250413626) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608643239) (lf 1071957875511640072) (lf 128108608643239) (lf 128108608643239)) (lf 3244363)) (node (node (lf 125355869642884) (lf 1117004865827602472) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124497688531386380) (lf 126458065109076) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927727) (lf 7010456383720266088468) (lf 7449927727) (lf 7449927727)) (lf 3219847))) (node (node (node (lf 42334217805837) (lf 918836583665713163) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 442420) (lf 1450033) (lf 1450033)) (node (lf 1728711) (lf 1103475378200330276) (lf 1728711) (lf 1728711)) (node (lf 17248821441) (lf 1044936279626416164) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537312389) (lf 1008892084880834588) (lf 10537312389) (lf 10537312389)) (node (lf 1573055) (lf 13422362678) (lf 1573055) (lf 1573055)) (node (lf 1153045214564942032) (lf 1103509465611436106) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375405) (lf 999913478834339920) (lf 3375405) (lf 3375405))) (node (node (lf 53330676293649) (lf 1116987273641295912) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933703852103) (lf 8265096213702441074752) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274569) (lf 5903624713299868942348) (lf 7047274569) (lf 7047274569)) (lf 3539285)) (node (node (lf 22542605918217) (lf 1117018059967332392) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 136354743648356) (lf 5436465223) (lf 5436465223)) (node (lf 1007735) (lf 7674593213570546450452) (lf 1007735) (lf 1007735)) (lf 85771235541020)))) (node (node (node (node (lf 1597579) (lf 125351036780555) (lf 1597579) (lf 1597579)) (node (lf 12550774955) (lf 7084387488397454164012) (lf 12550774955) (lf 12550774955)) (node (lf 6510223439) (lf 666609718516678668) (lf 6510223439) (lf 6510223439)) (node (lf 1108019663920054450) (lf 828750302701420570) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 385041) (lf 13691347020) (lf 385041) (lf 385041)) (node (lf 29140480991253) (lf 1008916274136809524) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066955) (lf 134701315194918) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 8560226090190170095654) (lf 3326217) (lf 3326217))) (node (node (lf 85232590831888008332066826) (lf 9150422815860589019164) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602264933595545760) (lf 16643981366) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 693629115311538184) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 936857580050448454) (lf 3522871) (lf 3522871))) (node (node (lf 6644080675) (lf 125351036895272) (lf 6644080675) (lf 6644080675)) (node (lf 127557309112518) (lf 119860189937736) (lf 127557309112518) (lf 127557309112518)) (node (lf 1117020816129425608) (lf 7305604284502109274124) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 3624304651) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 8412634126500250615852) (lf 97318390292645) (lf 97318390292645)) (node (lf 941365585509941392) (lf 1103512759985618956) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2039929) (lf 855768596159643674) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 1117018061242564708) (lf 2214731785) (lf 2214731785)) (node (lf 11585104749883086422042) (lf 1026940568519524404) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832803997) (lf 134701986283568) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 7305766433879904206896) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397525) (lf 112160655638556) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530505150531) (lf 8486421110491804434490) (lf 55530505150531) (lf 55530505150531)) (node (lf 1099008067021611172) (lf 828759097586614280) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3178821)) (node (node (lf 29140078370853) (lf 1026926274868150312) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698537163) (lf 136353133035596) (lf 14698537163) (lf 14698537163)) (node (lf 893005) (lf 828759097855049740) (lf 893005) (lf 893005)) (lf 3539313))) (node (node (node (lf 109960827576452) (lf 112159514787894) (lf 109960827576452) (lf 109960827576452)) (node (lf 8707709974640019669132) (lf 126455380754476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 1103472079396962336) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105581) (lf 936836688792551456) (lf 2105581) (lf 2105581))) (node (node (lf 7674638256168252833928) (lf 1116978477548240924) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564735) (lf 1026922976333217846) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 134703462531140) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 111063023042628) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 9150611967044938924060) (lf 2214846491) (lf 2214846491)) (node (lf 13490512067) (lf 123157785346106) (lf 13490512067) (lf 13490512067)) (node (lf 135805324288199) (lf 74772696825864) (lf 135805324288199) (lf 135805324288199)) (lf 3457357)) (node (node (lf 56628003282983) (lf 1026937269984591912) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724082829) (lf 9150593986731289870426) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976913) (lf 693635712381304852) (lf 7449976913) (lf 7449976913)) (lf 3441021))) (node (node (node (lf 81000834017453136398098442) (lf 12482723851) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288703017) (lf 954865381221548084) (lf 3288703017) (lf 3288703017)) (node (lf 2023623) (lf 1103486373316771876) (lf 2023623) (lf 2023623)) (node (lf 3195139) (lf 828759099599880230) (lf 3195139) (lf 3195139))) (node (node (lf 116558702747780) (lf 10469408796) (lf 116558702747780) (lf 116558702747780)) (node (lf 175926223028272) (lf 1008922871206674486) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564843680) (lf 1103509466014089296) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3506477) (lf 127555697705048) (lf 3506477) (lf 3506477))) (node (node (lf 10625756967207516225552) (lf 105557411659816) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166964745) (lf 8265123235300205346880) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032805) (lf 6493920523659648335884) (lf 8121032805) (lf 8121032805)) (lf 3277145)) (node (node (lf 57727112241161) (lf 16643981352) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989323) (lf 134705744666728) (lf 6375989323) (lf 6375989323)) (node (lf 1007715) (lf 7674638249566820237332) (lf 1007715) (lf 1007715)) (lf 918820090991050763))))) (node (node (node (node (node (lf 548869) (lf 1008892087766876188) (lf 548869) (lf 548869)) (node (lf 10920940892388331929636) (lf 1008900880973856812) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14027448523) (lf 1103472077786349576) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 1044936278552674324) (lf 679987) (lf 679987))) (node (node (lf 112711552868493) (lf 12885426187) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995944592) (lf 900825483422728244) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769417) (lf 1103509463061299236) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 891813892429758502) (lf 3350935) (lf 3350935))) (node (node (lf 1515681) (lf 1008892084880850972) (lf 1515681) (lf 1515681)) (node (lf 106115691389105) (lf 1008926169741606966) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024067) (lf 1103509466953613406) (lf 6913024067) (lf 6913024067)) (node (lf 3260721) (lf 909831584239665214) (lf 3260721) (lf 3260721))) (node (node (lf 106113677893777) (lf 123151745187880) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333745221) (lf 9150593972437638709312) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731139051561) (lf 7453151215494289850380) (lf 57731139051561) (lf 57731139051561)) (lf 3473755))) (node (node (node (lf 1409359877) (lf 94561490010123) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 8043645201829859950636) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223433) (lf 747674511809495052) (lf 6510223433) (lf 6510223433)) (node (lf 958517) (lf 720660608680460314) (lf 958517) (lf 958517))) (node (node (lf 647215) (lf 1117009265149542484) (lf 647215) (lf 647215)) (node (lf 1396149973036711974) (lf 1008918473160097844) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 999920078253867162) (lf 1103490771766001706) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293453) (lf 1044936280029069354) (lf 3293453) (lf 3293453))) (node (node (lf 981886983818403978) (lf 8412580074508629049372) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4765294659) (lf 8412580091001303466042) (lf 4765294659) (lf 4765294659)) (node (lf 59930162274341) (lf 6125057697579801018376) (lf 59930162274341) (lf 59930162274341)) (lf 3506491)) (node (node (lf 12013838499) (lf 918836583665713192) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 126457259802696) (lf 1663051) (lf 1663051)) (node (lf 15906463915) (lf 6493974566855176880140) (lf 15906463915) (lf 15906463915)) (lf 3539301))) (node (node (node (lf 319495) (lf 116553870114827) (lf 319495) (lf 319495)) (node (lf 130303739125901) (lf 8265096202707324796972) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 134702523645972) (lf 6107603027) (lf 6107603027)) (node (lf 136905775456441) (lf 6493992592248802672672) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5436219409) (lf 85765396955164) (lf 5436219409) (lf 5436219409)) (node (lf 102816351084699) (lf 15033172020) (lf 102816351084699) (lf 102816351084699)) (node (lf 1576312652513886286) (lf 16443179076) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3391773) (lf 7674737344151785357360) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230797) (lf 116558702215196) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926090784102505085681668) (lf 8412670162993851039802) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391780423) (lf 8560081958509419560968) (lf 65428391780423) (lf 65428391780423)) (lf 3211591)) (node (node (lf 88255274378863047984037892) (lf 954873077803057192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 8412724220483030745172) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941733) (lf 101164465717260) (lf 1941733) (lf 1941733)) (lf 3408249))) (node (node (node (lf 614411) (lf 125351036895243) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 112155286749236) (lf 7449485359) (lf 7449485359)) (node (lf 134155184283858) (lf 1103490771094913056) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007229) (lf 8560036937906308562980) (lf 2007229) (lf 2007229))) (node (node (lf 46732801122323) (lf 9150359765465805717532) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356211743) (lf 1008911876090232886) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401054597152) (lf 134705744511044) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522857) (lf 936857586492899398) (lf 3522857) (lf 3522857))) (node (node (lf 6375858207) (lf 94561490010152) (lf 6375858207) (lf 6375858207)) (node (lf 15503777987) (lf 8265042170506912530496) (lf 15503777987) (lf 15503777987)) (node (lf 9076843046387410583718) (lf 8191246156226359771144) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244369)) (node (node (lf 88859811120682653817520134) (lf 1026940568519524392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 990906280989769868) (lf 8486529217773582450784) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7315529777) (lf 720657308803399700) (lf 7315529777) (lf 7315529777)) (lf 85771235328007)))) (node (node (node (node (lf 548883) (lf 10469212171) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 11543150636) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1103486371437723656) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 7674755343157132083220) (lf 2007251) (lf 2007251))) (node (node (lf 112711552966797) (lf 13422362635) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 1008911876090232884) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987481672) (lf 792724802137096230) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3547567) (lf 999900283486847014) (lf 3547567) (lf 3547567))) (node (node (lf 12416360585) (lf 7084387479601361141788) (lf 12416360585) (lf 12416360585)) (node (lf 106115557171377) (lf 1035951066443415606) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789635) (lf 5903588682303826657288) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 936857579513495620) (lf 3424565) (lf 3424565))) (node (node (lf 15100813457) (lf 426024) (lf 15100813457) (lf 15100813457)) (node (lf 48933703852041) (lf 136352327729216) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500509225) (lf 8559955859918876213260) (lf 66527500509225) (lf 66527500509225)) (lf 3211615))) (node (node (node (lf 2483134469) (lf 918828887084204043) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 9150449846254446313516) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085573321) (lf 76974068891660) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023543) (lf 7674611231267590848538) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 1026940568519524363) (lf 1695883) (lf 1695883)) (node (lf 1396180759832092710) (lf 13690830900) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 14832853205) (lf 134702523875376) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 891813893100847152) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 7822320292945868685340) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 7822320309438543102010) (lf 5570617411) (lf 5570617411)) (node (lf 107598678076771388835266596) (lf 6494001586253917896712) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375425)) (node (node (lf 15235080355) (lf 1026922976333217832) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 119860458373196) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857723248842) (lf 7305631306099873546252) (lf 130857723248842) (lf 130857723248842)) (lf 3285391))) (node (node (node (lf 9740205138888510980100) (lf 123154631229492) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511117) (lf 8265123224305089069100) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698586323) (lf 1103509461987557396) (lf 14698586323) (lf 14698586323)) (node (lf 1121531563521933496) (lf 855785095008075808) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14026940557) (lf 900805692213231644) (lf 14026940557) (lf 14026940557)) (node (lf 846779546229620890) (lf 15435874356) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195727) (lf 16443179096) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 891817192172601406) (lf 3178785) (lf 3178785))) (node (node (lf 121506572181645) (lf 9150566931048665137180) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 8265123232001670463546) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118569510) (lf 936849886690279432) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3342663)) (node (node (lf 125355869642914) (lf 13422362664) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388872717) (lf 8486529211176512684116) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 6125012668180596998164) (lf 15906676909) (lf 15906676909)) (lf 3506553))) (node (node (node (lf 1663115) (lf 1138742) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 125351036895284) (lf 4228243495) (lf 4228243495)) (node (lf 134155184283796) (lf 1103503965234642976) (lf 134155184283796) (lf 134155184283796)) (node (lf 1153055660864929980) (lf 855785095276511268) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 10182836931262867980292) (lf 864776894657495068) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12886466746) (lf 954873077803057206) (lf 12886466746) (lf 12886466746)) (node (lf 141302345490593) (lf 1103503967784779846) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260715) (lf 111063023157322) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293663) (lf 1008900880973791272) (lf 53330676293663) (lf 53330676293663)) (node (lf 44535120453701) (lf 8486421113790339317824) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755045) (lf 8560226073697495678984) (lf 66527500755045) (lf 66527500755045)) (lf 3424597)) (node (node (lf 1884327) (lf 1035951066443415592) (lf 1884327) (lf 1884327)) (node (lf 1062970472298815628) (lf 136354475212896) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1657385143260282928) (lf 7674584206371291693076) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 85765396856843)))) (node (node (node (node (lf 1335429) (lf 105557411561483) (lf 1335429) (lf 1335429)) (node (lf 10994520702000933650442) (lf 1026915279751790636) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040714439) (lf 134699301928968) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 8781587009179482718228) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980976582794) (lf 1026932871938015243) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959873587) (lf 12885426228) (lf 3959873587) (lf 3959873587)) (node (lf 12765696389844703002650) (lf 1103490771497566246) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227913) (lf 936839987327434790) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 8043618171436002656284) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197630113) (lf 1117018059967332406) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 7674512142180183867400) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 999913472794427460) (lf 3359031) (lf 3359031))) (node (node (lf 1335331) (lf 116553870131240) (lf 1335331) (lf 1335331)) (node (lf 114912455614601) (lf 9150539933640156676168) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899593) (lf 828747003226963980) (lf 136904835899593) (lf 136904835899593)) (lf 3408225))) (node (node (node (lf 4630814725) (lf 1026915279751708683) (lf 4630814725) (lf 4630814725)) (node (lf 11068532859376786292748) (lf 9150485875051465343020) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123709085524113) (lf 936825696562053132) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130791) (lf 936849887898239002) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 1026943867054456843) (lf 2214731789) (lf 2214731789)) (node (lf 34638576050203) (lf 1117009263874179124) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 1103496269726875696) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 1044936280431722544) (lf 3178773) (lf 3178773))) (node (node (lf 1279039888305635340) (lf 9150485866255372320796) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161633475) (lf 9150485882748046737466) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 7674593206973476683784) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3506497)) (node (node (lf 1351717) (lf 954868679756480552) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 9150611993433217990732) (lf 13758980291) (lf 13758980291)) (node (lf 130857051963562) (lf 828753600296828940) (lf 130857051963562) (lf 130857051963562)) (lf 3457393))) (node (node (node (lf 9731907717) (lf 425995) (lf 9731907717) (lf 9731907717)) (node (lf 8707709976289488486564) (lf 123156845821996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 909811795379175450) (lf 14698569923) (lf 14698569923)) (node (lf 1007725) (lf 1044936279357980704) (lf 1007725) (lf 1007725))) (node (node (lf 11879587985) (lf 1008892084880736284) (lf 11879587985) (lf 11879587985)) (node (lf 12953559213) (lf 954865381221548086) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 134706147819630) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 1044939579503476798) (lf 3309861) (lf 3309861))) (node (node (lf 8117414157133615939724) (lf 9150593952646429409308) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736546106405347334) (lf 8412724206189379584058) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805726957799) (lf 855758701897170952) (lf 135805726957799) (lf 135805726957799)) (lf 3293515)) (node (node (lf 1368103) (lf 13690830888) (lf 1368103) (lf 1368103)) (node (lf 12249124496039062568972) (lf 136353669906516) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1648378493358686254) (lf 693635711039127572) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3375485))) (node (node (node (lf 80999653353768227677749252) (lf 954865381221548043) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189365801) (lf 864793387331960884) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577716423) (lf 1103478676735262756) (lf 16577716423) (lf 16577716423)) (node (lf 141303889002688) (lf 8560226089090658467876) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14295474325) (lf 1026906483658752028) (lf 14295474325) (lf 14295474325)) (node (lf 1564858) (lf 1026932871938015286) (lf 1564858) (lf 1564858)) (node (lf 1013431976714698912) (lf 114357464399952) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391789) (lf 1044949475108126800) (lf 3391789) (lf 3391789))) (node (node (lf 10625612834976808796176) (lf 11543085096) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729796874311) (lf 8412670166292385923136) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274537) (lf 6051198665889813790732) (lf 7047274537) (lf 7047274537)) (lf 3178841)) (node (node (lf 57727112241189) (lf 15301640232) (lf 57727112241189) (lf 57727112241189)) (node (lf 6376005711) (lf 136354877866086) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 7674611227969055965204) (lf 974947) (lf 974947)) (lf 837755296490422279)))) (node (node (node (node (lf 1597603) (lf 126453166161960) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 8043618180232095678508) (lf 12550758563) (lf 12550758563)) (node (lf 53331750395977) (lf 1103463281961631756) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 7010483408616565243930) (lf 2007157) (lf 2007157))) (node (node (lf 647185) (lf 981901273039798283) (lf 647185) (lf 647185)) (node (lf 1387172460461703204) (lf 1117002666804314164) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066907) (lf 1103509463195516966) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 1044926379995103270) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 102265050841116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9445602264933595480224) (lf 7379562422871689527354) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 59930430972003) (lf 720650711733633032) (lf 59930430972003) (lf 59930430972003)) (node (lf 3359035) (lf 8191291226307494019142) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 136347495350312) (lf 2886000675) (lf 2886000675)) (node (lf 114362699792520) (lf 9150593976835685220424) (lf 114362699792520) (lf 114362699792520)) (node (lf 136355080093896) (lf 7453178237092054122508) (lf 136355080093896) (lf 136355080093896)) (lf 3391845))) (node (node (node (lf 10000375941) (lf 102258474123275) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 8486421102795223040044) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322190992) (lf 1103472078591655956) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13872496543863466164312) (lf 855768597501820954) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3288473609) (lf 15301640203) (lf 3288473609) (lf 3288473609)) (node (lf 103916399583387) (lf 14630469684) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832738461) (lf 96765278355504) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 855780692129726512) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397517) (lf 8265096193911231774748) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412161093) (lf 9150503897146556252218) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 792708305771692040) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 55528357437477) (lf 1035933474257109032) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698504387) (lf 8265123246295321624660) (lf 14698504387) (lf 14698504387)) (node (lf 892973) (lf 855785093665898508) (lf 892973) (lf 892973)) (lf 3359091))) (node (node (node (lf 1138699) (lf 116553870131211) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 136350985551916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308436063486623812) (lf 1103473178908606496) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2105565) (lf 7674737335355692335136) (lf 2105565) (lf 2105565))) (node (node (lf 1812111379) (lf 10469310492) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244535) (lf 1116994970222805046) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287299617) (lf 134704133701700) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 114361557975108) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 125354795368476) (lf 4228128799) (lf 4228128799)) (node (lf 13893181639) (lf 9150611983537613340730) (lf 13893181639) (lf 13893181639)) (node (lf 128108608413863) (lf 999873890375729160) (lf 128108608413863) (lf 128108608413863)) (lf 3490125)) (node (node (lf 56628540153895) (lf 1035944469373550632) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793849485) (lf 123159932829786) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449944145) (lf 6125039689778361270292) (lf 7449944145) (lf 7449944145)) (lf 3473789))) (node (node (node (lf 81000834017453136196747268) (lf 12483387450) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4362477613) (lf 981886979388424244) (lf 4362477613) (lf 4362477613)) (node (lf 135254830104774) (lf 134701180813348) (lf 135254830104774) (lf 135254830104774)) (node (lf 3227907) (lf 792724799788285990) (lf 3227907) (lf 3227907))) (node (node (lf 1319061) (lf 837755296490635292) (lf 1319061) (lf 1319061)) (node (lf 175926223028256) (lf 1026937269984591926) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214430625952) (lf 1103512764549021776) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3522861) (lf 130854232637528) (lf 3522861) (lf 3522861))) (node (node (lf 10625756967207516209168) (lf 109955995041832) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 57729259986953) (lf 8412697187890150195264) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258185) (lf 828743704692031500) (lf 7047258185) (lf 7047258185)) (lf 3342681)) (node (node (lf 26940786647049) (lf 94561624293420) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 1103458883646619656) (lf 7449731147) (lf 7449731147)) (node (lf 1007699) (lf 792714904183635988) (lf 1007699) (lf 1007699)) (lf 954848892238331932))))) (node (node (node (node (node (lf 155655) (lf 1026906483658555403) (lf 155655) (lf 155655)) (node (lf 10920940888539839889416) (lf 1026915279751774252) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14027448519) (lf 1103473177297993736) (lf 14027448519) (lf 14027448519)) (node (lf 111830139851395718072385586) (lf 855765298966937620) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 95118293049477) (lf 12886040640) (lf 95118293049477) (lf 95118293049477)) (node (lf 12886352044) (lf 918839882200645684) (lf 12886352044) (lf 12886352044)) (node (lf 1549291054346960968) (lf 1044925281758674980) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3449251) (lf 909828290939273254) (lf 3449251) (lf 3449251))) (node (node (lf 1515657) (lf 1026906483658768412) (lf 1515657) (lf 1515657)) (node (lf 141300197744825) (lf 1026940568519524406) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913024035) (lf 1103512766159634536) (lf 6913024035) (lf 6913024035)) (node (lf 3309873) (lf 936853182003937342) (lf 3309873) (lf 3309873))) (node (node (lf 123705863938193) (lf 125351036878888) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166948361) (lf 123158187999296) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032777) (lf 7674512144379207122956) (lf 8121032777) (lf 8121032777)) (lf 3490139))) (node (node (node (lf 2483101701) (lf 94567328546860) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 8265006130714777223212) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 1103473177566429196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 738675007189975066) (lf 2040053) (lf 2040053))) (node (node (lf 81605370723245044590002182) (lf 14227767307) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 1026932871938015284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253801626) (lf 909820591472197674) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326221) (lf 855777393594843178) (lf 3326221) (lf 3326221))) (node (node (lf 119859250946186) (lf 8486367050803601473564) (lf 119859250946186) (lf 119859250946186)) (node (lf 5033730115) (lf 8486367067296275890234) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280644) (lf 6493992579054663139336) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522875)) (node (node (lf 15235063971) (lf 954865381221548072) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 136352864600136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878251) (lf 828750301761896460) (lf 16040878251) (lf 16040878251)) (lf 3457383))) (node (node (node (lf 581639) (lf 116557561364532) (lf 581639) (lf 581639)) (node (lf 103915728511141) (lf 8412670155297269645356) (lf 103915728511141) (lf 103915728511141)) (node (lf 5704933443) (lf 101165002874900) (lf 5704933443) (lf 5704933443)) (node (lf 141303956185273) (lf 828753601639006240) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9731940489) (lf 85765531172892) (lf 9731940489) (lf 9731940489)) (node (lf 855787295844221098) (lf 1035953265466703924) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913153249393756454942) (lf 134703463465030) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440925) (lf 936845485422542896) (lf 3440925) (lf 3440925))) (node (node (lf 88521223348365) (lf 8265123215508996046876) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 8486457139288823463994) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 855785093397463048) (lf 61029808136231) (lf 61029808136231)) (lf 3227975)) (node (node (lf 125905692565667) (lf 1008916274136809512) (lf 125905692565667) (lf 125905692565667)) (node (lf 59928551710789) (lf 8486511196778003169364) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941709) (lf 1044936278015803404) (lf 1941709) (lf 1941709)) (lf 3424633))) (node (node (node (lf 1155211) (lf 125353654517814) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 116553870131252) (lf 3154468903) (lf 3154468903)) (node (lf 1098999269653364884) (lf 1103496268653133856) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1941725) (lf 828759099465662500) (lf 1941725) (lf 1941725))) (node (node (lf 46731190509573) (lf 94568469331996) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638576148527) (lf 1026926274868150326) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212113) (lf 134706147213380) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162411) (lf 108863999901766) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 864785690750451752) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 9150485886046581620800) (lf 15503843527) (lf 15503843527)) (node (lf 9076870067985174806694) (lf 8560181037701221892104) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342673)) (node (node (lf 1368226) (lf 1117012562409111592) (lf 1368226) (lf 1368226)) (node (lf 1062963875027697804) (lf 9150612004428334268512) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7047094321) (lf 7305631310497920057364) (lf 7047094321) (lf 7047094321)) (lf 85764591550471)))) (node (node (node (node (lf 548899) (lf 10470121500) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 837764092583657516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 134699301765128) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 936830092259754004) (lf 2007219) (lf 2007219))) (node (node (lf 6346382602072256233604) (lf 13422911560) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 1026926274868150324) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 134702523793446) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 1044936279760633894) (lf 3383707) (lf 3383707))) (node (node (lf 12416458889) (lf 7379535384781250838556) (lf 12416458889) (lf 12416458889)) (node (lf 106115557105825) (lf 1117015860944044086) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789603) (lf 630578720528236552) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 108857557303364) (lf 3473717) (lf 3473717))) (node (node (lf 15101075617) (lf 102258474139688) (lf 15101075617) (lf 15101075617)) (node (lf 57729796874249) (lf 9150503904843137646664) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835916005) (lf 8781316788803793485836) (lf 136904835916005) (lf 136904835916005)) (lf 3277151))) (node (node (node (lf 4630618117) (lf 954857684640038923) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 105564659515436) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085556937) (lf 1103490769752735756) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 7674638252865355120666) (lf 8121147495) (lf 8121147495))) (node (node (lf 13825605770) (lf 1117012563684425818) (lf 13825605770) (lf 13825605770)) (node (lf 16711688377) (lf 981901273039798324) (lf 16711688377) (lf 16711688377)) (node (lf 14832853197) (lf 101166881923120) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 936849889374634032) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 8265042150715703230492) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 8043681238323460374586) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304034852) (lf 828753600028393480) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3408193)) (node (node (lf 12013887651) (lf 1116994970222805032) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 8412724216084984234060) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857723248810) (lf 7453205258689818394636) (lf 130857723248810) (lf 130857723248810)) (lf 3309935))) (node (node (node (lf 79791760605864921497911300) (lf 125351036878859) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577741) (lf 119858310889516) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 1103469879971020826) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410180968632) (lf 101165807730720) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10805715081) (lf 918820090991149084) (lf 10805715081) (lf 10805715081)) (node (lf 12953559227) (lf 16643981364) (lf 12953559227) (lf 12953559227)) (node (lf 15101321423) (lf 12349038680) (lf 15101321423) (lf 15101321423)) (node (lf 3211553) (lf 909831590682116158) (lf 3211553) (lf 3211553))) (node (node (lf 6936696433977169445004) (lf 119857237147676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027628456416746422278) (lf 8412697184591615311930) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407277777123) (lf 101164197281800) (lf 131407277777123) (lf 131407277777123)) (lf 3162443)) (node (node (lf 1026915284114751620) (lf 954875276826345512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551661581) (lf 9150611997831264501844) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 6493947549655459119124) (lf 15906480301) (lf 15906480301)) (lf 3539321))) (node (node (node (lf 1155085) (lf 864793387331960839) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 126450682740788) (lf 7449468967) (lf 7449468967)) (node (lf 14967005383) (lf 1103509462792863776) (lf 14967005383) (lf 14967005383)) (node (lf 17249018081) (lf 936849888569327652) (lf 17249018081) (lf 17249018081))) (node (node (lf 10182981046450943836164) (lf 900805692213329948) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12886466746) (lf 1008916274136809526) (lf 12886466746) (lf 12886466746)) (node (lf 123709890896033) (lf 1103509465343000646) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309867) (lf 1044946176573243466) (lf 3309867) (lf 3309867))) (node (node (lf 53328528777233) (lf 1026915279751708712) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933166964805) (lf 9150503900445091135552) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273498665) (lf 1044909887320686600) (lf 57731273498665) (lf 57731273498665)) (lf 3473749)) (node (node (lf 15436406946) (lf 15033172008) (lf 15436406946) (lf 15436406946)) (node (lf 1695823) (lf 9150621013826612281444) (lf 1695823) (lf 1695823)) (node (lf 1657385142991847472) (lf 738671708655091732) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 85771235524636)))) (node (node (node (node (lf 1597573) (lf 116553870016523) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 1116987273641377836) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 1103509461182251016) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 6125039693076896153626) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980775231620) (lf 1117004867103031372) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550824099) (lf 954873077803057204) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844702937114) (lf 1103496269055787046) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260681) (lf 7674737338654227218470) (lf 3260681) (lf 3260681))) (node (node (lf 50031738740763) (lf 8264979100320919928860) (lf 50031738740763) (lf 50031738740763)) (node (lf 7121298999747529801888) (lf 15301640246) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859779) (lf 666607517547266056) (lf 1859779) (lf 1859779)) (node (lf 3408183) (lf 1044949469739221060) (lf 3408183) (lf 3408183))) (node (node (lf 2617548835) (lf 119852807667752) (lf 2617548835) (lf 2617548835)) (node (lf 128106595147913) (lf 116561655005256) (lf 128106595147913) (lf 128106595147913)) (node (lf 136355080093924) (lf 7010456379322219577356) (lf 136355080093924) (lf 136355080093924)) (lf 3440993))) (node (node (node (lf 9463472261) (lf 1116987274916986924) (lf 9463472261) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 109962706092076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008921229322191048) (lf 134699570364428) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2040055) (lf 101165405241370) (lf 2040055) (lf 2040055))) (node (node (lf 3288473613) (lf 15033171979) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909034) (lf 14227767348) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101304989) (lf 936845487771353136) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 1071957878195994672) (lf 3195157) (lf 3195157))) (node (node (lf 1279038238836817932) (lf 109961632350236) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235375299) (lf 109963645616186) (lf 15235375299) (lf 15235375299)) (node (lf 1099005867797004452) (lf 8560036922513145774088) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3522881)) (node (node (lf 29139809902627) (lf 981890277923356712) (lf 29139809902627) (lf 29139809902627)) (node (lf 14698520779) (lf 125358016593996) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 828755799320117260) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 13490004101) (lf 1138740) (lf 13490004101) (lf 13490004101)) (node (lf 8707655931444491223180) (lf 9150611975841031946284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 1103496268250480666) (lf 1744981) (lf 1744981)) (node (lf 208915397509228) (lf 855771896036704288) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14027071633) (lf 1026906483658653724) (lf 14027071633) (lf 14027071633)) (node (lf 12953559197) (lf 981886979388424246) (lf 12953559197) (lf 12953559197)) (node (lf 53332690018385) (lf 1103490773108179006) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 1071961177267748926) (lf 3162407) (lf 3162407))) (node (node (lf 8117414155484147122316) (lf 123155772080156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736546106338197510) (lf 8486511182484352008250) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407277777095) (lf 891787497708224520) (lf 131407277777095) (lf 131407277777095)) (lf 3342667)) (node (node (lf 56627600613411) (lf 981901273039798312) (lf 56627600613411) (lf 56627600613411)) (node (lf 12249124497688531337228) (lf 8412724223781565628506) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040911055) (lf 7305604288900155785236) (lf 16040911055) (lf 16040911055)) (lf 3391869))) (node (node (node (lf 81000833945388945089052676) (lf 981886979388424203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362477615) (lf 900822184887795764) (lf 4362477615) (lf 4362477615)) (node (lf 1827015) (lf 792723702625468452) (lf 1827015) (lf 1827015)) (node (lf 3162371) (lf 1044925280483475492) (lf 3162371) (lf 3162371))) (node (node (lf 14295408773) (lf 1035913683047710748) (lf 14295408773) (lf 14295408773)) (node (lf 1581121) (lf 13690830902) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 1103503968455868496) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440941) (lf 1071971072872398928) (lf 3440941) (lf 3440941))) (node (node (lf 10625756950164884652048) (lf 3624304680) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120453641) (lf 9150539929242110165056) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500754985) (lf 6124985642184786214924) (lf 66527500754985) (lf 66527500754985)) (lf 3211609)) (node (node (lf 26940786663433) (lf 1117019159478976552) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 134701181263908) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 765693306419363860) (lf 974931) (lf 974931)) (lf 837755296490422283)))) (node (node (node (node (lf 106663500660868) (lf 136348770959400) (lf 106663500660868) (lf 106663500660868)) (node (lf 837764100167843978) (lf 9150422824656682041388) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436448841) (lf 666609718919331852) (lf 5436448841) (lf 5436448841)) (node (lf 991349) (lf 720660607338283034) (lf 991349) (lf 991349))) (node (node (lf 385031) (lf 1008922871206674443) (lf 385031) (lf 385031)) (node (lf 1387172460461703188) (lf 13422362676) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245001371) (lf 1103512761730449446) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 855785095679164458) (lf 3195149) (lf 3195149))) (node (node (lf 120409073885339) (lf 7379562406379015110684) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445602264933327044768) (lf 7822284280641524072506) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 59930162520101) (lf 7305631303900850290696) (lf 59930162520101) (lf 59930162520101)) (node (lf 3391803) (lf 8560226107782356140102) (lf 3391803) (lf 3391803))) (node (node (lf 6644129827) (lf 442408) (lf 6644129827) (lf 6644129827)) (node (lf 1044949476249747592) (lf 123158724870216) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136355080077512) (lf 7674539165976971395084) (lf 136355080077512) (lf 136355080077512)) (lf 3424613))) (node (node (node (lf 11074117765) (lf 105557411659787) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059301) (lf 9150503889449974857772) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229322158224) (lf 1103473178103300116) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1693419988264583272) (lf 7674755346455666966554) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5435957257) (lf 15435874315) (lf 5435957257) (lf 5435957257)) (node (lf 105015911276715) (lf 1026943867054456884) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 1103509463866605616) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 891809487940780080) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 8412670146501176623132) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 112162668904506) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 7305703361494888349704) (lf 61029942616135) (lf 61029942616135)) (lf 3227973)) (node (node (lf 55528894308389) (lf 1116998268757737512) (lf 55528894308389) (lf 55528894308389)) (node (lf 8043708269824413548682) (lf 8412697198885266473044) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693645) (lf 101164465553420) (lf 7315693645) (lf 7315693645)) (lf 3391859))) (node (node (node (lf 106507) (lf 116557561364534) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 102258474139700) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486623764) (lf 1103478676466827296) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2105533) (lf 1044923081460219936) (lf 2105533) (lf 2105533))) (node (node (lf 1220629) (lf 7084324429206577840156) (lf 1220629) (lf 1220629)) (node (lf 35738356244527) (lf 12482723894) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457315920) (lf 114357464334404) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326247) (lf 12348751940) (lf 3326247) (lf 3326247))) (node (node (lf 6375612447) (lf 9150620974244193681436) (lf 6375612447) (lf 6375612447)) (node (lf 127007486189767) (lf 125356808634426) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 1044909887320522760) (lf 131407143297191) (lf 131407143297191)) (lf 3539277)) (node (node (lf 56628540203047) (lf 1117009263874179112) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301325) (lf 125358956118106) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449944113) (lf 6493974571253223391252) (lf 7449944113) (lf 7449944113)) (lf 3506557))) (node (node (node (lf 95117487743109) (lf 954868683447631936) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362477609) (lf 1008908577555300404) (lf 4362477609) (lf 4362477609)) (node (lf 53332287332425) (lf 1103490771363348516) (lf 53332287332425) (lf 53332287332425)) (node (lf 3252619) (lf 8560081975002093977638) (lf 3252619) (lf 3252619))) (node (node (lf 1220745) (lf 864776894657511452) (lf 1220745) (lf 1220745)) (node (lf 175926222913568) (lf 1035944469373550646) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 134705073340504) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 1044957171689521246) (lf 3178801) (lf 3178801))) (node (node (lf 10805813393) (lf 112155286732840) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852101) (lf 119859653066816) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258153) (lf 7010429357724455305228) (lf 7047258153) (lf 7047258153)) (lf 3359067)) (node (node (lf 57727649128485) (lf 864785690750517292) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989319) (lf 1103463281693196296) (lf 6375989319) (lf 6375989319)) (node (lf 1007667) (lf 855785094202769428) (lf 1007667) (lf 1007667)) (lf 981870486713761803))))))
set_option maxRecDepth 524288 in
private def p31540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14de31485368a7318a429c446d8c5611b2234c62b08d11196315846488d718ac235464d8c4e1932325c6270c95048e0348122824301a40904f5780763d5a7adc0d31eb5407e80f804aa0e3018406e812b023141be28b801ea0db1c3c37cc7b70df105461f084e8829f0544335814e8e03098c06082f905011ba638086e8a0d7134c834c45109510c7e06b843a862f0c7c32f83168eaf1cac3ab46bb8fa21aea833c05f016e08a40168074a0cb034414546af83420742053c0a70d5e1eb43c784c6a0c700ec02d50618826159a82fc6af014d41761cb805aa0b7036420380aea0b3036482bc409015d1b5e36b8078a0ab02bc06580d502b1414e3a186908d07010c0328683207541463dd904f8e721cdc17f504d878210ea0f0c26703c1412e3a287518fa61d423a3c06b015d1ab6021904a8d53029c35486ad0fa21f04348874720970134002834ea093032c05750478706109a822cff302f5410e0558288a083008c03c503f81560a2a81ec6950dd519fe05e83f90cfd40ee1f8804306560ddc1a85033a066029a81cc04306ee0d5281bc06d015d40d606480aea0671ab434a804e8d671acc053467f84060df4021867ea06309ec13e89c0a05f1aa405341d383a6078a3dfc7d90f7e181a816c6950e053f4600880a71fa219ea377c7910ddd1cfe3e0873ea057068c12c474d8e561d3236bc6d7014d40a601f8241204f068c0e546ab8d56029a812c025008602ec095804d0d6e03b2811d00b05fd40860658284a03f3fcc0ba501d808602cc03a804d20371a54350420f856a083a80cc063041d405e37187caa02b095412d901381960a2a38fc7d90e3d40463b3872b0d4d1a9637787910d49403e06a828a9fd7019c06582491fd540360c784fca0171f1c39850098c7e401e32b87c50fb21f5a802c70f0dc71edc371468b8d161dc2801c44109c11e063ec87808e5b18c431f82a703f20bea38ec71d0fc61cb4800c27f05f53e9e7d3871c8f8f1f243e346b18d62029a3b5c7d90ed53ffe3128291053d1a3e17d868f0e393ff6148829c9ff715b479f4fbf81923efa35bc6b70fa61a4a7fcc40b015d3fde20b84d28d0b031c3424ff18c4a0a447f84ff58422029c7e886e88dcf1f4437346db8f821b6a7f9c6d10d2b1f0434a4ff1853a3e7415c4fef8fc61c727f6c625053a3ebc31f469f8fa61a7a7a1c6070cae3d0c3de4feb807e023a7f0c063008a06747f082111fd31b647f3c7d30dd13f6e0228fe08dbb056c09680a700ee1b5e35487d10d391a160338037011d1a0e3a680a70d0a1aca33cc6d70dba19e434186910e963f6a7f2c6ad014d19fe05386a90d5a19e433f86910e8e3f6e7ed804e9fc71f043a34fe1833a078a7adc03b1eb51c063e987009fbf01b47eec405015d1c1e34187069fb700141a84fbf80ce051c7df4fd9837e28327ebc04b1f83029c7e086908d831eb43604fcb9f961b5a7eac7d10dad1af63e986bc8e871f443a14fd3814e1ab433f8747069d3f463e986aa9f9f1b340bb4fcd818205d40538fc10d99049603481249f971f443484fc98d9e3f1e3e986b69f8b1a0c36e4fc382020c820e9c6dd014e1a0c35841cd839a00540e941e1833a078237fc281014e1bfc7e0c7d10d513efe01e808e9f7b06840f347b58bd61a2634487b49f77005c00e81ca8fab1f5432b4fb981a20a227dbc41907c5049e03481269f03121421285871f011c6e31584b908c91a36346871a9f3b3e7438e4fb58c56192a0d5c1ab035a186a7c3c2d7097a3e1a345c68b0f993ece04183ec9f6304540994faf8f8a1c2e3ec870a9f5b09cc17d4fab81ae064a7d4cf69003d1a3e347872c9f4f1a3c39682fc9f4b0bf41548fa38e5a1c563f187149f43077474c4f9f8ed61f643ca470d82e20bf2233c62b089612ec07a84668d0f1c3417e86870e613e763f187089f370a7c7b5c6571ed61c32320c61f0c813e6614781dd054d1db63e4876c8eff1dfc3f186c29f2f1e1c3cd87249f2b1da47c9c7e30efd3e463bf87e30f853e3e0c484fc9f1b1a1c38c82a89f171b1c7c4c7c90e193e1e0c2808302a93e1616b866c9f07171c25783b707c53e0631e879789be11063e387c90f2d10de21b80ab088113be0d281a3059908fe0d1823f043d0de619784ee86eb0de46b483751ac5193e337864e86f3359c6b683791ac13dfe16882cc9efb02ac2694f7b8c6e1932394c7d10e513de616a866c9acf0e2c1b98d669eef18e41b44f7586d215442ad861a9ee702b400f4f718b723dbe310852f1edb195c3cf8f6b8f921f6a7b4c1a5034e186a7b3c6370c913d9620b80ae9ec712d41f44f618c6a19323c5c7d10f153d7e25a83ec9ebb28b41688b289eb70e6402d4f59881210fa7abc0d100b53d5606a8311051513c621387430fa21d82277c06d081a0efa274c4f109de19b2273c4e909ce19b27a7c4071e9d3d4e275840909a53d46203839506d13d3e1ca843e9e9b195c17d87d70fb21cba7a5c4bd05b219b27a4c4bd0cd93d1e2498f458cae1dfc7a1c7e30fa93d060d4821e9e7f187c31f85291e7b1f143cec7d90f393cee1198f398cae1be43db87dc9e6f12d43364f35885a10d40574f338c3e163424286429e63187c31886409e5f113c00f4f2d8b7a09f42f84f2b8ca60a5416e82b683df06a40f74f2984fa16f41194f2783ba081231ec61f0c793c9620f84251761) (ReplayFast.packedGroup 6 0xd3a8b4c48b0efb1df434d50e381ae03246c342ad87e60ddc8718354854b0a942fc82aca2cf12441d35165a03601d28b1c7990fb5420e0199082a2c30de48afc5c70b5d457601480251b01456e22d84868d6f0e1c22d804d0d6e03ba1f0c3e1087945660cc82272031021614182d50b9e021412c46e984be0a043749018a2af097c0cc822304214556200853f06a144fe206913ea2a70b0c10f51518196024a8a7cf890e61453625e808d02b1452e8a5898b0afe2b228a5c5890af6261a8a4c5010a51451e2598464a28b16543d55143889a11928a0c0cd087944fe1978368a27b1ef434485f0a27703340495139851e1c4c14e51378ee21f6a89ac4ad089a11aa899c76b0f3a149c300845ca2630d0c1ea512f80be018c11a512d8b7643d2895c44b08d144a61db90c6a24f1c847c48ffea24b086c7bf51238a1616b2890c4af076e128a88fc4b1023e129288ec7710f9a190288dc76d08bd44663e3845f0bee190288bc4210b760f4a88ac50f0a1a007a889c48108be037c0ac83ed02ce10642725111823e443e22884a4a21b0b44336510ba0160bf2884c187015d08d613e8234a20f03a409b51058ebe1bf411b5103843616ba880c6570be6190287fc7d505223fbc15d50fda00e18f287dc21b058d1e163ad8784a1f30a4415d50f580ca017c87a50f7a00e190287ac42107a543ce030805f21e305c409a50ef888a12623a5c2c305e90026022874b1fc63f147f2800903c540d60339034a1db12f47c382d7015e019c0aa50eb895e12a2874c175213201d2873c04103a143961a890e3a0a6013a870c0d720ad437e0988074a1bb18a40e850db8a2216b286cc0b7079200bc03c50d7896e056286ac02906e20d44869d0530099434601b8090a19f134422884a2a19b173c1f550cb893a048a27dc0ab0a22176227ac4fb0cba13d2864c075213205da863c4510956132c25150c582760482352c267033a1a92861c0b9005e0f3403c50958b8a4252860c0d9051142fe013804ea0df146483750bd897619b285dc3330662186a187c3052169052e0a5828b062a0c3c33650b9880e0da283dc44b08c9093e127907aa16f04346e04493888a124a85ac0d9051542ce1fa879a861b0c3433650b1809a42be80d8076a15b171c2d950ab9f460bea854c50b0a65429e06c843aa14b0ad40b08118a1471764850c5110b651c6e225871aa13f1374213509d864a0d3a84dc17700ee426634f86cea12f105c2ec50958a1616ca849c6b90d41424601180b30d490ade14882b6a11f0f3403b508d8046012a845c29d0e161cbc17d508989ba05da1efc40708710536066814d07be0242843c3070cd91ace3cd86b30d221d340278005069d421639e83c1068d3f3e3cd8fcea107116c07744ef89de072a840c695009d41fe3038708a0fb0c941a8507b87c2024a83cc5c904a941de39b865684af1054057425384ae19a412950758396069c2d950738ec2109a823c5c70cd941067b6852ca05f1c247c98492a04b0acc17b82eca03b1a540294ff18d2a012a7f0c5c904b11a9603a86a504213dee32b873705f93d9e0b1879a9acf1c5438447e3872e418a3f0c75d0fb51f7e222833d08b91f7611087008daf017c36b41d3808a074a36ec0b50db919fe032867e8d070fe43414679808e19e2107c063041d1f6605f90468faf037481247d380be40723e8c6271ef50dd62b483748f93017c82047c184ce3f823dbc6531fe11ebe02081ca8f5b0e346b3404f8086013a025c043009501460218050809b010c02640538086014a24bc651092d124e32884928a571884295452d8c4214b208cc061023101e602f807880fb017c03e421180c6084208dc06102350476030811c86a7011c1a94351808e0d4203ac05f00e90ea603283a8869f011c1a74357808e0d5a1aac04706a9079602281e483c701140f143a780ca0e9a1d5c065075501de02f807680f7017c03d42a18c4a0a8214fc625053d0a8e31282a288c7188c23144618c46118222fc62308bd0a76312829c842b018c10a463f8c3e18fa15bc653056d12663288498892b194424a42bb8ca60aea15cc6530571190e30f864288bb188c22e421380c6084a297c6210a5d149e31085268a53188429447ab8c4e3d9a38cc7c90e311e7e3e4879e8f4f1f643eb47598fb21d6237ac7d90de91b163ec86c48cfb1f0433e47798f821de235cc7c10d711e6e3e8902e8cef1f4433b474f8fa21eaa39cc7d10e9d1cde39c87368e4f1ce439347138e721c4a37ec7390df91b9639c86e48d971ce436547998f361e623c3c79b0f0d1dc63cd87708ebb1e6c3ae46c98f361b223d0c7b70f4d1d6e3db875a8f271edc3d046078fc6181a395c72b0f251df6395877c8ecf1cac3b347418e561d023c8c7910f5d1b563c886d48f1f1eb43c7477b8f5a1dea369c7ad0da519ee3e9867a8e7b1f4c39e46578fc2195a3edc7df0cad1f5e3eb86568f7b1f7432b46818fb6195a303c7bd0c0d004634080108cfb19f4008467b8cf6004233bc6770021407e05d8043203d078602281e0a0e3056c8384ffd8c4a3ff27dac6371f69193e313864e9ec3189c7b0423f80d608fa7a7c0d31e9d0efe03683be812f019c04b409380ce024a29ac6290a69087e035821e9e8301ac7a046498c4e1922048c0670121023e033808e812b019c04a45338c5214ca29dc6290a75)) (q (ReplayFast.packedGroup 6 0x473e16c91cd824e05528e5c1e9003202ba3bfc77f02694726167866c9ef319cc7bc51c78c060a828e2c5f70bf21e1a8e1c57b23861e4c29485f50c0618fc7d782a0a3871c3c3e582a10bf218fa8e0c5b908fe15f41a0913288b3180422c852ca37f1ec42f851bd82aa054c01e8092847f08fc84a51bb876e0faa7c6c5091f190f5e3de875b07ad46e616c85cf011a09628dbc5c1037a09e411c51b580da01ac85051b384e617aa8d8c1b51137189444d51af8f3e1eca8cfc1dd1d1d46662c48822a32f14248cac3610ac94476036806b103e15fc8d75119836a41de31286811f120a7283ac4bf09c541167528dc7044a3ad27c6c5910a653d0e0de852e9d9f14043108f429d3f00640f34e6da2c61382719c4b51c65393621784fc9c6701b40338e1d8b8e0faa6ffc77108b9378e25e83e89bc317642da4dd19bc237440968d7c9ba7059c0994dcb853e1c4c3e786409b5301b403590949b2f019c035825904a617344024d678a5222ce3c9870e915f0a3c14f487d85ae019c034887c914312cc236489b9ed63ff244bc7c511071c2c7fe48818c3e401c43fc5890c7d21f625b818902a921a62b4853490a3187c24087db0d021dc488c480f8ca2195a3f9c57f0a511fbe222845e8f0f117c14f831b8e261dca174c31b05d21fcc40782f50f0e466c405806700d21fbc71980fd1c991e1e15787871015203e3f982e906360bb44288787101d218e14582528a9f153c30d4851918602b4036806b2356196c4234787820a04043c347f390fa1fcc17488510ce2230a428c2e910a121863de86890bd11ed63da87bc90a3230c15791aa909b1ef43c985268fe71fcc43642e985d2199c425c06b015a01b4423d0a30b61210e12c880981520a2a402c013003207423fec87f0c7d17b63de86890bd91fe632987a68fdf019c0348dfe8f0f019c03487870fdd0ba6174884b11651e1e8ca8de3025e36a2174c84308da0c6c43e82e905da21b43c387f385ba221a3c3c787022a019c0348dd31b2e04c442888868f0f18c414a861f0ca601b403587fd0ff2111416e82a90e2e1efc3d384ff0b6e16ca174c84308da0c6c43e82e90ce6063c27e84f7097e203c08a88090f0e22a23f7d1971c391e1e08a861f0ca6111424184950f0e223c217889b0a3f16ec3ed42e990860c6c43e82e908da041428f8869020a11b48cf84811151147e3f988050ffa120428f82db1105147e3188295112d0ba6421846d063621f417487f31102045440442e985ee11b40338069108e041c28f811510121fbc450884d090603a46b88d11104e372c01180b3009a0ba482247ef822a18c423687ef1151217e38991989013019c034885f1bb51fbe240911d10c1147e31882950c3e194c40287fd0fde11142408f310f8a1c2c3df87a71ffa13fc2db851f036a14e4404484790c60b6c4348847022a019c0348e1b1b2a04c46e8486980d22014450884d022a03a46e848638c620a544348863100921a614a88690c621ff424088978552190443fc68d0f9d21a6318829510c7045415c8f8d0e4121860338069088a120422f885f9c4a04c46d0485b85223e6a425c06d00d241a2423c7fd0902220a421c31b002641ec07d48378046013480d87c8863721f4033806910d220dc43f88470636197432f8842908f21fc41b861f08ce21f432980ad00da019c035806905b60bb416b818121da22940a7815501be12c4423885f10c6216c43084450902117c3b887db0b7e425443348478c3e194c036806b052a18c44138847109a212c222848108be1da430384ff0b65209e3188295053e359c154431b904e0b5c0c0831a90ff019c03486670cd2210e0aa80fd02ad209e036861f08ce194c033806b1106209c16c825904b6229413981b5112e21fc6de8ecf198619b417d84bd0e5e3d3438583cb1ffa210a440c85f0902218a43fc87f09022202452c06700d212dc0c18154904f21b44438631052a019c035806905ba214474f8dbd0552059c38b8719029e1c2c39880df05f60a7c1128826912f225c240887f05ba217a44bc88105ba218a441c06b00d238dc75182b51da52146318829505ba3e9241bc86910fa2144334865f05b20b5c176883690d3019c03481050202053a41bc06d00ce004c03591ab10d2220c41b82dd1d3e36f411390751cd92146233887d0ca601b4033806910a2059c0c080fd020a0bb40ab865d097a46ac44b8869114a220c31182dd1b7a3b3c17e83cb20ed2146233806700d2053c0aa80df0202197425e84b12356225c45788a510a21114036806b1ffe1c443b88461068646be84a88baa35b1a2c22f51ab8c6e192a8d4c1310256367a8d3c0a90511469634487bca237446c34051a3a26e11728d0c6510f4d467e0338069232146763ce87a70bf614a28cdc6370ce2192a8ccc7cf0c7d465e6e981311b2d4656095812d1afd464e0978db29bff38cc6de812f1bfd39366de812d1c9946467018e37025e37124e2c9db139e0cfc4e2422f8c4a1c2c3d3822f054506c60d781b10c35463e0d081e8a31b036421e518b8a8e0d528c4c06507f61e6a8c3c0b7018234328c2c2c30241460e06a80aea3033b7c1c18ef0a2ff101c21d517d847645ee0d1821ea2f316e48a45177888a12528bac57b0a5e3cf679e863ea2e718c431e5171878a0f0c6c0516f84fa3d328b6c5eb22d71a243e550d3a1a6) (ReplayFast.packedGroup 6 0x2fc840519f896e473a864c0b52191466e06092429b5b02d46d646ad817e1ab28c5c05f23b5461e2dc91c2a2ff15dc8cf5179817605da156c0bf05591a0e05f86828fe716e43f9512f80ce49aa891c5c924b903be06e80eea22300b491c5105895e46ea1f0c0cd07c143d6200918aa11f02e484750df81b245fa84dc02b21bd083e134820e8fa7008c3e947e189621f8282ec3f124cd4036015909a9f7f12f490b4d93817a461a653c56b22f131562589110849f03341274c5181a241723e4c0b30f9130c62e291228aa7154c92d489f8cde46aa44ec03723a90abe157919a829b00f40a648338a8e19e23f0c11f094d1d7e08f84a50c320b32379c06100c643e21eac42109bd0f4e42a927f0b6e019402f80630b9217143f0865107a620c4456883303820d0c11b875f07a90f4e42a92890fc2314432985c90de649fc1e086690cb6019402f8063093e31546538c3107a6025494580c901960b0c18e48338b8a17242db805f00c620c4456889d0382441444f475f8dfa1d7a3f0c8550c4a16dc3f083d38b6e196c333885524fe4a24379805f00ca43d441983d30832403244fc06500be16dc93f83d3083243d441985c90cce196c030806309fa11b48a38fbf089a498c6ce85a51b251bce31285b7110a172437986570dfa44bc41c46f38b6e49fc37985c90b8a199c030806500be3144865929307aa4a1437d86c9101a22f409b834301be11ac45346f38b92221425f927f0c4a16dc030806500be1bcc897889f25061ef43ea875b1f2643d41ea849710660d0c418927d105d4a0e2e285b70ca2194c6288831023e4a0a379c4bf0c4a16dc03080650de61bf437c8f930cae4a3424b8c511162315608f887a98a30184032806318aa16946285289a5122152945c75f0eb61bf49455289a4fe199c32d85b700ca017c94a9289251e0f4a94ac5c50b9249fc2db883321ea4a4e3af86fd25094a4632888b0a51f106427952898ebe1bf4944528b8b924a2a946c6250ca61ef2945c6250b6e1ef432985c525054a262db85c90b8a4a12943c613058d4a1602f8063107222ac45e528380be018c43c88ab105522d60c784f69157070411b489f8b92171441a4833a4fe199c2db806500be018c2e485c5106622d40e082370dee1bcc37d8f891f261d741ea8343113e22ac23580df054522ae03080650886113424c88aaa4ff49fc2e58898a4ff22f494185c924fd4a0e2db806300be070411b92818dee3e2437e8625053a17fc32b527f8b8e20b23f9c1bf0fe549f62269146a1a715bc0de85c122911aa63ce86e080031aa4000800b21a549ee1df9094a4f316e429345378a1614da93bc5f122d6190a93ac0bd0cf149ce1928352a4e3033404a50e584461c0233cd0e50cf1491e02080faa327491c8c98e24a4db12cc235523181b2035427a4f1f8afa49b21bacf1f06e91eb678f8d6d0f5a35ba78fd2311e3d49be9368ba10b122722936c58b0b0e27ca4e1c3430682270a935c0c71ec949a601b839923a9434606390d0839f068c0e745158a2a007a933c32707860e9a932c55723bd498e09d8122a43b103c90e52618b8e145c1da85aca4bf18e42b0525d8436095292dc6110c16185492cc1ab03d1495e2df8526a4ab12f40ac52438262490a929c36d1ad5494609e8122a49f111422e4dad805636b2926c0df1141458e8b184e4a497127c09152498ea20ea2874c0b521d1491e098812b1b41491617f84e50f321cd26a4c36d1a91490e1148074a48309f417f523f8b72195a91ed0c70245426e098909aa4770904047509b816a01da077c02b025e03ba35fc6b90d7d36b6098909a9a4300ac05a8dac9a3f18542354d1d9a3a34841b68d1ea47308a403c43138a1214ca186c31306191a2e3458642a46f1c4c1515235a46a352c1c38ed8a46b0dec1b78d489f5f18fc7d7829ea46719cc179523186f60ddc1be8f22a45f0a8c916c8b30a5d48ae1bb8f129fb7099c7ed522986e60dbc6ac522798220dbc60752258896451a72dc85f115d396672c83771cb5488e0f98e6ea4430dac2cf4f218bf20a7a78fcf1f071a0e3c7904f1f9e360e4478f4d458a1214d269bcd451a6d487e2cf859d0a1214e290ec49f09a51b7603086dca1271c2c1514e2186e23b726d6c1312125366e6cd8e21025e36b26cdc1310256366a90dc44b097211aa90cc3b70b59485e2e7808d07d9485616982f0a4270cac1d34d198f8a3446385829c9a1b06fc7fe4d0b9a16344c684812d1a21342e6858d0d025e3462685c1310256342a849c077212603ba908d2091a954396007800321c947de16991f6a41f00a4026920d868e482e39e86929e8717047a1520986ee0e0c76c52078d221d0c1a752058b9a19b2901c45d0b7244da845c28f21154806385872f23ff09fc17f50d5864a43528fed17923f722cc14e51f98e7a0d126a2c1f11a89453616c914ca3ef12c408f8152a3eb1c2c14f51f3896219b28f8c31b1ffd47be0fb81f31ccd47b62e6853aa3d707dc75646ad8d2e1d241bb86ac8cf319e40f14fa582c23e928f4cfa305f9479e2588158a3cb0c941b7834e814b0d4405281e2a103109c8408764a3c71cfc3a951e19ee60da28efc41506d147762ae918ea3b7099405b8fe4893b127409351d98356079a7a4c2d31e910cde22983370c35475e24f8378a3ab031c02d51d3a216190a8e8cf3509e5))) (q (q (ReplayFast.packedGroup 6 0x17242d785b308220b640368259010202ba9ebc2d927ab0bcc16352878b92142c10d85b30b5e10441df93d3066a0de416c84d3250d2a8e9ea85bb25522a8a9eac61f21ee2af29e9c21b0a1617242d985af08224f3c81b53d18b9212dc7bc53cf85b202041418258a79b3e5424a53cb853611822b1c6390ac548b6916829ca793047c25453c7896e19bc0c184fca78b18d433785930c9110ce3378e4c885710cc21580aea74712045e8446b851e4e8c23553c389022ada9e0c4bb08d53c5678a8528a77f18e430d85158a2614529dec76908bd4eee08f82c8a7731884952538185a6047c9c053b788a6144c96453b58c423d329d9cf9322ed4ec639c869ca75f083479453ad8ada160c4f653ab863611829d4c0df08d94e9e0449254a74b1e7c65353a381be3e6a97ec1c125f94e4e0e09392a743044c0a9539f91661fca9cec5930f554bf697e8a0ca73709fc2bf85eaa7331e9c3979240a72f09fc2129050a72b1bf43d25051a0a217c29c7d38f05f546be8d785f0a52f470494b435986b20ce295cc42925714e4e14791baa723108489e4a25944a06f44db538f8d121cca9c6c45306b60ce29c5c27b0bd549de2c4827b24ed4e267e387448bdb09f42f65387837627a29c2c28d25b54e0e2e58532a7030bcc1644a2784fa17aa4b6d381144e09fc4b6538184fa09ec4dc4e6d890239b29bfc7cb0f4215228cac63923294df61b083a2a6f70a3c7cd46778cee1cec1a3525f86c2497a3cbc7970c814de62338ab6a20317dc8d150f7a2021c4c14e85ff0bf243da9bbc5ff05394dd65d9833d173d4dce2ce8532a6e302241f651cf8b1215c44f64ab5956a2f2c2428b96846709ec1194b0f961e11fc5784ab58902120c5cf4a9da39e2a74561847f1569473e9b891cf090a2a5a9b8ca9b09062ac29b7cafb09062bba9b3c06926cd4db69b182c6a6d718c43178b18a6d310842f4497d8b0e16244be51d58c3e47529b3c2c9059601ac9b1536580d201ac1655363852e007a9b0c06900ce055a7cdc6251f3544063e79100a6bf0b1c2d3861aa6bb161c321535b8bee12629acc0df1e39476e8ed8494a6af163c326531781ea4c5a95ec4430c0a4af29aac28d05394d4e0dd829ca6a3172c7c6534f8c52172c7a452bda57a11aa9a6c11309314d2e0dd92f0a61b194498653498f4e4d1e39782fea68b05c49a1d33d02714d062e885eaa4fb172c29c51fb84520a8a78ed27d0be617fc6e54d119e7e1f143018d109e2b17e48fd4d6b9e2a3c741b88d6aa67f424c321533d8c4a1b1c3658f890cae4cee2ff829ea67307040df896ca66f07040df8972a4fb187c93e53358c3e43da999ce8903ee353287ec61f21f94cc60b8900aa65f185c1635003a0061902996c1bd13194cae2c188dca65312b48a152d1837627ba93ed2d10d0217e493e5327837627aa992c0df08d54c8e256844d008211aa89cc62522714c8631287a6a63f070497f531d8b821e9a6ffc1bf21151e8e6ff87a2a63707040df8966a6330cd423e4fb3897a3eca98bc18102b121460748850a6131c4c98453158b7e0d0c8d1531388fe0d0422e531182ce13d2987c62f25a14c3622291a2a6170d0c89953098bf20a72983c74523c94c162408b0aa607048c980c2f305954bfe0dd89daa5fb06fc4ba4ffb8a0218bc7fd4a6f8c5e29ba7d6c2db1f594bee45982a28943128430d51a38c46468a68ccd191e614bae169811f25d5374e3648dd2a5f30a8c14f86050bf21184291863ea5ef18e41b0847ca5af18bc96b52f589024b42979c1c125e30a3c14e475f89620b4c3af5237a46e195a977d2e917d14bb60e082a2a5d71294306866ca27344e432b52e989024b9e07491c4a5cb00fc04852e382e23dea970c27304a947f624091c5a38a47f2943c47d05e64a1a96fc60508c14b760668090a5b706d414e52d980de097296bc56d0c7d4b5638887130ee2195c2fe8460a5a7476c23052d18c4a43da89bd13708c54b3e0918f7ea59b3db42944d19851e3462965c509259318e430d52c7880a10fa962cfff053e0a3c56d52c380da3cbc23244e1851a4aa2220c4e1088218f27c8cf9109314b0630f86211591487e90f853aa57f044c87c52a58b724a92889c4812226190a95ec0df053d4aee14782a0a57310c405752b782ce0bf295ac6270cde19b2959c453003d408e8118640a22712f43e287cd0ed61e6488952b18c72159a957c48317354ab6329885b8c4a216a7a2cf4521dd41fe147907f115d47f632087c50e161dac8fe52ab81ae10fa954cd190c854a9e2bd85eaa54b15ec8ea52a38f8a190a790c7a70d021f147c48f210c7d4a860b88138a53f14042b585b910993e567ca8460a42f485c22f529d81d20a8a94dc58f06254a6689b8460a52f1ec42f452958c6e11f2947cf890545424e84987c48f5b03a4947437586ea1eb2949d1330f894a3e0b888af229f453c17f500b85fe402c31f528ba302353a944c01703a14a16141825c9f3b43e47ce8ffca507442c798527f839214e293ecf89053d49ae30f86231569499e7c488aea4c711fc2408934a4bb11fc2408ba0a4b709fc89e52438f8a18f291cc0e908c6485e18d82a298db05c40994c6b98d6135c26e8c6ca3fb117c8edc605053d43fe32990fea3ab401c3214cff8c6229ca635cc6b09b633fa8e7c47f09022a728e1c17122c546ee2b591fca103) (ReplayFast.packedGroup 6 0x36ac0ff81f51cf536ae73381f91cc5313e27980d709ed308e31187a69843308c62781311841308e097812b184536666cc812f025636aa6cccd990262387a6e6cdcd1b05369e6d38d769b9f04b46e74ddd802e016a6edcd891bb604b46f54dd79baa04b46f24dcd9bce04b46eb4da79b9a04b46ee4d959b4e04ac6ca4bef86de116c49649f7825e386a4f8c9f117de27cc2b589f6a93f27cc4c581c112e552760dd81bd159145ae8b585f093e316242bd857113e1526e0df81bd13f92fbe2bf857517dd426605a8131201a42640be4e9f9d3e02ba025c02700955266013804c8e0b1b4c3825497804601d2a4ac2d702a9524e2ac81e8a923123c091548f8362087a816d02d0501012e0fe804aa91b1a5c3bd8486a917008c0265489852a0ae2a43c19904461ba2a42c19703c5520e3a086a6a9031734299547f85b217249f6547d8cde13f2844c0c3211151ee284858f0a6951e60d481e6979b2f945e6848117dd002e005800f03a551de81f85d8a13f0dcc84f547588060fdc26f54538b8a514aa39c04505553c561db90ea9a2334442fa8f149a23344431f54718cde1eaa289c51306ca1592a37c40f077d51b61de84a2a8d7157c1d0514187b64502a34c66f0c913e5e7cb8494a4eb098493a54678b8e3d22a32d0e1080e11f27eec06901ae3f72a31c327006a0042819c0432065193e327843ea8c30ffc8f2545f87f20cac1a7545d81ba056c08d50b1870e0f24858545b89b2057c8bc46b7804a1adaa2cc32506de515e22d8344a8ab033420283db0122005c1df54538a1616baa23d4470e5d4a5e21285b9252d51060ae9440a8a302f4027544f837e46eaa26c2df05f5512e28891028593047c30c82c8a8930b74a2154478e3e510aa22c0e9115d510e14882b8a88302ec0ba8ff3009950fe99484d2a007059c2409002a2d745ac31f543d9a5e151c6a551ada35a18f2153c29505ba0a9a87dc2d121f550ee881821b265d440e2e49102a8731444958519b8056466a356c3f30d594f6e04693da886712d421953c989624f22a14c5cf24fd448e1689122a22302dc88851058b8e441286fc39321bd426e05a909aa21f12ac88752c18b9a50a27d2c62525811cb630f872c87cf056c7d2414b819a052a1f2c3e70cce0f92a1bc38300520132001c04b0006078aa1ac03b1f5147ee11691faa29f453c7ff422d8caa08b41179346a3f71e9c340872f1f1247ec17f531d8c424c7289bc623226d4676310919ca8670a0c057543181d23ffaa17c0d71ff13e2e7c58ffea217442c31f528581024a127a0c5af1e82159aa16c06700da0faa1f4c08307d14d9e16982f326cd024e0638092960312c4580542b85ae062486b4b01a19e02ba576caed160150a628781c70a693b167628b8ca21f132c88754279ce6371c1138ea4a84b03d489a542384460beaa10c6510ca62d4aa0fc06900d60b32a0ec65f02b1506e2868532a8330b745395417a0d6129a99fc0df267d505613c820aa11f02ac1424b31805e423a596cb2d1662120c5a14b2d89022cb29b7c50d0a710cd619a83bea50f142c9434aeda6de121457646878d0e0a72a09cd4f1d6207dc745526b8c4a49aaa08c13d027e0442a07ce3105f23892a06c41306d13b165b182dd16352bc66a08ec106e23b12576caed15de1204578540b804a0132a04c5c30471501e4cf89b105ba27029f7c1bb1f3947be9f78d2923de398aa02c2790461500e0dd8204965b12145964a53946612045184a35946a294c23f8a48a7fb11449e953efa7fa4fba943d2870b5d10e62048438a803107427253ff9d1639c40f98d4ea7fb07f40f88d2ea7f70ac477d53f99aa23ad40fb8e8ea7ef049c0ab53f5956a4fd287fcb4b1ffa2ada6f1c08d1bc52c3e31290fe96032c3c58053f5974e2f5423f8beca7e7060c27a53f19da63ac417c8e52a7df39ec8f78d3a8003011c00053ed896e4ad259cc5bb16714fae0bf80aea7b34f6473d81fb1a754fa613f8a94a7b712f486653d38962128a19cc45306712b66148828f15b14a1e2e4850b0a6617249ed92870a1617242d9841127d24a6c2aa84970c52172416c86750cda12f428585b309620efc0e3833527a54fa628585c927cf4abc2d953e58522120495453dd84fe2632943c5c90a1616cc9ed849727ba4a1a9f1c08102a9467e88480af0102467a9f0c483156d4f7e2dd913ca7bb02348dc83b70516061c8cf53db85b2096c12a808105154a1e24b85c90a1616cc0e381c9250e14ca9ecc1f9040634ba943c06d250e4f5e1de801ea7a70a6430d52af88221762943c4110a1618a41df83350532186c2aa85d8910316ec55647b58b76220224bc2d904364f4c24b811f2601125e28585c9043616bc2d98411250e14cc2b4849727a6174495784bb0bb24a6c5f186510f694abe95793d30c52142c2e4821b0b5e16cc20882d90cda19d494d85d8a55f142c2e4821b0b5e16cc2089287077e0cd42998569092e4f4c2e882d9096e4ad45f1865108ca1ed65ea8bbb171a27ec31185bb04fe1ed2943c50b0b92086c2d9806d05b2023493f83b504b62a8e0e3801e892f4f4c28585c9043616bc2d9841100da0e9416c83bf066a14e429981b50ad24a1c25b93d7051a4f6412485d9051644242c890d702aa037c0898465246212fc55184970f063e243e382a119fe18fa551caa3255e2f0a9ecc21b0a16)) (q (ReplayFast.packedGroup 6 0xfc0e88cb103424ce22a5c45b0c4e152c479848111f1152e5d080df0cc619940ac8081010e4c7a152c62701be314408882b105ee25ac22d86630cca303c01282a502522f3c0ac42a58ffa037c628896b0aca116c313862b153a534c6308a6b158618c43148abf069a2e8408882b10cca1964a61835d06c250cc560831d03ba140416d854b0f520a92630c47718d52f3e0438c628ffb25ac22d80df18a204442b286630cca189c07480eb05622e8417b87fd02b231845e78e9f0102021c98f8c6388ee18a463e8ce318c6303c12481d102be32c40d0901f267307dc649531f8c521824306847d18fa318c6078cdb205209240e880bb194632c40d0837b04be3d9464994ed19cd3a7e3148c7b839a31f25e7d4a30cca198c0ac8ba10c4e044415886090cb2183463d831d264e2f3c23e8e9f0c16198498f4bcf88ee2f3a993c6630c12183c332860d286608f4163812709a2128c206847c98f706d431382b10c121994330860d060a31ec23e8bcf0e9609525e7c629264e120463594d3179d4c9e99c932714a131ee30586610e9648742d94c619742198c32c84fd09ee033426780ae8ffb53c46288ba112d603a42b287fd18c2120c63d94c9126d31ee0748c7b297e06fca614c6181d2189c63094d098f7189c26a8481297e31860df88da8ffb189c07487fd0902258a3fec28f01d2037c0888c7b0c6231843fe88d505520b6ca204c7b8c4e258a630c0df051e189c08882b105ee2e8407580e90c52182c30486650cb2183424186310ffa0aa415582db03aa077418e944118f6254c63081cd20ab0d849589055286545d62dc9174a9e325ac628856529e1510632c86650c4e0ac418e8ba10cc613f482c84f698f7301462d944118f553c631394f109022c6aa79c603053953c606f811101d2189c15882f7174203ac3318659162213dc23b94c923ca31bc60b8cef01760dec0268ff302f953b60fb88328f6f06fc3db496b92d618ac581496b8c562adc4b592638c4e18ac5ea496b851e037c6288ba10c4e0444158856524c6182c30486650cb2198430686310c7e1f143e1870b0e2a0aa416d831d25e211f44b59433263f103c20b85ac92d74c7c314862b29da25aaa77c6290c4e165a98fc6290c564c7a931d2630aca18ac23b94ef17951ea634687a8a9df18a43138c6b29de53ac63754ef98d618a431384d91a0a53ae1c9859ea4c7196433184f709aa18a4313847724c6167c628856518de305c677802501760deca46d48d0099498e5d094c899ef02ec0264c5198a2116c0838cc498c3189c3158a9d01d2498c4aa848319ed314663094f118a253ac2b284dd020e334c665839923cb18a4313859e98a33184a79856529de53dc314803b03a2068c0e68f5b18a24792a7bc629007607440d181cd0cca198444e8f5704b147961b58107198a332c66384dd07e6121c8f294f58e861dd2630c10718c131463328661072e314444e8258a9e7041c63c54f18cc6196427e85650c52189ca78859f29dd53c62b2839929df041c66954ed837e291aa75c6290c562f144ec81bf156153a60df94e78b7214bc3d2871326ee3dc2a72c5b91a21538e829945ea9c30f6c0668405087547462e09132830f53240c391d0a9bf062427b54dd897e11f28e8c6630cb2474405754db84de098466054d9832e535e13081e299ef2e4c074892e98d731ac67b8c66a9ab1d0c39d4cf789b2137467b54d387263392a5fc6290c4e52fc4ad54d18c52189c56480e912b5533e2dc85011099533605f9436a99718c4885525d92aa03a45e44be78c121834a3280ae979f189c3158a9d0c5228d40e08bcf24ba2f9a8e8c4cf23a153263318659298b3cd427e54bf8c5218ac49f848112a12e863078665283e0ba240fc5bf07ad1596a5f8ba1103e120c2b294bf0c52189ca6280e922955316314857b11ad530e4c280e911a91596a6180df0cc619949b085690c52189c2b289f0a98718a42bd89c8903f2e84314862713e2189ca5f898b01d2236c40f85690c52159478f89ca8acb037c331860b0c12199430683610aca11f25d0c57f1741415620b847c9d3f198c3329054974318a43138f1f297e15a406f86630c52182c30486650c4e18342c48ac9174222ec074895b298611f4a6085658ac2159420b8e9f298a531e9f58158a98b033406383a2a9870d84a60c6290c4e27c2a5fc6290c4e18aca5f857f0b122f3aa5fc6290c4e18ac4ed857b13bd516601994588ac7158c95883610b3d52f62e494038a2216ba9afd0052805432e16290cb26bd52ee16e8f2b05f6083497054b985ba194c7a650bd8c560b6485e50eb824243aa899c1c11a213dfe8999242842f085c7bf54b78ba217baa5ac03d012d52ce0df8d10a963194434054af87063b0aa56c417230546be8d7852e9cff0edc3f04d3788a20cd2695ce7f1a6e34aa73fce7f03ee07cc7354e7f9cca07f473f505f808602f412f905ea05b012c0fe902ca95718ac256866ca953199c3358258a3c70c9c1d491e3068d024e01b8092a94f040423644a189420b32a50c63110fd36562e4821b05960b1c30b924b0b6527dea5089f71b2952962e5853aa2770f6c01e913aa94719943318152a94304c46ca4d91826204ac6c84833880220ca906c029064e0f249068e1f8166013a70dc63303ba0a9a347cf2b05ba1a3a6d5cdab1ce63ad40f88e8e9b57) (q (ReplayFast.packedGroup 6 0x14f42a39533a12e363aa98d4371b01549605f80c32a4954be1b6909caa5b16f4430552b84764302a94c69100a5549e06080bd2a4b35cca7b8d08aa4715740f454178176505aa90d2731b01547e11d8288aa3b1934057551b81b23fe2a8cc3f11ea30c9c1d44ddd872a37747a855178bba361aa8ac6df0e9a49caa42c1f32909544e06c8d8707e60fd4a5f8d829f973f2c0275511983a0fcc1fa8d8308ea362a812c25f044640b48129018818b057c6b98103018a3422a87c0d1015d54360948120aa170574131879aaa1304146be55079f96014aa82c0291b010316a788d7b018a07f4013804f0d221d0ca818d8f0822517c6c255038bc235eaa80c3051af953fe80794fd862235f2a7dc5e71af553e605f804ea9ef043c6be54f186e63622a76c40106a9534e7de8d74a9a3018c0328d791b0a10143a354c98bbe3632a61c1f903e207dc6c68d751a1217847ad8d86a97f11dc6c554b3a7f235f2a51cd7d2933041c684941186f636229fcd41127f151a62f08d8ea823056c0af815d1ae2362c6bf847108f23074a0891d91aed51061599018a82311dc6c181071a1211c423c8069183a50446c78f6505ea0b0427d861aa82310042a39411282f43546c0541181764fe60828d72a7b3041c6be454f8aaa153a915d3d92456356a9ecc36d06e235a29cac5c10b7e29026e8cb8109022dd24fbc9f71ba14d260dd8acaa6732e2c5b082dd16314c9e58b8b8905ba2d7a23ac46f08ea06aa798cf31162d4c7e52e8a550902292a981c481151a1204074892296ef2ddc49480e915254b7e25e83e2999b333470683c91b0d33361e683c31b09311607f8c4519991abe31486ae987b320c0778c3ca593051c9534837816620da953c03d01f549269248762988b03bc622527f81de3402931cc1517ff03bc5ff522183de463c12d51998c4e0ac46694d9b9a5239cc74781f31aa134a66cd81fb03ea34a26cdce63040234ba696d3d927f134ae0da91229a4f134c33880ae9a4b34ac6968d9b1a4a34ac6968d9b1a4d464e5818b4b05ba2de28bac97b263626ea696cd2b03fe08040fa8d2c9a4b07e469242378b8608da8b7c653166d44ce07492df1f3544760b88fb0a03f112c964464da33219327a5c42109c93a7e0748f9a9bc3172c6f04ddba326376a730c5b72369378625c942c999309f430f93488c9b193488e4671815a01b403494168c9b01ac2b487ab0cbe19c46648e610c6e119c324864d0cba197c6f093609cc34c0c1744e1980ce01ac32d865f04b53786033801300d203ec08581549bbf17248da4dcd8b9e3d2a45dc5b91b5222ea6d2c5bd22dd368e6ef8da5025e38626cdc1fb040608047304d1f8ca605c49a44ce3825e368a668c70b25e1332e6cd8dcc999302b403680690c6e51a4324865d282d31ee056806d00d63782635c12d02ed319e29e835698c701ac03482cf0595318600e829898bb12e468f927c98af11548754c538b0652ca1d7c5cf286610ac1d78f6298a3173493f4c2b84360b448918c2184b6032c04842938a1e071c93e40e18526038414f4be783de154c2d74bcf8cc6196427e4ac38b724a9a20dcc17083633ea502c23d0d0925ae2e08239272a14b23ebd01b0f9115961c18ce488370ddc67742a5a8f2158a0f2c0bf017a32d2078c19703e60792077c2a50aca041466987d7054a04140818c0b004a159466980ef199602fc02686910d2e1d0c3bd80f108b6121c26b8cd10836166e23b839c883718a4313859b08ee14f49398cc681e30a940828cc481df0a94077818b17422f9a077cba1054a04140818c0b0aca334c077841b0fae25ac66580bf01e233124b5c2a502fe2f9a078c129054a04140818c0b004a159435b804d001a0374349869718a61cf47e3877b28220d141a480f1091230ac2df91330fa51f5e31486272441106e15281050fad03be15281050206302c012841b032602c406480d71856332c1c6804d0d221a4c34b87431f8e1dec07787d788b63312077c2a5020a040c605838d01de121c62984d70246334424f84771992517c663441b8c5218ac3eb8bd10aca106c3eb896b29ca1f5c931496b8c5218ac4b581bf17a125ae31589e08faf106c15281830c5203a43eb87fd92ba06fc46e47d7854a060c20d80e908b6159431494e712b9152e318885f25e1106e15281050c56331422d8ab6854b15944b5845b054a2e842a542a592d61ff41528a050c4e18ac54e81b508b6037c62881110aca182433286610c1a0ac45d0841b29a611f4204943304aa097406687468837037c6288ba10c4e0444158896b0ffa0a94502862b153a116c20d8c0f18c226140fe835d286632c220dc96b0ffa106c2408ac48837189c3fe862b153a314406f8ba1022225ac1528a0506d606d422d8ac31316303c0f981fd0fae137462e81ed0a7a106a3ebc627056219943308c67196a325c3eb830528f2315c993825a8837137405f841b18ca52648298354940b18a43138a0509022b244c581bd141528163148985157e06f450242a592d6116c31482a518f51ea62dc827f235d0a964b5845b0aca2e84152854ba992479467242a598a2189c3fe896b08b618a4152854b0f522b0c55f8a6b0c6245d23d4c12901be2e8431381110562116c30486650cb21984306848108fa1ea4610812309a250cc18e874b04b11ea6313898b025218a46078c7d1fd6) (ReplayFast.packedGroup 6 0x52cc35941ab804e07f402786910dce455a062c1d327b234240628d871fbe36140f48d83035607f4a6941e9818a361c20380af003619346c6855d072642e20d5d3d91a1250440628d8703a6549c0d58d8d061e363c9ec8d0918ce54a20d5c1d327b2342432680af0816363c29f8265296619fa062c1d304e60314a7d8d8c818b074c062855928d103160d58d8303a609cca8181e9018a472a0d5c55d0356157420a91ca83a735ec2a08d8d0aa6074c6bb855d03d9074e0e98d7d1af60a2c05782e9060a318a0e9c1d31af2067413393d91a1235f41ec8d872a4a35ec2a9804307de10546c793f900c61ac437790e283a74f6468481d303e647820e9c3d91b0e54946bd855308ea35f43aa87470daa0fbc20684151aea36146c7819700ca09bc9fc81d28eab35f41ec8d872a4a35ec2a984750a8236349ec8d09008635e403182671fb63f143aa80af07de4fe4358475580da20742a885570b691b56a8f8d7a87b335ec14585411b1a154c2038393061e363c3a38d7904d654cc86f83c108ea35fc1ec8d851b020ff419383a90eaa1e442ea455388ea150460e8d831f96154c1878d8f051652146c0832527b234246c0802906d610041a8874d0d361b52341c43b2a6610fc2e78f788aa73f2c60d8d8308ea4f646848d871fea36142a98d7704ce52cc3414553841a3fd47e585411b1a154caa285b49feb40dc7e5cd8308ea0fbca7f93d9282e34226bfcc1d061a35f223ac28b08ea0a2236accf7298511d67e58d770a8245546c386d51afe360c7fa8d7900c6099ca5f8d811b120dac9ec8d0922c211d27fac35d0e8d35fe36a836b0a823f2c6bb91551b0e549411093d91a12151c1f995351b1e35fc6bc85a9047636146ba81f3004e538c0274d7f9b1654949ec8d090086018c133819d2a0235fc0b28ff48dab15047e58d7722aa361c110853d1b1a4f6468485990a3640ec6c1854706ee363c0e28d75047617642089094838b07cc0cb802729f2071436a8698a07715046c6853d0b3244fc81d9437082a363aa1bc5d1186140ee81d80aea2ab14f46c6830f1b1e151c6c1840720b60e4c81dc01b06d13f2e29e828905160b542e492208a8340ec29e9537207619342a085431b1e095c6c140f181e2009c7e5503ba7b2342481d81fb0402534c6bb503ba076363c3269155286e35da8aad4d12076363c32693d91a1202bc1b38d8306fa53c46c384051b0a0cac8aa874d0d363ef46ba802700a153c69ec8d0906fa360481280290e9a1a6ca7c54d1aa6e40ec6c7864d286f02bc137864d27b234241f7943729a2360c82d9516a9a30df433c5437a7b253f4684503b8c9a02bc326951b1b0e4f6468484111b0a10546c1903b0e9a1a6c1c79525009a4f64a828d089bbb034c6ee51e19af6547c6ba50e584ca3f92871c289044254e283ec4112a1d40961f9836d20f93f4e6c18d7704c2011ca9283ef0bc2363c20884171b0a362c032832b29e23f4c0af8d7329ee3424a2f874d0d36014a062c2731b1e10446c284171b1653c41958065008e54941f781a1035235d46bc825f018a3f4a0d5c1ab2a4540768c78d750d321c1c34886e7203a35fc082902502ba35ca812c0b123c207ac0f795111af2438c8728d72a03b463c6ba80b103d607bc0ca90251af135c60fb952720391cae34d913f0e5650dc6c54c1f8a1614e260dc7471af10c3e6c48d8d1ae2034c684830f1af6102c6be810529a235dc0fb82611ae6549c2e884191836307ca9080530d321c1ca96953d85ee0be41798d7ea9a315642ec4d7188163634aa38d8d1afa0c3c6bd953d020e34241308045020a35cca93840b1b0200a405794d100d2056c6b854d1881602bca68800b1fad54b6a968280aa7b102caa28d7703ee54f468455479aee55162ac91caaa430e1c6c0550d8a7a5482187cd8d0816307406c9541061e521621d95331afa036485a830d0b9e0a22187c5591aee4f64684853d06d636040148d7d1eaa0c3c6b98d7f017633dc13686912a1a3f54a428d74aa83102c2ec5533887612d421f54fd817654246b954c3a9fa35ca8f0c04303de463c6bc8d7500c609a40138fd698cf1b9c2e891e11af2319c6c1855d23ba35d48ab8d7b03d200640d5905b1b0d47861fe81ef0e8614f42ae95331b05319e1fe832b0e86319c0f65189824e35c28aac37d22a90d5e0af918880170064009801b00da19346c28d8d07f2360c2ab839323c100262a394c30012002c1ab553386560d5aa1bc5e12a651cae1b584d707ea54943b3872b084e0f041bc848f1b0245842635249a27e342426b83f52a4a3604a1b91610d221a6c3c58767098e1f6424783c106f145861b584d72a4a058c0af8d711ae601a4a1b869b0ece550420691831af60d8420685e10bb2363a23ac04309ae0fd4a92879b0ec21f64aa083c106f2123c05341ab983a11d46c581ad1b12135c6c781a9003a55141b4836b1b0249248b0845108f606aa924c3f7083236146669541064e4922aa2c40d0b6954ae1fb82711fc954361878d7f04da54ac6bc819d2a5635e41878d7f0d2e1b4c34886e7216a43047aa82f7044235cc80c820f02ba0acc6b8950d02e9550e0fb9450a9ff53fc6b9553f884e0f04a9f8378aa83549420c8d85199a0fc4213553f891e131aa9ec1f103f235d47ad8d8caa7702f4026553984d60842a9ac53d2a6a54de0f68d76aa6b))))) (q (q (q (ReplayFast.packedGroup 6 0x258a871c3b307d5437e205843ea1b72de4074892aa17716e44924b01960242ce1dd80aea147189c31b8d370c3541462ec85aca09f318485d41b3843a06ca81dc291054140e697d9148a06f4bec653501d837e4bec3f9501784fe413a7ebc27f1d693dbe28089ec9bc7188c88d4d8f9b1e3dbc6f18a4b1fae28dc2ca8a589faf0abc14389750ad23f5c50650098c623fde30f90089feb10849ef4ff382e241427f8d13d0f4e13749a34fd78a3606fc7eb81cd18ed3f5e0df85b90c461ef43408f710f263e2422d91c70fe5307e2e28c1e9fa71ec49a04f6f9ede378a7e5c1bf0f653f2632982950f7d3dbe7b78fc584fe25d27e1c45122413dbe1578a2e9bc7135498f4d8f88fe292a6c6c76b0c4a4f2c3df4d8b805e0d14a4180768f6718943de86570f261c4c3d94bcf8b8207043ce870b0f6753cc29444fb861e185478a4435886a19846c58d8d1b1e0bcc16b8159082e13ec90e874b214513ee32c8bcf01b23f0a21acd8b1b1a363c17982d702b2037c08985d1097e0bd408f82c11fee19cc84b8d830c7216dc2e384fb0c36407c22184fd083210d42e287b317462f445db8f6f17bd1ece06f82af1f2a378c2f487b10f661e043e384950ea618fa6f1cbe3174e2eec6f18bd49f2b15f42bd8ba69edf0cf49e64de3892a0cfc7ca4d8f82aa525490a4d8d896212dc7fb4d8b9eca01a4179949510fa12c47fb4d89852248b26c3c3b721d5023e285830f0b96307c882803f0482023a6c2c55903d927161fe8f509387270c4e889c513860cf44e449c39386271204ac0c90129360e33991c89b030ffc26c834f29ea121a04ec7450d260d3c04e804c9aff0de46be839c86930b745b442b581820be415a948684030804291805124160d226bec405077d35ee1fd84d9098d35e61c3945b1fe633da6bbd0891f92420a35bc0dd0d6d35d61fd91669ae7055401e81528893010401f8156888f1a042fd852682e7086c24b92ce82db11fc3128425068216e42be91c1252e3dbc8d19163227a1e54a3a81b90386111c224817302da09dc7e84d71807a4b726b1c03d012134262e392188a5706fc29582a298cf14641874c1d9a763abc1c18eaa9837172410d82d104b52bbe3128f4c840f162443f9017040d27b61a19256933317ec79f488b8cba0fb240ec2d902a51e464f481bf273e0a72295c8b30a551d562dc8c528ea718c4584472ba71e17aa377c06d0dab103c05746b3885e3d7a358c5b917d119fe91583831ac519e61188553a0da0a722a1c5cd0a7115062e894528a7f3dac9a544758b8a42a21ecc5c9297a09542e891b2875706fc4f743578b92086c2d9430f876e42b2047c08f019a3e0a10ac0cd011d077e2e78de283b70fd40b2879a83b3030487241d385ae0c7208bc65d2839031606190b28097019c0254089819608f4144404b8112007a007c3b10b8e436a005c23b050d002626d84c8800300046bb81ed0c72012a000c009001603546b980011b0611dc6c5815f01b2361c1fa8d8909ba4f64684838d2462003c0588043018a074c1b089c715de222c08b41d393da2c3445f811783b21e6a062c009001603546b980d91b0e00046c18d8909ba11dc9188d8b001e02c49ec8d09008614f49248d8506ae076c0ef89988003003c3a180090016035406c8d8701624f64684837707e643d4a2f8d8f1b0a16a46bc826700024fe4088404b801e1d0c004800b01b2361c9ec8d09183a07b429e91d908e6360ca899038801f1a44004800b01b2361c05893d92a623422005cd8927b23424a90800f1b0611dc6c58d8927b234246bd800b1aee07dc00480b11ae21b443b2804b1b0e0fd426b84270bce45c42f08d811b1a36146c781e90aae1caa025c00f1b0611dc6c58d891af6002405880d71ae6057c26c953d02f5003e6bd800b1aee09849ec8d0903ee012c34887431faa528c06283d903c6003c1a940c5a7b20024a8480da80974f646848d7b001635dc0fb80090162528c029400b983a002c6c1847308f64762005cd7b001202c49ec8d0900161a4402594d2801735ec00480b127b234243a18d7d29323ef46ba81fd0096543480e4009a966002c6bc806b015e074c0048d83022e361c20a94688017045c6c3800b03a603146bb826127b234240fb95270086018c7f286951b0207a6014838329f1045e0048d83080e045ca8e830e822f4f6468481d3018a35dc0fb95271b0200a408b8ff10ea5045e23a80091b06101c08b853d06d20c8c0f48d85001641341d4411783d236140048d83080e11d429f87471af203146bb819d0016074c13093d91a1207dc7ed86d91fce1d4410a82b308760f041d5848f022e462229fc1d3018a35dc130952703d2361403293d91a12010c00581f71b0200a47eb44759b1e00246c181d3072653220f4c0091b06101c9ec8d0903a603146bb81f70e8e54746bc8d8d072644fc29e8fdb1b023f5401486912a860e1c6c4400b8012360c23b8d8b07ea100c6c38d8f00163fe2004c1e9014600220f4c0c51aee07a46c383d903a609849ec8d0903ee549ca08867887b3151c2a1830f1b1d00260e980c51aee0984a9383d91b1e100400443d983d2361c0e980c51aee09849ec8d0903ee549c187854306fa19fc6c285a91af2541c7ed41e9869a074c0628d7727b234240fb8fd3183603146bb806307e64f64684837703a609840fb95270086) (ReplayFast.packedGroup 6 0x41444f42b594be23f40748ad4849b2a0c48e80e91695091e539817b921603a458141338cbe0bbc33584fd02ce13cc25f812502662cac56f8a8316c6247414792830c62372c06f82468267059c0bd813305ba4a0c8728e3c8267059c5848a731216045471e8e370266042c123c0e91142464a0bdc17b02162284121cb7f152a2de486d8d8682f738dc7699075022a2dfa015c2d10f2a0b64092802b1c6e0b443ca82d9024a00ac0bd824d1b42091c713802d09aa0b5411082ef1c7a0414712815d219204046ed417b85a21e5416c8125005638c426a82d505de38f471b817b020a503a0bdc263044205ec12181071a35090e11080bd205a07dc7138fbd1c5505ee131817b020a38920bdc15d02f500ae335865f005613dc12181051d620b5485a424385a20b54178866b0cbe00ac27b84d50f2a0b6415a94550486131c08281031dda098c0b08d4f008602f477c806109220fec05344c79e123c14753816309220fec263878f20be040c6aa42b58cbe19ac01584f7056a041476942b58cbe19ac01584f702261e5416c82d105aa0ad435e80fd1df24644248907512291af615a865f0cd600ac6278fdf1dd90ad632f866b0056046608284f6805700ac08c8dc5244a13ac08c82d90cbe380c15a417b81820a04382817a856b4a9c0884119805613ac267922509aa0b6408c86bd056a36cc9538dea856b135426784eb0056046435e82d105aa040417780011c0e090c128824d1bee37bc6fe81fd05691af616c82d105aa009423b82e905de345c09580bb1a1e1b4436786950d7a013483890751e060dc47804d179b6603340574d0f82b604ac8bc4119823213ac0158d1701ba0b4416a86cf0d7a348c095810705de343c6aa8243214a34e208cc4d509d600ac68b8d2302b604ac0bb80c1020e0462691c1071a45380e8688e4d11390466687824d1a8500ae275922509aa0b6416882d50442380c08c812d02b6432401580231a2f04040838d16823301bc275811305de395c0b081011bb637ac06e802b020e348c05980750d3a1aec08c9075a0ea24aa701c2d90442394c096815b2192008401580fb1c054236059908c8daf0f141f886d69cdb0dac027413382661b1c3618f891f26476a6c3d1f10fdd216e074933d21e91e5632f866b0f2a443c26590c709e63f7427b4851a8322a0a3cac79505aa0b4416c8d8708a219ac9ee84a5097e450c9ec926b0cd2214456288fb152a2a0c55b81710ca639b2428c85112ae2d6c42d8bca90a34bbc32992f50f4e1cbc428932516f14bd648e89450ca6120497a889b23aa4c3c2fb81b50ad225848d18d450a464b529efc27304a54f7616c82d102414f664b18acf16c62f5442dc65310b54f3630f87f915054e7e62989b0a61727ec13f8b8ca5f702d403c513385ba522283ac2dd12151e5616c82d125f60b4416c930b1b0e0b543ca8a8305aa0b4416c8d8726161e54335907b16961e54595866b0f2a2474228913301d24cf42ff8b3f16b60a7c0b88c6d0e2248c409c81130f320f3483a84a4a26703a431286570fb63a7c3898771051e0a8c8998af7036a0d0c60f92c48f2b197c335879496cb2dac19e8b648f2b41ec9cf88fb0ca61e5455b8623158a3dbe9ee8d1e8f2b2a1c5468a890c461ef43c98795150a45149ce87ab151e2a442b48f6e8f2b308c3ca8623067a107423f913709ca04c41eb539fa0f64e7a9e5c91f08fe248a9cfc6250ca61eac9cf889b0faa1c5449587fd11ba242c2c793a19c3625829cfc2910c4a194c74f86571f361cdc86d9325a64a464c17e530b85a20b64985485b81d2216a9c7d2d515954da656292e717954d9e5d9893b25d22eaa8e5c27f084a472a9a3cabf11ea05c454753418af627d2992cbcb02e2251298fc0e912ad4c667c590f4a5df24745a592e916c5361e16882d505b216ec97784511b0e2dc2977c2d105b216ec99492ef261711446c352fb8242443a977cbab12762ab459f8af701d20a3c16e829f0e121c2c7f7872f28920bf40898171221e2eca8a1c66b22854bae2dd85b9176d4b76a538fb4a5ab2f44977895ca59f2a045a28b5512324ba45ae52c381ee007a635c15b18d5289e2de8a26a03f16fc9854d79805235e262bc62b203d0ece1d98c569b2b0b446ca505f80c6417a942c2d72509484e1fc9212a52f0f0ca8c50df81b2437a8b8c67322e14a4e1f9952ea0fb01b483e504980ce412293bc0b32915387e0118e1e8a2718e42895141880a4502914c12b28b9006e00d9228a1ef189487b45ed8b7a17b2924c32f263148c631192d491571704455522d8b7a49da915c4bb258548a600993669c9b12d4726521989624baa12bc2570b593ea60e681d1034652a2787c0411f5131ae05a8c6a9e1b0894a4b4d6180d23cd26abc2c3024d0c0e18183090cd919fe33f922b06f648a233fc67f1aae0e1c1bf8d609aaf3c341c68d568cff19fc7875211a4223b9290ac3991f7d482e7ad8ef0a40b4c9478e4f7f868612047bf51e1a526190a8e5c171248919de28085070ced472628d8596a38f03dc23451c18b764da28b6d16d0c7d3e3e25b8f8ea367037c9d0518986c218e4225847ca2e312dca6f47df89061f7a8b3c5cf221945862de86809e3718a4902467f8cfe3c6a8aac5931ec108ce2de8232a237313c21d84f288c703a423150f581d204ca875c529116640ea872cbe3022a)) (q (ReplayFast.packedGroup 6 0x2af455b819f05b223ec015863b07ce067c09a8a9d056a194c3358669022a0b7c54d89850b1a475432187c50ed61e0492790ef078e0d041d28aa5157e0fac128921e85bf0ad408a802b0c760f9c0cf8135153a0b54329866b0cd225f48ea86430f8a1b143b58781249e43bc1e383a5152a2ab4878806f07d504d61f3802b033e0b7c09a44cf9572120455742dfa7862b1209ac3e70056067c16c813526d223ca09ac19f0f2a2af416a819f152a0ad40cf83e7156e0b6411088fb10a62634073811502e2133c32191d30f8a1f343e782df05c21b143c087990e6e04d487784e505fe02dc36b44cf833e160c2bb8acb09862b321f3c66b2751067e06f866b08da067c16c82d521b5067e15a80df0c3e00ac3ca866b08da0f9c0748641099e067c1298115177e314c4eb419f87ce037c0cf866b08da03a432086bd8b722bf2267c653178a133c4ec464187ce00ac33580df08da0ad40cf8c1f036a3ff4385872f0c811a2e31785770c7d19060748afb132a181e0b891fe8a8716446a245218ad214da267c583098d10b67388eb103e23a2a1f3c0df00560b6433583e708da255c240894487cf0b641f3842d0c861904317896109864cac4ae44c38cd23e32216c2b505221f143858ffd036a0b6433487fd0a4215a429d43e7856a0a443ca82d907ce10b426180e9126e253c22284cf12ba14842c688dc8a434aa428ec1b5183d133e2c0868b2625130e33580df08da0b644a287950cd6037c2368bc307ce0ad421681710f2a0b6433580df08da045426185871b95130e0b882910c864aa43e287cf036a1b1438f873721e20aec17f806f1a7110b601582d9263e00ac33580df08da2f2a1f3c63b005619ac06f846d27e90ca6a2382fc84a7194c68f889b0cae2c3c13981b50d960834129806f21e10b9e2f284e4857310948e142b581be19ac23682d105b20ad40cfc66b01be11b40cf82d105b20932123c0df121a29d4074846d163d067e318861f00561e5416c82d50ca60a5412382b92606067c1b592a5266a19042dd87c50f861dac38a83e728e6038c07480e7151620fc5478a87088a493c9a88fc9065219dc548419f85aa0b64015824705724c0c3ca82950ca618c430f93350c821f143e187cd0e3e1dac38a879928e60f9c07180e901ce2a34545883f150a0454222924f1f021094a4482bb1f920ca426084c309ca0b9c0cf816f1fa10f9e16c82d511da42ec68c850b07af06d42a142b9848e0a5432980df0cd60b5430f846d15120ae43e294a113690ae638587a7053a16e40da8c1f16e90aa6133819d0421091e14a863105ba091c30f86530f4e0aa434687190f9e1cc415c863e848f0b7414a863104131c5c154402b8f2a0b6416882d5044200ac2168209048e1474303865f0cd6508406f88a124d61c7435e863105ba0a541778669099e253c6aa8945088a116c07581251c760f9c1eb84fd02ce532c17e86871ef615a439781b51b1a148427f853512b90f5e26a8419085e24ec2dd8f7b21920f5a267c0df11421af416e8295099e03a438b872f0f8a1cb44f046bd85ba19ac32f88fb157a2adc08a86bd291212fc38f84f70e5e4ada413c411077d1c7606f88a1159e2f5407489628c0f091c216851d05ba0a54104879505b2181c567829f0e123fbc87294888c0f091c216851d0f2a0b44a1082d90c3e181c38e82dd11f62af408a94890e4e1c7c32b872f05711c7631882dd0c7e1f1438f948911f6045455e460785ba209a28ec66b20f6091c16882d904121c745b187950cd249ac318942116a62a0c48e8b4b051e22bc2228faf1d3e1c2430385690a3a13fc2998b5e8e3b0b4416c80df11420932123c2d105aa0b643ca824715bd0ae62f182fa848f197c335824684131e5416c82d105aa19ac32f820915be091e584890b14e604541238fff05721c446e984f6848f037c4508246857312fc539829112162c2408a8fff0e123e4c7f78495057211149129192841310b43ca82d904120b745b088fb157a263408a871d29112d8614a8b6111ba27a408a94490e423e2414f943101be22844f04b6185ba51c45b0827f21160bec3fe87310b1e1c649d04b6185ba133c3979000899f0a54385871f053e522406f811511423682104d4710ad210b4015879505b20b4432f86691bde12fc267942116a62a0c312828f1a1e45142c78b3716c226c40ee827f041216ec59f871b0a162d2c1269051088a0a7c1d2902e8413195c89e86e5071a0822687cb5f0c4a26c40df92f11f12343c3404def913e19ac32f8118932f09fc4cb4dcb972e24dc54f891f173536ce13f88da9b432f0c0748abc9aab251424189369a7308349ef490f921e451448cc4c71231348e197913f24ca52f268dc57b24dd345e00b80fa9a1f16e45af4c4f849a0a8a216d22508592a4e16a8a948e0b163c367cb75136a131e2dc8fca885b0b545bc86cf0cd6197c27b84c705aa0b4416c879500561b3c5bf866b0cbe13dc0b38221085a1c146278f5d15262ddc7d886c71f1250c2627c483163a2a1448fc11501d24c62216c2d10d9e19ac32f8c4f09e610b417480ae8f1f0e4c29947059252120c48f46cf8f2a0b4425f82d905aa1b3a35ec115088a1af2367caeb12562cac54a8b7f16f2436c2228115092a499c3c146bd9f2e5222099cad1288a29d2015c66b0cbe00ac27e82d10f2a0b6416a8133098f) (ReplayFast.packedGroup 6 0x5ac0b786490ad2163c35e82b901be03a42368253178a131c4ec42538cd60b54015816d07ae1a3c0b5865f02de1af415c80df08da03a431c86490b1e045431282530b722f4215cc11505711af631c86490b1e15a408a82910ca21af47ff87090e223e4c3648fb10d9e26e42638b808d9f194426c8f9b22ee41ec36b46bd81be03a423686ce82df05ac347816d07ae194416a866b0cbe05bc35e80df01d211b43d585690e091af66c392dd16f105be1eb816d02d60454347802b02de0ae615c8f8b18d90ae632f87ab022a19442c786251ffe1c247c48fef22661cb4585416f87ae05b40b581150d1e00ac335865f01be03a4236816f0f562bec2c789d905ba1edc5e2416f8cd6037c236868f02da03a41eb816b022a18940b8816f0b1e094c26186bc82df197c3d5416b8d1e05b41eb802b05a20b5432f866904421f9c0b5816f0ca21eac2b4858f0fd105be32887ab273a15a42c781710c4a05bc15c83cb0b7226b20b7c9a3098e2cca0b5cb230ca24e7458e842510de21c4312929b164a15f42dc84c70fb6458c430913d0f3205ac0b7826528ea1bfa3f3c68f07ae194431c82d105aa197c32485690b1e1f9c59284c713411f9e32f86390c92163c2b4868f07ae194401582d10fce1fa64d584c716a91f9e32f86390c92163c2b491ab0d1e0f5c9ce82d10cd619444d8862504fe3fc42dc8b3308fe529c5a2468f82da0f5c328863900560b4416a865f0d1e29fc53a87e70c9215a42c78979150209fc31085b91fe11f9e53a8171273a29dc1e589788d1f0f5c0b681150cbe4e7401582d50d1e2a6c54281710e67130c531468f87ae05b401582d50cbe1a3c3998a8f0ed3163c3d5473385aa0b64015816d0cbe0f5c08a868f0c7219242c79347098629b2347c66b0d1e1ccc56286210b723dba399ca8d08fe41ec544468f952a197c33592dd0c4219443478ab1088a0d04901472d8b721a02347d1cb022a26140b8897709870b747d3913287af1e5416882d50cbe0f5c5908a8b136e194c3d585690b1e131c5be43d78cbe05b4015879505a219ac261939d0f5615a42c7868f169a2c144f18bd705ba0f5a347c1710d1e2d3c4f28b0704fe1eb48a793a9177d1a3e31281710b721a3c4d49397165d1a3e3298d1f25c617be16e89968987197c53e8ab90ca61eac534858f05ba2aec2dc862125c505b616a879505b205b449088f1026a253416889150cbe234c3d589030b1e0b741eb8948879709fc212924482db197c16a82d105b200ac09a83cb02da245c479890512aa0b743d5858f11aa25441ebc27f1bfd05b632f82d505a20b6409a83cb0ca205b447c88eb11d21eac16e858f118a23d413f85b9276905b632f82d505a20b6409a83cb0cd205b448483d71236242416e86250ca236cc7a6908b0b7206d46a2895a87af0b6409a88db0ad2197c16a82d10796246c16e8db307ae1a3c17d895b041a1ccc2c894bd0d1224d42e884250bdd05b632f866b05aa0b4416c8135079619449ce87ab0ad2163c26188c9052205b2261c65105b20b4448c84c30e3b131c483416d919a1fa43f388d70b7205b47cd93a911a1130e16e82d907ae24c413f84250d1e0bec1068733297a1a24a5b43d78ca2131a1e5c65111da24a43d585690b1e0ad646590bb1f9624920cfc6311f5d04d61e5819f056a0a4409a802b0f2a19a47ff87091f263fbc26183d70e3a3ebc2fb862f0ea6045487c8499041a0e948508bea8e3b161c1e543d79ffe1c4c3e783d6898700ac16c8957033e04d415a8fff0e261f3c1e583d7890a4d721e5c66b20f6067c09a82b507ae3ffc38886c907961e54261911d0e39130e09a819f07960b648fe82b50522194c7cd8fff0e261f3c49685b9127e130c4a0868b11a11c768fe8bc28daf16e45ba4641884217c21ebc2d50796067c09a866b20f647f45bc43cb87ae00ac0cf82b5026a1e547ff87130f9e0f2c32081151732130c5ec868b13c519060cf8135056a3ffc38987cf07ae00ac16c892f0986254c34588d4879700ac16c86410796255a320c19f026a0ad414883d700561e545cc87531f5e130c8e743cb833e04d415a8fff0e120a4438886c91f260f5c329802b0cd63e6c09b806f20f619041e590ef179519060cf8135056a3ffc38482911f2600ac16c866b20f64d9c3358669215243342b483a526b63eba1ebc02b17d216e40cf82b5026a4ab215ac2df05690b9e30f8f20856b067c168802b056a1e545a68651026a187c3348b43238a2cb4173856907ae2d542dc8f2087af0b442c88b5713561a2c3e2870b0a160f5c15142e785ce16e423a8b5485cf187c3d386810f8a3e243b682a325f206d429d8b54856b0b9c16c82d105be04d40cf82b50902244c3208b470c5e269c2bb827f2661190616882df026a067c16c802b05ce0ad42408b2d0c76130c4d38755259d0ad616c82d1238a244c0b882b485cf0b7c168819f026a0b548fe8b1e856b0ad417f90230e5e17e48fa42b59e3a178c0b88f1d0c861f343cc82e6833f0b44541802b0f2a18ec09a861f0cd2194c15a8ab905be2ac40cf87690f861f543f78a9d0b722afc7c68640833f1e5401582d5033e0ad45468ab9022a3fbc8998a6a8c832b04345898485bf19ac83d42b58f2a2af416a8135033e0ad40b88a92856b3ec43648735152a506417e425189021fba0cfc2d911f504d60cf83e70f2a))) (q (q (ReplayFast.packedGroup 6 0xb32479c21b260123c6310929e91df186c162948e91db48c414f85ff0c0a4a62475c4bb08d914d628781a10a6923a61e287c891b700e402d48d991b204bc0968de891b300040958db091af01a405748d59b8e04c472a48cd9a363c7c937857f13952326832825c918b194c2dd889a912f0f34017836d064a4094a6a834690e3017c0328d9c881f126c207833490df16247eb42c785a20b1a41fc3f1078a109c8088078903f0d0c40f483388b63602405d2c308d1200e22a801e90033bf42f08eb08d67173c35947fd92e609f44df47e9807607423f3c59508e90466255866f113e132c08c47bfa48e14e23dbc651299d1eae1ab841122051e5601f81d08e67063406d471d8ca62d8a38cc5c90a3208642d74717809e387c8ae470585a2086c7f046ff8c4a03a491b46d78b2a1f42367c06b1ec91b0e0308f668d7b0ddc93a468381b20a242058683051517be05988328a0f41d448e44c98a2e146496143e7912e18f21e7c2cf058d0f1e241848114650ca64f782b917d10b7e97e898d057306f47ec42b5815a0eec25384a91eca18542da425380c6097c7f2424781b210fa11fd231053d08266c78a4482df484c825945e82db4014105416b8436514a09ac1bf0afe3622099c5bb0fa903962bf8fca8057039416882d9026a00ac48d865302d6257c0b6813302de256c46d856f1f9505be09980e505a20b6409a802b1236194c0b691b1183d04ce07282d9026a00ac09980e5005604d416c85bb127216e44ad850b2852202c16881c7047e0ed400f41338b72307c4ad402b805604d43ca80e5026605b4168816f16b219ac104907b179108265ed811501d250c438886c904a505be09a879501ca04cc0b682d102e208240b782472402279a0b7c16f022a04cc0b8813501ca0b444d7920102da0b440b78115026a03944d7820901d2115c01582d9054606d40df8c1f259d05be0b6820901d2115c0998171026a0b643ca80e50c4a0b4487a86c70d861b2c7c4876d1f26091c328865725de05bc81d4247a8622d42104c2df026a2f54072c13302da0b44335865f044241ec072824704120ad45a5865f05aa0b440b681330cd641ec07282470412088415a8171022a464c19442b582e2247c074844502e2194431282b50e221c4c36487710cae04e43f7846108fe0f3c8d58837020a04040838d12856b03a40b888af0546263c0df92c5228a1af45694209848e194409982d90cbe19ac168816b20f605b43d5856904120ae415a88c71202451438e42b9878e234215ac28f0ca2111415c83e7056a243a1f3c933228a131c4ac42b9919a23648a286330572235a104c13305b20b440b5816d0992232446c88c705220b741f386330411132609982d905a20f9c397890b04fe0bec16e891c87cf0dac32f87ab05b20b440b5816d0e1616641f388fd092b147497843e78e1614747fe43c7925a1eac8a28569098e24fa123c1330f2a0b64168816b048e24544a588d312060ad616e8e1b0e321cc4800424781ca19ac168816b20f604cc3ca824716822f044eb8171078e2be2123c0e5026605c43ca82d102da03a4123914f28621c2c39785ef05f9091e56b89a904fe1eb2072c79500560b6433582d102d641ec099816d044203945ec8b4d13c6251c5de94310e121c5470d8b0481cb19ac83d8b5b0ca2091c49e8953088a03944828fff11aa1c2438a8e1a81cb200c40082910c4a03ac07289050c660b7446a8e1b0e2e1c64385871f0f7e1cc49788f2b0a0e141433e86eb22ae0bea123c115048e2f1c57d94490e42276438c8e1a848f045422280e9123e50c40b487090e223e4c364877121de1254883846107f60f2401792fb09921e2c34e413382da05ac09a802b0f2a0b6416882d50cd6197c334813316462dec4918b851706045483d8b7301d2091c5c09145286203a422287090e223e4c364877121de441c23083a500de0fac5b242478a0226e40df856f0b7243aa099c1330f2a0b545bf42438b3a11d2099c13305aa19ac83d8b7882671114328802b05aa0b640b6816b05a2197c099847f048618dc324856907ce091c9e5914505690f9e5938b1d228a2b44592828f0c660ae2123c115123e50c426c93b30e11090e09a82d5171904ce16a82d90f2a0b44335813308ae090a099c90d048e04cc18dc31b0fdd05b616a816d15290ae62dc8ece82db19ac16882d902d605b483d802b0f2a0b541f382b912ee26144c18979098705c408a84c28573197c15c83cb8ca2194c53e42b984fe1b3c15c872f05fe0bec0b882dd14d50ae638f868f05722ae4535811522650ae613f817105fe1cc438c86d7228a0ae41e5847f156d1b5e5368e1b158d0ae654c811505711b3e13f8a7f14f605c417f872f184616e4540914514ee1af623f83ca8d1f18842dc87f887cf0b4416c88eb02d623dc462827f11d20f5e16e90ab1c350f1e16e91e91c350ae6477817114ee1ccc542416d826a2b3a0b5c13502d62b3c16a813502d62e3416f816c82df11143f7917721de118423f84c1078e149401a91e282db05bc01581350f2a05ac0b682d10cd20ae45ac8b51169205c41eb872f05fe09fc4d743d7888a1944312870b0ed61e9c15187ef08c211fc2928b351f1a2d7215ccfff0e221b24129811517c5094e6368bec82df04d40b5816d01d20f9c5ea416b82da18e401582d50cd6197c1eb86510d1e) (ReplayFast.packedGroup 6 0x149a04bc2d1012d1436286938290e301844384b1d8c4a1fe2586c2c321952c1e31291fa888f18842234201804e0802582c067015d2bfe056946495f700bc85849998caa266257cc15f1af52b86060950a818b057c062400982be0022078c1f301e12b5e1c7856495a717246154ad187e6427a563c06528c5226e329889a946b172494343c7878e28d2529c637249129169b2936c878f294c1e3848514892b061b28338957f44240a94abb8b124d0255cc65b0cbe0952558c24922a12abe0748c471d3d2a96339818f1c992a6e22892f69533063c0884a93a5822a360f38a7c95173ff49788ada9513016406d4a879b4e36446718e1694df18c453749dd97a612045f549d9961a120457f49bf93ba18ec4ec93ad137d2a165b882dd167d2a065888481160529fe4d8858316bd29f631c9196847f0a3c0748343047d04de089813694f703349724a778bfa117253ac2d91e3529ae01f804102b126262c48988946716245194a3d8b7a16ec51e4a69896e19cc7c24a638b9a3de24c4c571131128ce2b889bc93d7005c7dd85cd13d51426284948086030c0484349ed8b8a14242b4853293d719342b491150a65279e3298b4a832702ac0c949e5895619b24ecc48113b22f324eec56d0b064eb424089dc93b315dc4ed49bf937e27aa4ebca07148e4ba452849cb85ae4c5a4dfc57717c926e616b91e688db12e423284b9089e4b0c23649b784aa1e5412c41919e6a064405749ab895653124d4c5bd1991269e26683bb0945268e168943a88a7114c9df4797897a1e5a4cbc44527563ffa27ec4b509f926561de85ac931f0b6404684bd02a926165d18a9f0b72314c4e641d38ce606240e9497992f22e9a4bec0e91f5d25e604a8ba315e625e42dc90088c2712f430949799f2a2e8a4b5c4b70306049c0a9495f8bae02ba1a4c95f15c2257c1a48b1c92bf2cdc16e8af292b709647b4879492b31884426495381be44aa3bfc77f0931250683785b4927724ec4a083c5078636fa4a0cedb079a370249dcdc31dd60f2476e46a59b8e008c05986a489370b6424d4191832213f2481c1b5229123ce8379102898f15fc26348ef8242129a3cbc08d229a3efc9ed8fdd02ad17de1a189030bea17dc3d192568ebf407c921461385b202349ed8157074a4d3227cc5111e81126e2e7808d04b511062dc8ff686170b44479409784364cbc1ab40958ca22e6c994830b0ca22e6c8b78441012a0edc164808e812b110404a8b9f061645bc5c88437084213e43af849b1b2a24dc51b8073186a025c01f8c1e8937142c2e28651173645bc16982c92776126c29986130b1e24ea3afc4bf173e17cc5d393f50f2d13e604a8437173e2e44210844119f213e44a084d918d20abc8078b69139a09fc65b44f98a1617145cb8651173645bc2fe85f3174e4fd462a89370a6615a44a991ac888319445cd8451172e02545d184f90ebe45bc185865117360edc1648d95146e24dc25f84410bfe19542fd88ef0a222e942b58a9f01d207046b382a091df3c5431383b7215a342447784170c6a1762164c2d305924f22220cb9f172e19445cd916f0bfa17cc5d393f51f2a11048d68a9f02ce037c07491f7126d1d7e3288fc3173502563288b9b099619445cd916f012a1d7c73f808e8ebf02542e28651173612ac8b786291b062da42858b9717222564337875f221a24dc3df8a37153e03a413e80731886408400049598ca22e6c2288ba70a1617148b7865117362e5c2ff85f3223e24dc299856912a63ebc54f40958ca22e6c4478ba3012a10ac7c14095972e19445cd916f0bf62e441a189590cde02543af82cf05a224dc5b48a37153e09f403981c112d525665c885f30bf62e9c7ca8f3d13d9254e0748a9e929b25341618f1492a3105c835494d8b8e0edc18785b10a22425a185c30b055e0bca4a0c951172124ee4e68ba50c4e496457981dd1931200e8908e7f0c2a200a27ccba3172e2e7c5c88437127502565cb916f0ca22e6c337875f126e12ac31392b5128217142e48b91174628dc1a18073185a025493884f8861719445cd830b12a6253432884cb173525361858651173625344a9d32927e925363288b9b095644a486383bb2466446a185cba7129a2e7c54f830b097e254c5cb8651173612b42268ba70caa48124a9c651173645bc2f991c501be03a449b900323ed0c2e4a68b9f0ca22e6c1858b97089a44845c8843712a3108467a430b953e25345d38651173645bc8e280df01d224dc3af91f7061619d24a6cba70ca22e6c32a8a9f129a2e5c226935924d925363288b9b22de471406f80e9126e060c8fb494b85a647ca4a4c7b1144d24ee210893a900712bc1db830f230a129a3f0c80328da007a3afc7e1243216943af4947a0de186a395c27f0e55250625790468a8308342a0493b8686337a499c5c90cd924c62e58f5e925f19447a3492d85860492494c0d9015d24961b88e948bdf09bc2f749239dce3a2c2a38efc924316fca58491f83e2301a48cc5c90b5d05f625b82d70ce618a42e2866c82f319447fb409982fa02640bc491786e2397248ac3f3069d244e24783be921f0b74a118f2a921b1e7438594f30fe5067e147819e92130b6404685cf04b9241616c85cd27d9240e2df8f7e920316fc7fb48fd8a024dfa33bd1e321dd141628286768a4f14042b5852691ef06149f148f5843a)) (q (ReplayFast.packedGroup 6 0x540098017006e079c4d5859f2246172416a8c1f1c9a366c4f2830506ea025a42bc6311605061e60f8acb131a2ab42c18e03030e2b142fb9378830f380c6f08d5927a2215c0c38bc0960b17249428c1b0f562c12701cc1f15962ab44c68de11d7e2b142c185bf1d822a0c8918cff04e6380a75fcc1f159626342c18ebf1bc12f6e3158bda9d7f2ab460f8acb0b7e3afc763ca831d83194c67f8ff69d7f307c5658aad0b7e215c8918ad3178e306c67f8273002e00dc8b589ab083e2a7a753c09713461044a194e978b92086c881895f17ad35660e9912305e92a663fc8a78935719cc0c78a99135635fc182809697b717245ed4999933235647fb4a3b94761e9a6f0cc1f15763782749c57b0b1225ba6f0cde1183e39626f0cde10572307c7498999263a1f1472e4e938572266451d90091431378660f8acb162e378452c4e5d8c7e474467f4e5992ea27d48e8898c945b07b46cd49dd93ba0ca42408a2c93bb45244ee4e5792ea27d4979898c9c9b321464e81f3182d36fe30f8a770f4d27466df89d0866f318419b4e3d80d201b425348b58ce622d231ec483067a18f271dc5bb148120fe05c883e9c6f112c4054a778ca2293a31ec61f14ee1f1431e85f3220129de3b58a769c63436c54a4bc196422f048b84e2b897603e49fb49cb8976272a713c41f177125f6318897c9c4b0b9c918933a9c4316f42dd8a109c3703a49d594449c2f16ec3204e078ca24752701c63f0f961a243204dff8b7616f45014dfd8b9a09726fbca9f083e2ab26f7c653136105ee0bd82e69bcf40245814de5973e107c5d948ef876e3424257835720a2105c47747d78fae42326f0c1bb0a95375e1db8d0920a2102c1f14a7794ee1e9a6eac1ef2029374e2ab83791861347e68f834893cb19cc4f24dcb8906493a6e0c5bf0b8228426dfc5bf0b8225a25b9cb730ca63fdc2fa8631293633e25b9cadf144218c40de8b7293a325bc2e189d0945b2f4c5e889e121a6292a3feca2d0ff936ce95c83ec94a316f46a48a510b7212045234db18b92114a6d3c55928d5218e03580670152218a0f0c1e11fd20aa2516c27f145936861d880ae9b3b16f46b64d998cb614e21bac3791afa0dd41cf8984956300fc55849d9a3aa27647fb4a2d84f628b215dc2bb21de36561068d8d874a42526c4c1bd19f1361e13f8ff29af718542d64beb8b8a07ac5f58534943b19443298a1c9adb09ec8b64cc987360e842028cc8988f15a423a4a3f8b7a16ec51f4bbd885e35f2528c5b914a12bc65788c47177935a69d286809acb09cc96c4d5f9e6a0e726aec6212081250e5248ba900e6250a6adcd991bae00025e3cad3007a306a4cacbc700d641bc4ca801e9ab317d467c4d55882e4142580c571162513ee89984fb1e552766317863113b129462de8a5087d312f41db83e9160113ee106811309f534763288be2922f347472c8383122d35262de85b914ad351601e82148b4314642d0419383264aaa6a1d2c707d5168683785a100d62f1a6a0c36320a134fe2e383b5085e4b7a69ec11f096211541de84a89a7340245ba4cc981a610f23c9c7bd226e468c3c9845885bb2d6c5c382dd1621169e05585d88b43169c2d08cc89a6b16f45254d338ca22c22610cc2104a934c68048b169a3f3b1424191929a3715ec2fb4b8f9e4a2e3a689c42f0b8e3d7a5dac5bb0b722ed2687c66f0c9533e631092cc99c71e7c30185289993145c5e38f730bb132661da90ac98db0eec8674c698ca62d7a51dc5bd0b7616e451d4c57a6d618fa61ac3b52129114e8da8452924b249461a8387071a3b0261acd4106fe34f2492c9251a852f0606c840908750e2e039940887032f041c08391070a0e2c6ac42578a16171412b43719996342c1b88d99000230d40968dd488a7114c00f4c55a27e477c6184c4787060ddc75f4c359bca0dc46f34c2d8a22315a5e0c38117820e1c1bf8d6c9783357c1c68f1687032f046168381070635ba616cd6907123c8a5c7cb8f08422e72615d42f06412faea3c8d8528a525e65cc897897b712cc7bc4b83a46a2e0a5eccef51dc20f346e349418876102c7ef80ad12812f5e9f385ae979b35749298d6497932f1c2ec93e70a2e3dca5e3c5af0b6201b48374bc19e323c4c1c78d5a924b52bc76342279cc636d41138e788e070e1c1bd8ed88db724945e04003817a098414087030d2a1b6c0014bc5880e091a5e0cd351a620db46994925924a0e0c1bb8e92924b249474b4bbf804a008c0004bbd9a7a0db469f4b99a4222e647108d4c97072e0c76f4b99a41235225c2c0d708792e0e6a783711dcd2e06370820a96fb44246b94b7b89064b9a5bad30515f9111e31f87c50f8e1e742234b7393323fda421c06b00ce210a5b2c4bf26212d860da919c96bb254c4574b598c0211821eac4210b7647047a583d50be251d4132815f1f992d5e241875e8c271fbc06f861296ab01ac033825a96a322746974b4f836a152a546c591151925f6147897c968f008c8744b4580ce007a5a1c2dd20012cd616e91330256532a149cde1052611b2599c041039d2cbe0df92f0965b4d2c4734a938b222a4a548c1dd15212c960fb8ea893ff4c6c8ba81bd13fd284e8e88a1295f702cc57d45f7890217da47bc2d511ed2c8e0598f0c933317cc4cc400987ea0022568c0c315a129f62c88a7c964319cc7c745278b72) (q (ReplayFast.packedGroup 6 0x2ba235cfff2366510a220c4670bed0f563e687990f961a243e28759225a0f521ecc967003d0b8e0e68186835f1c6c540417b8b823622070c57b0ff211ac0d7817b05c647442a581b506ea0384465437585a2086c60d8c9901160bcc52242e38c6218fc3e38621152a16e41718a0d0e1a52c455e42e38c7e1f2c34485c711a23cb425783b71f6d05ee0d7846b14e6474450c85b90e1a34cc1ba817a835f1fe4235897709f606bc318819f0c7e1f1438f83d908822cd4171824c888318c431f87c50e16511422082e3163d0f663fc86310c7e1f3c39b87c50e3e152c0da846b0b8e24ac48e802b297506be27d897712fa1ec43e292d70c7e242c58c85f30bf216e474f802b1a222c0c0da8c2d07b206bc14c497d8d1e2b7a27dc7f908d633fc31f87c50f8e1c7c4be8a9509f65084396c6210e5925f667f863f0f8a1a3c52f49778ff2213431f87c50e3e25dc8e88a19033e28bc4738b35144125de3fc884d0c7e1f142358a7312ee0f2e2dc83ca92ef1c7c54a84fb89f62a0a0e1cc1b0386022c9b14969a752067a4b3c21d14892136318884d19fd234631f87c5119f474498e865115791fe62bd87f887671444386875507660c3c463c219003d1fe646788c708d61fe4171c5b909720b8a3fcc46b0c4233fc31f85b90f8a1fe4541870d23422af2463c8d1118d234e2e784b51c663de430586c091a316e46ac48c7919e23442358ab7118e2b142dc870d0902381c55e48d188d6173c25a8e331ef2182c36088c6919f233c46880e18b720382468c8cf08d618845068e5d0b7a1f143d38651157a44147c18d452269233e4678a0d0b824cb44cc48cfa3a2232e50c8a4b12fa239a463ccff150611063298440909b474450c43cb8c421e9c8ce83cb03822872401c73920e51d5604591048e1b0edc1ab80970c2a200a360c21b0f56021405746418ba208348af446b8a3611aa2c1c21b27a914961a08dca8a3f19444f4446b8af611ac00884e3836a5392235c46b09c600440da8aa71331138e2c1897e88d715ec2df8011036a2662008c2e7183e00445db433b852e06ca173c4e305ce147c2dd833b08d627940088c1f030e187c4ae932718d24b8c5f4446b8676004460f895d14b201cc5f481712686037c89a8bdf0ca226a2173c4e30b76147c45080df0022307c173846b0ca24ca45ef446b9142037c259844b08d63e6c580828d1859147e60f80111595138e2dd8c1f00222aec4ae8bd11bc22b2a19dcc1f030e00445c442e586861182171d3a905cd08fe70c8aac838743ec7d69122837303a4151852525a5038617380df226a474453b8374802303840088583030e06e4318863f0f8a1c2c59781c3047e0a6e60d9013224508fe2c18a031c06147a0e1cc1f0c3e2a9c54c41b98eaa299208ec48f06f103862df80110b06111c1a1899918a616fc2c18ec70572279455b40118af600444c98631119e187c31f87c50e1603844bf91d1288a25a44e789e50ff22692070c011132618c40c389b30c7e1f1438f88cf183e27444bf8e5b0c82279459a89a4802315ec0084071a8f252f2008c0710b7e038468881b90386111c17383430676037c14d811d133e18c4804863f0ca2194c3e1871528e600444f091351142278a08ec8d1118e44d4804865111a503860c380711322061c46585bf23a2402411f89670ca626d44f289a080e316fc223834312ee260480486512652260a008c6310c7e1f3c39b87cd0f321f2c34487c50e161b14070817121e61c34008867d05ca0b8c360811d21e201c41e68fe52382100c27144478c3e111c2fa85f3109908fe2df823e8bef2b1455b85f715592a9e2dc8aa69c0717042df8a029bc303a4173c2e70be617fc7d74aa78b762a9a0d9c5190365095e6d482568f2f0b643cb46bd83ee1af264cc51719312c36312907e8f6f18843db42bd857a2c3255fc4b7157d2c169b094c6903f188c40f494d8ca623c23f0ce3d0fc1200e4a688028d7b0fcc35e41358b7204d215ac0ab056908061c48200835702f40d54a2d83da165c5168fb91b5528b62cb8a2c92a734e48ea46418b7e233c4e7897d1325147e0de8998830f307c55d818686eb254c1734187830e0dd42dc8e1906ea061c5828de11c4a2f0470182d50b72187c75f865318a627bc28f928d0eba1a243204ebf86ea061c5828de11c4a2f0470189b1037e461c06f88ea9c073afc70189d5167e06fc44d4e039c0627842fb89ee9d7f16fc4ea8bb3167e2eac0df93e49c4b0dd40c385b91c4a4e7c62986532012267a712c3750b72061c6f089e51ab1380e2df8c52960b0dd40c38de117b62c1470193d10b724e7c70c865318a627841a193b901de3892701cb051bc22f6c1ba81870b72380c70ccc5313a9380e70186530522314c46e8e9f13c1380e4d8824d169606fc1a1922e960b37845ed8375030e307c58292eb1ab3314c4cf88dd12fa27821bac1871bc2307c1ba8be925d635645af86531a61356660f8bc113ca25749748bd086eb307c0c38de125d60dd45af865305222f6c5e88e9f23aa3e6c4ae80ef27a10dd660f89f51bc22c141ba46418b9242f470c8641238209cc2e8825d00de021c88b83a520de16b25e0c5c918364a140338087015e41bc3d549a790fa12dc4d380ae960b4f443058b0495a70d5c3d583be93cb2f1c89549ab8b7e4c821bacc1f0c76448c5698bc71836) (ReplayFast.packedGroup 6 0x151c7414185830a02ba5a6c1cd190a2d1ea4f8b47293a4cdc5054b4793e6527452b4b418c6a4d5a59ac5bd27152c7e32b93091fed1b06285942905a2086c61a93630d82160a580c58f28e12ad63b5870b0372308a559c57504f607749af934a92932f3c4a44a298b1236724e7c1bf04661bdc7c4879f26a6180c3f949bb939e26ec13d8a28954707245514aa7834a0a6254cc0c925c92a3e1e6834786da1a8439f8fe3064a40941a3853d2391222e32d888a950315a43e846718ce245d454781bb1451291e52392ff156517be7408d471d9a36f42f78ed688df11bc7ba474b8b7235a2220c74b088129de25785c71bad232e892861706ad1d2e16985c7076e232c73f860d0c2a139c3a54a6ba2f64252434cf2d10d23ca2214cc1f0a164d442e59051212a30c4055842903660f9401f923a94bf0b44285821b28523264526d3630b05291633989e2948706d444d4869836a21a24f1c62913c528b63129236944b08ec0e644f1879a13c48124a2383de2f5a50ec3f107861f624ffc27f04f6288a234cf2f08d1278e2e58f3686ef342c46c83771995277682d856693a3105c83049cf84fe09f44b749b582e213924c0c9831302451a4d9c5d728a526a6807825c91b3236471188d9235237624d3cd5b1bb60dbc6654993932635aa4d2c0bd241d2686960801f039252924c9cbcd06ee0e0c78849838b9a143c0e38538930318546288f2e83633da40d8497f881641424becdcf000125de2858bd692d716f48d2938a92cf19445ef495192ba2b2c0748bd092830904866492f8b920ef427f83ce919f03a44ef487d8ca62882296c6210a590fa62e383e88cd3350c21b43218cb619a4190435987720d623f0c3b527b51e4e2e087928f470b5c0c088d08f27070467c4215807e0852296c7930bf617f43d1852c8d672eec1a18bd4836306c46104139885e12d42e383e31a260e94037892f16ca04e2338c51b13fd144e44e906301a60fb2274c0871c550e0604586b28583171c1da92de821b02142e380e10c76146c086838105b2144c217859f0af64664274914d216a0b02289c43103be0edc2e387f9011a0b6425e818303a205540d28127099f0bcc87d438187020f2e23380e0870304341e5842f099e0e021e5c10d01c218ec28d93f30796498464c8d3f082e1764a3c859f0a250f2e0708085021a4fcc719818309fa197c46886710fc215ec1e5484d8a22257c92f47f9897a4dc21e5c84d0c7e0f2c3e244cf8a36261424185810ff10e0604280e1070218ec28d82b1099e2aec77d438181c2119c042810d0c76146c1c0842f0b3e15ec9fd4381821a03842e3863b0a3621f41da8d3f1ec626142cf889d070121f60708085021a060c27e8e3309ea197c4688671050e18ec28d82b1039a15ec73886430f8a1dac3f0818305de25ac76993f101be464c3f78a248fc30bcc1ec474b8b8e3d8c2d690ad01061b3a338c5c7076e13347b18083015d13fe6aa85ac821b15ec0864431811a171c25e8909216a0fb2086c0e108ce0384218808d220a13fc08684310b721d2a27fc0e1086218ec04282b10a36133c66986751b99133e04682210782167c1b592151b8a20dc6a7443181c210c423385c701c212f42dc810d099e2ad433892b907d110c62dc80e10862213422084fe886316e4218474b81c202342e38ff7133206d460d85fd0ca6194404682d91682444c5a644cf9fee19443a591d1099d1d2e5218481149913fe99a8653150647445104441919618541d744318c861f144678dbe879f12c43f0435f876a145c9c6430d88623eca042c57b010906ce2e383b108164b7a042c0e108ce02120d7c59f0b2e0d7c1ce408581c20604042410d8c6206ba042c4410366173c070808d097a5254042860b021a1d2c18191b883a74ae47df408581c211040d9808d097a5254034810d0e96021474b82f4821b038422081b3011a12f4a4a80690b9e074c31d851b021a36cc55a43019d4e1c12086c08d229a088417b8129021a167c90a836b0602353c3e98dc48603173c0468221097a04a4160830d182a1f4c61b42c1a372242410c90e6821b3bec0868e5f1e1637246b7815d168d06ce0708181079e146c0e684410b8e038425e863b0366182c288804b060228b472c41b38882171c0d982b9a36a31ea0d9c0e10882074c2e384bd036616e455a82b911a6020c6d942b98a364dac79e89dc8367038416b844111a2074c1e783af0a36073427f88d301063e1c92a891d0ba221f41398101062e355c1608c991cb2007c15c81b31b0a39ca48ed261123a457a27fc0e108820f3c16b88d109fe171c2d38bd724c2247610e801e89ff146c31d8597088213fc0f6891d2086176248ec51b039a247473b8e9d03e23b2248ec51b1cb1234e4af84fe91a303cc9d343cf8a3616e45b98e588097146428b86170b8e12f41e7804b0b560faa465c3b7279121f632187cb0d122b0a27fc5c71b4216b21d7c4bd076e342473f811f12a1074e070844109fe12f40468189292a21f446982f5024e0ebc0e944ff8882038428d84ff164210bc4c284830ff32adc8e88a4a89ff0384220863b0a3619cc16b84bd208e2a94271c59f1a01110622084e3030d11060c381b50b7233fc79f84ff0a360b8c07084410b9217dc16b84b703122c849e88a6b0c1a07440d193cf0b6625044d38bbc8bef007494444fba79e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf14744837308ae121c07f877b0d5a34ba21ad4cd07860c9c8fc8692878b1c6c21b83c51d0e0dac741832708ae41ec0a68db5005e0f241a2873b0e821d0c34d945f24ee3a141fec3951a5d0f1638d82f9800a101421e42c3a9ea122213ac0ff1a5e076e1bd816986560fe4903927681930424723407980f21cea062c3f707ea3a44a568e8c81630f346c540a7a036430a002ce83000a36d40658e7b014e0312002ce8303b602a405580051c8e460c73d80b11a5e11c40b48e8924ee20dc34882250e7239e42f08e910b524a5c74340059d0602c46978e8b004611c467b869b0ece1a4c34f81691d1213740028b31143a10d2058ce8b000a11c40b48e890162031c0678db51c8e137474183cd019204a40968e29138e048c743848f07e2200c82e40c9818e36d40b48e891d060f3474580cf1c8e137423880b116621a8c35386d30ece109c0519088818b031c6978e8508e202c4014804d0d2205a474480798e864a4a002c1691d123a3400284d71d1500160b48e891d1a0fd423880791d0a00146da80c51c8e033c06a8d2f1cf6008c0648e87078a0b0c41f8275210103260678d2f01aa39ec06481691d120fd423880b103b6109c3b1869f0b561f220edc16907fa3a22062c05f008e05a474483f508e202c40ed80c50ec1076e06481691d120fd423881db1a5e034473d825f1cf20be43b28fe30b52517c74342f988e205a474480b1084e0f142d48e8683b705a474483f508e202c40ed87650f35076e238869524ed032674882f91cf6034406a8047019205a474483f508e202c42e984f11d0503266978e4700be05a47448471018a1a4493b400580f23a1474680051d0e031c69781691d123a0c050ca1d0ec61d4494b40058192391c0af80cb1cf6011c0b48e8907ea02c4002869504a6178429940058192391c0af80cb1cf6011c0b48e8907ea02c42f08e910b5239e412980051fc60282002c0c91c8e031c6978471000a33da050c47102d23a241fa834e80f3076c746807911123a1c0508d2f01a239ec132825f0a6714cc74840a191123a1c05081691d120fd423880b115c21a4434d878b0ece54fa570c47124ed22260b48e8907ea22243b1875102d23a2494b8e82911311c40b48e890162109c1e18e8280f301e40edcdb5019639ec053c1691d1217842f38e911d1e155c2d3407980be05a47448e8d07ea02c405580a9014e391c06791831a5e010c44486c303b638a47408d2f004639ec23881691d1202c493b86930d3e0ff403c488988e205a474480b10ec31d843cdc42707fb0f3474142c39a5e008c0218e7b00be05a474483f508e202c41e2883f084e420411082250ec247bc73c86c303b645ec71482c31d01029e746815f00be05a474483f508e202c4444879b014e1d84247842707820f141fe488982ce11c40b480431a5e016427a888888e305a47448e8b06fe3a0a21ac9c71d0d0ff61bc8e8685f305a42f08e8882eb3a24742836d1d0505a606c80d31a5e03346da8169211a008c058804d02ea504a0b4c0d302d234bc7458175870e3a0a0b4c6910e861b9c0b48e91019a36d406b8e47191e05d405080a302be05740ad8e8d1d0238a421a8121230a0acc73c91591cc611c4109c4771d0905d634b86d30d261a7c34886bb01a634bc06b8e47019a36d406c8e7b0162084c6f881312336426c0ba8b231cc6088417c8e7922f6068c74082b322a641c4714421384260ff24e3c129025a492c714478f906e16ae11285338b5239e2109c6930d3e1a4437381691d22034c69780d71c8e03346da80d91cf616a473c825f16460894094812d042638a4159812087fb1a4c34f80d31a5e03346da80d91cf63a1ca718e8507fa0e4c6968e830792436490691110442089428d8e63166639e21fece8729c63a1474386970da61a4c34f80d31a5e035c72380cd1b6a036473d83fd0a66135463591791c5204a491e43fd87fa3a0a299c0d71d16391c4e3847709b23a321fec27b21b105a67458e8301b239ec13280d31a5e010c0668db50046017c06b8e4701620e1c67b869102d23a34201815f0f3505a605880d901a603346da80d71c8e3a0c6978023070e33dc0b486970da61a4c34f8695008639ec0558c8f07fa38a4096815b15f62c8c03b807502ea1adc8c58e871cf20f0411082f91be21004207917b1d02010474282bf0b5616940e7832f0f1e3dd429943fd8d261a7c3488e8301b239ec0698d2f008603346da802300be035c72380b107fa2b84740807907923a1c24f924b024e04a45918479858639e203cc07900ee089409491851cf10ff6054840107fa3a1474391d7093e10ac7be41698d321c1c349869f0d2a39ec1328d2f008647bc731911120ce08a41e48129025a0a047438e2902d2462c92584031d1911c606980d7022202a423c8471069e0c8c78745358a6a079a626cc4d0cd9350e1db8a6a82af055c10692be9a7f047c1854d33839a0a1c73547e1983e36a43f08aa29a2750c43848f931fde43bc6ca90f8961b11140748b0c88d705c439b86cb05fe359495041338c4a194c2dd81331ef6195c7f7816708d523b631188ec88d71c4c2354cff8b9243ec10d861717ad332e2e68c51843625da5acc77116b130de1068d8d093130d68da895e977b19bc5de84f4979b15648c74bbd820a46aa5b9d3b100ed23f631788fd25ad2d9684e83551dc6) (ReplayFast.packedGroup 6 0x36d403483c91a4202c606e8e28812300246f88e8300663a34002809108121d1c73c8167000e3a1c13580b120b201a40338e29029e27dc6da87e507921b72058c0071d0e39e474180051cf602c41cc8f5b1cc6455c3788757209a2712058ce7b0bbe3a3a048c0371b6a3a2c7448e8d000e3a1c0048df101223a1474183c302820f0ca2c4091800a019c03cc413015d00de0048df1026202c2003ce83006e04a403c832f081a03ec0038e2902b63a340b180091be2037409d8db51d16420c35a86bb0236123c1df83db1d1235dc1134037827636d407d803702b63a340038e291d1600246f8800501220f6c7448e8306fe135c22d8487001237c406e87771f8e420c095822680f304ec6da80fb006e3a2c0048df1000a3a14062809107820f6c74480791d0503160ad8e8d1d163a140048df1000e38a406e8129018903ee0ad8e8d000e38a409d8db51d160e946978147044a02f47448e7b07b6073c5588e8506f60b0c09480fa858700246f880111d06116c161946084eb040c697415b800a1bba03cc07928b1001e0368005000e1b5474641418e7e1d94568400782823a2409d8db51d1609d417c813d1c8e3a0c06184d702be05dc36887790d721b3403683a5001237c4002837f2106001c0ad80ae85f309d409d8db5074a050474482251d16135c25f80091be24344741921b08b624f408184f484eb04ec6da83a502823a241128e8b09ae0fd40048df1025243441e08e830066116c1bf8275084e1d9439f877906960384246427582823a241d282250186089e0818e46844b34bc05f8146827704ec72380091be204c40a080b082770e9408182251d1a34bc745813b1c52089c05881292495089e275921c827702cc0048df1025e04ea112cd2f0166051a0e7ce8b001237c41ed8379226a53841c983951d063a3c23a8d2f08b602f473d8ab11cc634a429189da828f3a2c74380091be234bc01281471d120e3426b804d0d2e1dec8ad8e8282b71e2c3a183f509ae3a1c20684111d0a3a442ee94ed0a8a245424585d30c7e131419686c31f21051e7458d2f000a10140a3843d080a00246f88025000a0f041ed8db51d060e1c113812f11ae38a20a3cd2f09aa3a2c0048df1004a3a0c1c3845b291902c67448e8301620dfc74540b19d123a0c0048df11d16003659886a10d7202e422d9083001a02c20a0c0051fbd04ee35b8e8281f700246f880dd018b3a0c017d4612712420a004c009005e3a0c07d8e89078e489407f8d2f018a04ea07dc00901f648947418e8b01fe34bc1c3814081f703ec74284071d063a2c017800909aa323c34b877b028e056c7bb847301fe34bc1c3848b039e3a3c3268f0f01c211d46cd89c8839f3a0c745802f001203ec742922501fe34bc1c3847706d215449238011096a03f427b8d991309056e07d8e85005e002419891471a2d051e002802f001210bc6b18db50d2e1b4c26a80fd1c8e31ac6b08e28828300bc93b813a827f00a467b40fb8012489401780fb02774a9c6da40fb8276002403784b501f6387209dce8b005e00146b18db5027609d4743413b800a00bc6b18db501f73a2c741836f005e03fc69792770d221d0ca308e8d249603ea062ce8b071a49dc34d87670d2e1b4c059802f0012135421383f507ee0fc47468e911d0e492c036878f1c5239ec63580c51c8d00be741802f1b6a051c723813f1c52056c004812909aa03fc6978029017605dc3688695009a03261c38e8a805f3a0c01780b3016a0324697402f9d1600bc1e280fb9c52002426a838724ee1a5c3698c6b09e1028e1bc847c805f04a400484d5191e04ec0a08e47005e3a141b782f9079a0f247448e8701fe34bc6bc92771d1a1a4434b84e70e861b4c0bb85a301462d92017c13b1c8e00bc094800909aa03ec1e080770d461b4c0bb815f044903ee09d8e47005e04a400484d501f601dc34e86a30e721b4c0bb80a302be3a348eb8f511d0d03ee1e683c91d123a1c2038129000a475c09d8e8d1c8e35e41fe843a80130c8c1b584711d0603ec0048129039e0f041ed8db505f300bc1e28227a4ee02cc85741cf88e20be407d400981f611c4002800907b6358a004c3c508e203ec20283230012491c1b58db5000a10f41e088370e8e089a07dce8b039e03ec6da422588ee3a320e7c5331d1e193407f8323074234bc7418e87064e11c41b580b3079220dc90782210a36148c7318041039e39e4112905b1cf514ce07f8d2f1d0e11c4191836b07263a1429980fb88e23a0c00280ff1a5e019c07d8129028e391c6bc90571d1903ee01e800901f5166e697805124ee34b46cd8feb1b6914ce0b48db488e33a0c7458e8908e23a3426b83f501fa391c07f8d2f299a35e434d81290ece0f1c3ec4471864603fc2cd43c7800a0f041e68d631b690c8e29983230b3e23347474323801214cc7458a9d01be00242998e8b192216ac19185bd078d0c8e11085b70a6611c428d8e831d1634bc1c3921f0b7620dc6da806704922a8c73d8323134916ae9bd8aec8a6714cc74180051eb23a242388d2f299a1a443a19293042514ce31d80050a66236c69745339d163a347418029070e13c426c916919ed11c600288da878b03fc697400981fe34bc74583c51d120e342388e8508ae11dc74684d7090e03f43ba8e470f160022238ce8b078a3a2423884dd09e303f472344719d16)) (q (ReplayFast.packedGroup 6 0x359a205c0e9037e0a8c2958b590e210ff60dd889a87f716f406143f5812a131a1f8c48323c10f863288860822f196c4d4811687bf1944586431b863622ba144cda9051103ee16c80fa87b7361429a4359889e0d621e3c2d909d10f164f585f6827f0e1c09f403781ae00da007c5d7001d0f0e2e488ee832319cc0c84395a85a36ca1a5c56b0f6d08d62de8234868b14442d0400383ee000a115c22904564d12198d3af28a50cb630f8b1e86470a8c0da846a864316f451b42f98c4a45840dd928e82771dac3c0813a85cf17444b542c99e52150451342c385a6252c164811f0b4a0b2a098c2c30b82070413e82390c4a3dac151813127310b0e0e085c125010aee9e7866711ed0a2609e8c1e84eb142c1879029220909c628689a084d740fc853416d84f606ec0b6935284cb40742fd84c684af15d475a424f867e111a113c70b165d089605991650e2d084e16a893284030f0417341db8cae44f439b841905fe059ca3e41cf896a459a0dbd4791f7a09520bac0e911d905a619e923882c73b4c766837b1a8d056e7dd902724f5055e08a8d12800f001c0a8cb251a8d053e31492ca82970b7c4fa934914b105264af944a828f1e0c39082ba828318a4531413d8a160d5c0e381c927ad04ee2228612823712f416c808d02ae126a051cd37014503ee043825881e312d495a40e59aa607dc75b40c9a87a354a061c6250a7d02ee2de8625037625ac2a08f3a813b16e40df80e50bfe46ea049c1bf04fe16e48ce8b80812302c4049809d012216e44cc40b185be024e048809d1f4a02c404982b1137607341438e671c9219c417f872f0e621c2c3e3863f0bf2030c06f80ba818732bc0e68e671bf2030c1948481148e486c51d40c3839a060c07840bb853e2b2a049c0c30b3e0dac2cb89bb013a0244143809301920ac405d40f1802203b690d8950817714f40e68e671a76009c05d8cf701e21a4400287430ab2157475b94ed1d5903260b381cd0c620ac431f8e67022234ec3e587cf0ce2037c0218027017633dc3448737033e1a5417d8987140e213c0ae85bd1ada54ac79640938186167c1b585970a7a26ec0e6828707320e5c1588e671d563abc7568035112e40941928dbb0e8a421404940c39376027414382b11d6902c64dd828705623ac2050c2871cd1027e25a84b7002102760488fa505623a4c143857b137632bc2bd8589133616f432b87131cad024614387fd039a2d1c1588e66805f0a241904025805637f2004c41508160e6a002ce831d16027c1b580091be202746978025012200bc72380071d0e323c193845b086a3a2420383931d1e080473180050d2649dc028859b1b6a34b40a4814b156205441f04005801237c4745845b013a34bc0038e87064e024404f802506d610d474483931d1e0804731802f1c8e001439e8fc7068a0f041e48db525ca04a409e80b12105027e04e8d2f1d0603247418091005e391c0038e87001237c40028e8b2256116c23d809f07820f246da80a107860f7c74440a18782343c0c18b9515320b9a04fc0091be23a0c745845b013a001c743809f1d1a0fec1938d2f004a00bc72383450e761d0439c869b074e35d493b848f1c5249446da409f88ee024204ec02f044d02460178e4702063a14697809106f63a2a048c0091be2009404f80910252001c7438e850656011c0178e4700ca323c0b4945f013a36d43a68fc7027a1a6c71480512816037405e867b01da39ec0db814b1cc600fc127409f82ea00bc7238e89013e02fc13a409f800e3a1c742945f0e9a1a6c0178e47001237c4a058274812300bc72380071d0e3a1419580091be200140818d2f004a3a2c0ed837b1b6a517c04e87490e7a3a0c3bd945908b60f0424492e505cd00de2758438805f3a0c04f802f006e36d40488e8909b6001c74380a116a1027e048802f1d12136c06180071d0e0fec0048df106d63a0c01983270786109c3b2873f28ae3a2a04dc3c91b5900be01780071d0e3a0c193809107f6057c03280091be23a2c22d80c51a5e026c714809f091e03ec09188eb02360dbc7428f4f1d163a0c0038e87064e00246f8845b0122026c71480fb00ca0fec0af802f018a34bc04f848f0246049c475811b070a3a3c169816724d2435a08dc0911d16136400380051b022e4c742889f172a095c4c240fb800e3a1c0328e8301220fec0af802f018a34bc0048df108b60c9c1b583951b023a1204fce8301223a2c0048df108b6136404f877501f60dac24340fb9d16027c3ba80091be2001c74380911d060fec22d84d9064e001457c84870f1a0dbc3a88e85074e101c826409f800e3a1c048878b15f1026e06e812b0922420c35f9228805f00bc0b38009022100be0038e871d060c9c04880091be200bc1b583951d0a20cc745402f812212fc00380091be200bc06e8e2901f6049c9fe8120805f046c73d8f571cc6027c04d8e830122057c0038e87001237c4002802f1cf209ac0cc8e91158e3fe486f86d300d2019c26a8d9102ed00be08d8e7b1d0602440048df100d6416c742813b005e3a2a09dc0091be204a40988a051b69046e002825f04ca39e4748806b1ff103ee0348005015e102c748827104d611e474040919d1a001c743809107f2084a062c043070e02ec7e0813e8123059c0048111001237c47458e8308b63a340038e87000a0244748912f1eca) (ReplayFast.packedGroup 6 0x1256379884488f7019402f85bf22610d1638f86c500c2017c3798344889f2194978884e888f213c379887887a71e0438f806100ca06e422386f307a5111e3c0871f10ea1bcc0dc443980c2017c3f8910710b90f4e87788768373018403281b8878f221406c8085117a21541e387c507a61c2c02e8c1f027a06d49aa817287a71c7c379870b092a21621e3c7c506d31c2c41c885510424d2c4354345a20e1fda0dcc84521de21220a2c68f107903661e38885028a036441c4145904205140dd8854828b2154312827d00be018c33c85ff089d03660a280d900c2019402f88b1101a06e445390ef0f121b2c21c41b98372489445b41b981b220341e3814500c2019402f88b1110a215487981710d8e1dfc7c48445114e2d74435414590aa111c46083c7110a051433788b721e605c4364873523fe20820a2c34510f60b441e38885088e23043138061028a22dc879817106d20f4c36388a7221a3e243b680e910b612bc96981b911320cf445e9145111905161a2887b05a20514460444781b220321b4c3d329550d1606c880d068a44d406f8368868b018402f88a7068a1c943648439a20e215212dc87305122252122c621247d051625583d32569036646083c70872036444281452522017c031883910aa18942234145828a03642208885116e20e4032805f00c608d437d875d0b41074e03186f50469051606c883910f60184031885527de208206cc0d904b60184032846708f503660a282451f7e01740e984bd01b21c12122c24504b734fc12d436986d2215212dc25b028a441212dc4b1028a0b6445b825b02aa2264438806100be10841dd8b851b3d096e032825b028a017c27d8daf218a136a27dc167028a13ec12dd21d04b513ee25882d902b2019402f805d00c636e410c84fb01e703cc00f44fb802e145c560892e89b705142588c6d05b22c1212dc4b118da11440a2805d27a60ef42e484b105b2189c58280f3079e086438c85d904b618d4787447b90f622c445390ef0f121c9c1a2c6f310a905160468145048b018403284db116d05160a284b1116e0d14046824508422262122c2d90c4e018403280631c7e38b4122823d0b5247cc7178e430bbe38d43238e40868b45048344145828a196c23d84fb0102021c1a285ad0b66086436783ce8b43445c44c459b868a0d5a27dc8b7011a018403284db80be226423388b1114e445c3c290ee88f711ec0a2921d0cb6021c04684db079e0eec1a281a52145136e90e808d02c6021c02e8a53003d11ee0a2865b00ba11ec264c081010e023469f821b0292058c5e4447b88f60ef4093447b80ba051490e865b010e023423d8ab909920f3c81f83be8993020404685a10e320eec61a85d888f7021c4634145828a189c21d4439a8fe0f1c21c885488cb44cc41d443988720b4c41c806100be018c43d86f31f3a1c8c0dd86f9046a2052227c05f00c6111e11a85bd1e7110e61e993ec87e3172410d84fa878f0abc4604369a24e1bca01ec63b00790d9630a844d089e058c56983c7003d0d6e2c083f0854f3cac1538b430f8108fe11f83cb06b62c4468d8b0286b70d6c2df81b106b22f2c525857b087240242a582731a56279a1acc5bf06860d621adcac51a362ada11fc5b9021a08fa1acc57b088d06c6042810d0af617044cc81bd206227bc21c89d4821318ec04840a3a1e61fb2033c4db158900f6003912b00ce042406f803d08ce48947d5810b2652028c0708ba303624a2c49d8485175d019e1588066814734745f98b1b17762b3c2df937a80cf019c895803d08ce001c9129329014606c41ac835b086e24ea1adc93916de05c45d84359a65203dc23380110667058c0e841b186f203fc5c140a3974603845ce893502e22d9a033c467000e019c5d180e1174d019e0039225086e3944727837f1ca500f6233912b020243446b180ab1ae200f403380070056112c315922508ca4ca43338f7d06b211f40d880a3003e0d941b4904f06660d5a1acc47b12f1036606c84370b9e19a218cc95b04a90bb6815825c800f4ca438d800702c700742d04007a25600ac22591c720f6001c0b1865d1c6e0bb45498c1f02020c62176d12b020217dc2d54163803236a42cd4007800e0536034806d11960ba2003d3290e36112c00385a11015001e89580ff244a1c6c1ad912b09924e34664856906b2168c2d581b520f619747da80df08964ca48e3802b0c560e740a6918d1fc21c1417685a918c230b44a381ef0c5a174c762800702c5174ea108ff70c7e1f1438582a3110116ae83d865d1f6a44ac333844b244a471c233871b005618ac60f8bc716aa308426482191c6e0a649db835b271a165c66445a3820244aa2d0c5c90a3208642b74217803e4d8c10b459b8cce07445aa456f8b5e209c2d9456b853a2b122a8d3232782048a2a2c6571f361c4c14882a3135e06ec50f453580760e720bdc5010ade05ea299ca8f218514ae0d087948a4706fc2b790388a2b14442ab83790b591436147863309ef1c5415540098012176227ac25d00763ea218cc5cd05aa332c4bb917d05ea0c62278c96101d22f4a0b1c1630bdd13a6849887e89b73ffc5ad44c5815a14544e8448da4463532245c6571aba1c4ca7944878686539a23cc4c7139911c6280879288770b6449944398c3e10849c885f322d510d613f8e16884f140459781bf0ade))) (q (q (ReplayFast.packedGroup 6 0xdc0678e5501a2034c44e8e05002623546e38e0521361a8c3698ef51df642240af84771dfd00de774800d01a63bd406780d1113a015477d8373139a03fc72a84dd1d6a371c702801311aa426c35186d304fe0262009ceb51b8e08841149045204e39ca006c05b00723b84702800d1dfe004c7748efb064a116c1b78d8102063952009c00d1dfe016c01c802120c6227401b8129002500de0818ee11c0a3bec22d8dc71caa23540af84d91b5a432404d83c117b208041108eef06f2101c32791351285004e006805b20c60084009889d00fa3bec6e38eff27d639540af84d921921d1ca13400d806e418c44e805b002600e403c800d1c0a3b847398efb08b60dbc47589cd152e06ec0df8a3123da2e8a03cce051dc2371c094812f1c723bec091924b091e3bbc1e480791dd20dbc0b7400d801a00de23b8ee8801b016c01c8e051dc200840098015113a371c192800d1dea00dc72a80b501f238e4091924b091e3bbc1fc83c916e60e9a07cc89d1b8e016c00a80131dc200e4702800d1dea00dc72a80f920c6037477d845b06de193c6908201126900de01b8efb08da2fba07cc41308123ba40068ef480fb04a402d80391c0a3b848318e730042004c44e8dc701f23ba40068ef520ae101477f8eef0792046c350900d00fa444472a82211d6a0604142411b9fc6518477d400d9dc2016c01c8e05113a371c1b6800d1df503e61f78ee11b8e10342038eef1dea2f641938b310d3a1ce41d440d985da1fa2051c39d0b39021e5628ad90ad50196467898a80c7037c08d40618c46195a02fcaab11f201cc505405da7c22a7a01ec82101b200f43e294a110d500f602f81b506d200f460d80a301b201740088087078e0bdc69f816305a2086c9ea861706ae48ac453405d878e0bdc1ba403d8e3e0f1c030803d08ca20f201ec05f036a028c1b4803d0e3e1c2c06c805d0de621d442c8631115e18fc06f8521088e043407083652781017e03183690e160f1c17b82d100be20ec14e828d0b05017e385805f09f601941b485c9007a036431892f10c7e15a423380e1109e142c144941b15a5019602f836901b2018c032849708ce0434451406580c60da438583c705ee036402e8a5f01c2113a031c71f0e160f1c030806322661bcc41d405f81460da43ac86c5078e0bdc02e806100be03e40a280651a7e04f40dc847b109e441c40341b980c2017c42091070ff501960a287590e3e0194223847b0ba50196051814500ca01843c090ef06d2172438f83c705ee017402f86290392071c11a81b90956096c16c8a75146a0f3c11d8241099a13b427380af02b2055406d849f216d06e63ac806500be445c45b414588ae0da4118814481f30194030878121de22c2051c06500c21e048778369183e136c03280610f0243bc1b487590e3e0f1c17b80d90022168423d85ee80c703e441e403d807a06e436283c7244a2b1423380a2807b00f438f86f30e16018c07cd2f110b1018e38f86f3007a06d460f8447037e204a01ec1b90f021c2c37a806100ca00f40e18063036a0a8c14e80df0c0a44d407c82370932224a07cc06100ca074a031c1c3007a03640dc87c70f021c2c37a861f00be018c60f801109764af407c8345115620b4490883081f30b4c02e9135023e34f407c936311ea007a0e1c1b90e160f1c0e181b50546037c14e8605007a1bd402f8063226a0ec4418940510310ec63c0806100ca12620d9c5c7076206cc2d641d3893220c20e1c1c3051e307c06c810d10c9070e01e83c701b206e438582f70c760a7c06f8c5d012100f61e387cf0e6e1c2c02e821b007a32640e1870d078e06d4151829d01be0a3489290fb05b60bf40b3914d024500f638581b9078e03640e982f700790d160308065093222b20e9cc1f036a0a741468173851205ca0dcc71f00ba10e40e981b91122125443a83450d82228a1a2c1b9087215c444841b98872074c3c0870b0d8a0184032805f00c643bc22085ab036a17e40a281b907a6441c151821b0ffe037c04691b9229a3d546db41458e1a051438683b727b60d122fcc06500c21e04877871f0d8a0f1c17b805f11262104379910710e634fc3fd45ab80ca01843c090ef0e3e0f1c17b80d90b5600442f7c8931a7e174e43986f3108116ae03280610f0243bc26dc4db115a15c608680d889b70f1c17b83b70e1a05141a28909216a077a0a2c145109d110603280610f0243bc0e9871f046208d212dc34510a908d628d884111261bcc12d42318fc20174360808f07a5074e11a8c1f036a08c40e9844084631bd41e3805f00c620bc1188279102d08d637a83c700be08d426d882f236e205a26dc2350dea0f1c02f8063088222ac8db8810888320b4412806500c21e0487788310e3e1b1402f86f3220e20ac22087ea83a7017c0e983c6846b1bd41e3805f00c608d221cc6f5078e017c03184db087215c460f8235846a20d22b8c70b0dea06d411b882525e220a221cc06500c21e042b890ef07821c7c2d081b5087116861e382f701b2307c00888ad1a7e111a21cc71f0e161b142d092f10de610e4432849710b116863c0871f078e0174031884f107606e4795813d107915c638588a3183e06d427dc84525e2217211bc05f00c608da26dc75908f6229a1e3c0d9110a0f1c26d808510fe206c06c83c709b618fc2b889ed117d136e06c863110d5) (ReplayFast.packedGroup 6 0x18ac5e8944512ba182c3138187093651e42b180750822077a092c0b9174218a43138acf13f62fcc2bf81bf024a334c63c859f1f7a01ec016860b0c12183482a41258c4e18a45f98acf13f606fc03d80b9050600b43058661024a3ef461a8562824b040461e40b980f62e8401686290c16189c33080b9024a2b3c4fd8b1b14ba0a3c2bf89cf047a05b4106859f009216bc1b0951b0739049631481cd0c4e2d1c5fb8d490c3a27cc5648a570a7e2c5205cc629010a2aec58b814b0113152c565407b85e6189c1588cc3011240fc33086651086198c314860f0cb242d487d950f201e3b14993823f298a01ea044c627056218a40e6814b18f101ee3138629012a167c4668cfb0aca305a03ac60b0c12546c4ee402d8c52189c2cb86290c4e27c405c807b047a0884669831118de0c1466c815d1742198c305860f0cca1984a1983ef17ae43ec63681ef0112103464e8c39239a3214022826d005a02d4092816f18b21a7c0968074847b18a43138b4c8173189c31489f1233101ee11e94c118ae1f2c34487c50c1619845eb8441011230e40f78c9d17f609cc2dc8ac30be2113c03d823d159901ee05c83f704de2f3c55a89ab00f61a743a785d4889f18ac5e94441847a18a45f8423d8c52189c4f8823d0c1619845eb81ef193a18a458b81dd0c5227d2206c629144908f6304860d0ada08f468385d9212e105423e423d8ada2fec317860b0c5619845eb8ba104e6198c20692d70f8a24042dc916b156e2eac20c8bcf07da08f4525440d8ada10341a18ce4881b15b420687c518ad10362b686610c1617442d6862f17ae09cc3318441047a08ec0f78c9d0a8e33bc20685b922d610641f6950f1c9a2752220c79d0c52052c65343f599f6305c2b2809486cb18a456543218962173c04690e282f712dc1b24095939a2a7c190817b08ca0254a388ba50b1e131c5d1432188ca0abc1908b68869347fc39b824486432a7c1fa8b9f069224dc190844f15e60a3c1fa844108ca025488c947a864316e42dd832117461f845c8434995e60a3c312888f05ee1104232809502e2004c51b847b0b7216ec5d18b9128f61b040da83490d0d11ee31280950f4e1cbc30389cc87eb2e940bdc9cd153e05ec1fa8ba282f7110429e817b18a22cdc54f847b088e2e4223dc44118a22cdc28587e114ee24dc01b815705262e5a0bdc17b08f628dc13e8095139a15d405d8a9e82f702545d189cd02f628045d1809d139911ee5b482af08c911062208a9e88f3047c01b4441888217145d1446d8a3a152a232cba708ca2612119cb350a8208ca232c9cd174e2bcc2c48ba70b8a2a7c2a581b5243d113e2208ba2888f16ec5218c1e87e30fc428887aa8883025423c44399c4e2e9205bc0b704520a02214c2871ccd0f3e31990011f463e62196c63b056200141e7832c88271714285863b26e50ff6035806d21590f6614b88f487a708fc4a9425b8906096a1e7cb791466152c47f8ae9132203a431784e88793346471090f6878f03a49de43b1913a3d5ca5443a98b3a09c21d3c56927050cb6196897a86f329c40ee898a86d33ff4627436585a64ad21a2c2d307b101f60e0807c866f16f41fe40f98fe622cc07c43319f3618146f1432d95222982193cf570a75050625a8140850b16f471d425b890a2f2a11bc9e1046b131c55b4231983e02420d8d3a317d206c452a4201839a0042062c32d0be617fc7f6403d807a03120ecc03d1f9d074e01e8504838700f40ec41b9807a40ca0c9c03d0cf505be01e86aa828b00f433e413da0623f14517411b9fde3e4c08a8c3721f103e626381bf26ed034e21085bd0bda1ef460f85d10df206d419840d18956132c45a4099876a10a203ec5c10f6501e6055919e80ab06fc24340398aa63ca201bc03917c601545cd80370fce2f7a02dd1ff0afe16e40df919d0e5d00e655e803917be016c623807880b7016c9c38a4e80f3016c52787530c7e1f1438587c70b7a187c14e85ff0d01016e02d858913d1016e02a8b9b006e2f7c2e6805b178601f49a887e117c2253c31780e91f5e0a4403c407d806e2f7c02d8bc3183e06d403e894f01d20a8c3a9885e80fb00dc5ef8c1f036a2eb403e88c516a501f601b849717bd016e02a800717350156584809917be27a402d8be30b1a0154321807d0f8902664f4805b17c6163402a86430f8a1c2c5848c1f036a4bc455e405b80b603443378769013103464f482af16fe016c2c5827f00aa2af40688ec90b1e0262068c05b17ba10944f4858b055e015485a8cf51e46131c2c78bde819f16643e8405b80b6026204dc50b227e350462a405b93d22f842bc862700aa016c5ee866f055e2c245bf81dd04fe17142858beb1d3a39f40028287207e42d4a3b86451eaa41440b584fd066e0efa02dc9e917c215e402a842500b6293c2de827b0be21ec41578287197a32e43d3405b884a2f844f48055055e2dfc13f805b161207b47d0405b96fe135402a836b086e42d43f0894f032605c4725405580b62f8c241848500aa2f0a02dc05b013300dc5ef407d844e2af202dc9e9055e2dfc584805b178611fc5ee866f0ed22f8413f8abd15660f5c52785c500f331445a9405b93d20abc5bf84670e36253c5d6858b0b76107c6c38055a44a2f7201cc5b918a627a201bcabd13d2131c2fd85ff0f21004e2de81712731003607f800d00aa)) (q (ReplayFast.packedGroup 6 0x339c644902520a603ba05bc0510012000c2ae855f19f6178468340a580a2002400180a50163305c2ac8c190bc2304a052c0510012000c0528ce919de15642f08cf0814b002400180a50ab2011e20d8046814b0884028853d000618a430586090c4e15842cf836b00d602946738029204a1d143a6869f0d36430c0778c3b0a563222052c5e100a101ae01681e519fa0c4466e40518012000c01686650cc232fc65a855d19660144035947904a901ae0168003001232fc2ae8cb3196a014463a86290295014601686290c4e1abc29581cd1962008461482210a65002601680091812000c65a838f012a15a42ee8cc10abe0e7a004c569000600242ef85e719fa157c674837d008f0e7c04a40098006179c6094003808e000c2b483a106c20022027c45b2559011e1c8800280135304001c6090c1a000c203813e800703f400186290c4e00246808c83072606e42cb4009821603f41b58003005a02dc0048035009e02c403580470d22014463a954318e101461b5802d01de322c0f98050808f00b43a18fd50172011c05240b9805a31d46388c7303ee3f6a058c36b01721a443a18fd501620dac01680d7014b32cc6458cb1064a07cc05240d786d6011e0fe94d9008e49cc649404f800603f408580b7001200d4a3c804e817300b467b8c5f01de316a035c0d70e8d013e1b5802d0cca198412a804f0d2201ac1b58cf7005a198c31486270cc203bc62f9035168e02e404840ef83fa5142027c02d0cca198412a836b0e8602c40278ca324e63292058c36b18fe49cc63e404f8e860dac016804f196649cc658404f86d618a431381fd017a097c111804f0d321c1c14082f70161002605b810b01fa0dac0048003005a0e4c65f8c85006a07f405e804f0d221a4c7ea869f29b2327407781ab195103be642802d197e199433081a90e8e035c0668c6f04ba30e48a99067025a316205bc0fd06d6000c0b0803502160e4c642802d197e07f405e804f0d321c1c29e86630cca196433080ef189a10340168cbf017a07f40f68c9d04c2466417b8281016e088489d8c3882c303f41d0853d29dd04fe204847c8217498c0808c0a81fb18a4313859f027e305a023c02d1966536464a4009801214f4001816502da0dac0238c0518fe00d463e839500d700b4a9d8c74808f05b41b58165001214f401686090c1a01ac6048c17181a30440238c0f064a042c0f880fd180d042e035816d182e303c0048165182200b4604836b0a7a042c603951529b1042e6088c0f064a011c606836b0a7a182430680fd8ab2306420083511fc611f40168c090216070c60180fd24c5042e20486630c5619840ae81611806300406b8f5309d6127c21e926325920faa035c16d06d60594004853d005a18a433286590c4e009c0858cb319de335c0fe80bd04c6013c34886991faa1c1ca6c8c950ab233c40d5816f194a33b403590e1063a31943ee80b08217009c004816502da06e41b5853d005a0e840858cb103fa02f402786910e863f54a6c8c930ab253b4673410b804e0dac29e802d064a077c15c81f3195a322c2ac8cc108020d443a6869b19ee317c08584028573009c1b5853d005a014434887431faa0d44052840119161564660405186d601420efc325004e0dac29e81fd017a013c348874306a506e61b5853d005a340460a8cbb19d6009c0fe80bd19c2013c19286910e863f541a884011a06156464d80a5832e02920b6c1650c52189c2718095244e02541c3837b19b5059600481650c52189ca754165982e34041b081df012900260b694ef182e0024217813f812a077c6804009827e000c32c816d29de341466c8165182e3214013802d197e07f413180bd0cc634040dc8cef080e446c0ef8009057106e61bd83ff0371100e0778c4082db000c01686650cc205b412e914108190ae60168c17197e321466c8d051a0e02f40fe802704c605be0b28403037105b600186290c4e165c314814b190904fe30586610572438401694ef197e305c0018c8503fa02f466c8ce5006a18a433286590c4e31bc18e813f0d321c1c3808221012104fe027813f02dd00d60b68c0f006a3012206c60b0cc225fc2d6426d805a07ec0fc8c088007000c314862713e2000c20683610ad20e82001c40d04da198c33286590cc2000c1c9844102023132220c40d00060e4c93f4003881a110400183a0836f26dc0e6400384da0404313862904da165c29e81cd044200b43328661089e310415882f7000606dc61f444f8c4e18a413685970a7a18a40e68221005a1994313866105620bdc0db80ef1936000c65d444184da30540808bfe881b479404a8391182e077c0b743918c52189c466426d998a06d401686290c4e20140e68cad181600a41368cd30b3e165c1c9836b0a7a331c1c880052a860e56348874324e50e460168cad017a2f3466a831188024352136c02d195a080c2ef8cd504da00b465685e30c4e18a48a588cd17f218ac188842f072227cc4ef834313a50e463148aba862318a430786650c4e226c188823f0b0626b2188d139133909b601686650cb230aa0efc391070e33920b7cce1071234020b6c029004e31f2092c3430a5902e61ca818680f7041c62240758c52182c3138569232a2332016c07b0c5204940428abb15962c5c5a7807b174202e40168125010a18a458b89f529421f1438594331596) (q (ReplayFast.packedGroup 6 0x254085802d01be03f408680f5012a058404a85810c6218fc3e2870b115e2ab455b805d0ebd00b611f80e1030612dc2c0813f229a207408981610c6218fc3e2871f0ed644cc01681690a4a00dc69f8b3e805b038411f82d9114a16042dc8ab7169600b46884161960616e41a0835a827f160409f8165021a120c2c08dc10c7a058495141659426299a09fc23f01c2060c0869395027e05920b4c58116ad05962c086310c7e1f3c39b87c50ed61c7c3ce816506821494297803723ee05a4501890f14f105a65e78a4082cb2a845e78a3882c329945e78a10827f1604127410b81fa03840859425012a03f404f8b79090604fc2c0810d0ebe2dc209fc63115d5042e04a80fd0b02027c01b80f516f2120c29287710f9a45cc57540f581fa038407a80fd114208fa07ec0fd0213011c58b40fd88ce027c04a80fd008e241c5368b7b15f903f65c48acb0212172416c80fd264e042c79887c50f9e1c2c38f873715160bec0da827304aa083415b8b5e81fb006c07e848315fa161c016854a81fb3cc43e28bd10ed634fc01b87df02762eda04fc09f027e18ec4668085162e052c2a5409f827e021404a809f02c2059400881b502d2121458580fd0a9505a600881b5010a346458b416582c2021404f813f012a059425c8b1713ea16344b44165810a4b520b0c09f027e021404a8b1717d227d42428f330f8a1c2c0b0808d139606045e8914d131e04ec06f80371ffe047c5af4161812a27d45f48f330f9a1e643e2876b0e1616342428631030e2edc0da940107ce4aec0b38b5f01be119c8fb8bd10fbe00da0adc00327a1027e00193d1000619cc16a813f010a02545ed8933096a027c0da895d17a22edc2418168827f0214565412d85da007a085c48317a103f62c3809481df29f4013c5c507b6009a076c5b901af15fc035827f237d02e62b98094812715fc049402d836a00b200bc50b0b8a42542b783b9002e056c60f40b7883e0252058c3410129029e28d8108814b00ac4f1407b988e11b203ac003039d01ae0df890c80cb06f4a0a40538a3208741ec830f02450146a0185110549011e55d80350a9606d4008819f01be0384076403581c22b2a016c5c906ea306c2648010804f51e4a01400380f6000a004c37f0129000e0048003005a18a431380350a7a009c02380511812328464581e51fb63f54348805306d63c7c2cf8cbe80a3189c0238027006a14f40048003005a18a4332866100a207344db819500d607940328c9729ae3f54348805306d63c7c2cf8cfa80cb00b40f28075012a198401686650c5207344db81950a7a014c3488fd529ae019203ac6290c4e0dac2cf8ad680d7009c330802d0cca18a402881cd136e065402380350a7a00240018c13180e179c2f080a529ad011e01a8009000618a4313804700d6301c1368c170b3e01d41b08c1080eb0d341ce406b8c52189c10181f7192e32742cf80658a7a324ca6686910e8640941b08c94808f00b43148009006a000c3138cb51812322c0f2826d197e167c658853d005a0d8465983f321a9009e001802d0c52009c0e690290442011c65a8c09185201ac6584047808e009c31481cd044240a4004800300ca07dc64b8c27192601ae1e68383106d019600180272052011c0d190dd004218a40e68221006a00243138c13180e2ff4607826d00d5011e01390290006068c86e8041004218a40e68221006a0024313804700ca304c5fe8c0f0bce01ae2f090c3079a305c60c83470aae3042032c6610cc60fb431486270c5601ac6198cdd1892270c1b5822502520194070895080d714f42f385e100d633946498ce70d7a155c66d406b8a7a07a434886930e861a7c81290c3187230ec2ab8c2e808f00b465a8c09185232c405381e8804f00d4004802d00a2009c03a8cbe804f00b40288c750012322c0cb8c09004e000c0f28cb50c4e011c01a853d0c52167c1b590bf0d223f540f194db0aae0ab465940518012011c01a853d000601440358c13180e179c2f094d9014b305c60c86df0aae1d346089025181d01ae01a86270012011c028853d000600b431481e500d6325c2f385e1193a327c2cf855706d6325485f86910e864094649406b806a189c004804700a2009c29e80030c5253647ea86912a860dac78f859f19f607a467240518a7a00240018c0518e2320435e85e70bc231fc64285571911011e0238051180a07dc638405183fa247a023c02d181231d40f98c8a806b0024001802d0c52189c315859713e2305c65f8bfb19f632740f2826103ee17842f28d0707ea0dac01a85a919e6011c64290bf0d32466438382f70502088411e82e3154a0f4a023c629039a40a41108c391c3e406c47440358c4e18a44f8859719f600b465f81f70bca07946548035033a011c0da805117ea27cc65387a50e26189c4c5802d197e466417b8ffd0dd1014631386290b2e27c465480350f8207847fd854b06c9011e01a802d0c5219943138661190a09540e28b47010a0242004c003005a18a433286270cc20754004859713e207bc60b8cbf19f600d40238c8504aa07f45a3897112de178447e4047805a18a43328661034206da01ac629044207340168cbf190a088c654400980a2002400180b10c5202dc05281cd00a2002429e8003008e156401a806b19d100d601a853d0c52182c30486270ac2167c1b585e119e2) (ReplayFast.packedGroup 6 0xec0d187af2052017400680ef086e02540b4825b036a36a403d89b901a20d9c228814f05320b1404f827301b602ba04fc58d0c861f2c371820b013e356c1c188d881a302540b4825b08a2053c10f82c506e2027e1e488fa80bb17140b081b501de05a4006809504b6063403d858d006e194404f400d81de17140b0800d02fa11d402e8f571fd6059406890c122f624c40f184ab1ba60a020b2cf570ce60504109823b0956514c6e98203050101762e2816101de003423a818f0ce605f402e814104260b54255831d1ba6059412c83b114f60a020b2c21b05e901762e28161004e03bc04a816900f61634006847502fa3eec92380d1034640a4813803b00ba12d400783eb03c616a414c943904aa22d202ec5c502c2068c0c780951b520594618805d03c645ea02ec67302fa135433584ab063a374c1df8d7d28de24b41f789170db62bc41bb8993008a364c130805c82cb187c2e8821f03c6257c2558733006e106414283e081a317140b08fbb001a42544d9816501a20efa0b2c18f0ce636a4136400d80f603bc04a858d004e18ec158819702ca00346968d51216a0e3477a416581de05a404a85c500f616340cb848302ca1f3c39b87cb0dc618ec1588161036a0a240b794530aae1c0c5c1820b113a0a9c4ff416f82d2025403d858d090605943e787370c760ac40d19029054e409c3d789ff007605bc49242a782d202542418b7900f618ec3828d1f20010a2604a828704760a246919094832f18ec158807b01de02542c68027032e4a2c85a9412851341945c1418d879237fa0b0c54302c102260c381b50111047e23a859118a10386258811f01c105e628e82a281c30b4c22484ee80f701ec070410d8a3e0a246f7407b931a01ec4cf40e1810a27d2053c5c9202902161e5857b031a02140868b710b72063407080a70b92212c16c810d04422bdc318863f0f8a1f0c3e7879d0e3e1c5439b8179167e0a9c48194ba82f32bdc31882b502f200da0c6c0e1014e1724425861f0b7e063415a80370ca20d642bd82bc831b0d640c6857b0ca616fc6f342bda00e05920c6c51b06b2063456a42bb96763ff45544227844e441404581d084ef0c84463425f885e12d41da83e2847f201443142278432319a09dc4810275029e04280a68447128c01b420184ee51320c6ca7f0c6218fc3e289b11506089c5af417f97a607744f041038056093a038c9d711c5011e0b3810302fe06340c780e1008e219c573802d0c76266c1008b1306c214444af809100e24ac2100c68b202e1f3a0bfc10302fe00b4003871b040105fe08180e11596040c07092d48207040c0c08183047e2e240168183047e119c1698181264e05fc0b382fd0e621f1c7988b752996193415e4103830218ec0c18103097a19d411141038586040c30b86110a22146428b825f030608fc2338181264e05fc0b38b8905d20bb212fc181005a060c11f801b2702160c0f5801f12ce015c08293eb06ba2bfc1cd8535211e15a45db91ef1a62170c4b74103805a060c11f82bb03024c9c17782fb058605fc21e83030c720d840d4810502060e8c553825f1da50c0e63d93ea85770bec0c082ba85f7060431d8183047e119c0bf8167015a2e2417693270f560242161c1810c76060c233817f0122059c807823f0c320b0c5c48d9705db00b411f82fd0e621f1c7988b75057a532a161c2db21f64c9a15ec569109a26fa15dc01b27d5097e0b385690c76187c15d82bd0022060c2338181047e2dd433a8dd10c6218fc3e2910b05b64c9c891825f12ce28ea15ec2bb0ad218ec38d81091212060c0c08a51047e19d40fe8c691a7104260708108857715a431d827301aa0aec00885c7109602bc00785968577059c0c18467030208fc5ba8dd10c62402a116c33d012902260448b16845708ac5839344845708b495086c70d923e2439a82a304560bfa15cc21b0b360d5c2d880fb0a2251da15bc6250fa90ad608f84b1043634fc15d82b5015d0ab62e784b503790a9601581aa8233046401b42818cfe0e7404a426d885613f2031cffd1ffe06d4031426385a2093a001c0030631097e00182c28427000c109425d800610ea12ac00308dd093e0018932847b000c6d8422f8006251a112c00308a5088e0019046843b000c534420380061a0a0fec00328cd07a6001916683cb000c18141e38006360a0f0c0030a9d077e00184a083ab000c15e41cf800637320e2c0032869070e0018f48837b000c7bc41b9800647620dbc0031ed106ae001866c8353000c30d419f959e0a445b1416d800605b40b081b5005a18ec04a819d1df63b7c298836d0b3a3b9c2ad847309c2186a0ced20b1df5065e0b08f570c76025477d8f5b1dbe1674778836d1dce155c400416d82c206d404a8d4f230205b499f816f812a00b45c1840702220c7c6d4842a82db02540b08efb1706353c8c08407199e190c5e28437087e4aac3e283c1019a04448ee8dc501be504c11787d68137145404d416982c205a401d816d005a36a407f846882db05840d1802d0a1e00740b485c528a605b42b784b90a2505b60b0802d034a18ec22684750006153c2ce41698e364894016863b012a10dc2e284750cfe4ca428a859c82cb215c31f4161983e00b209fcb2d11f5042e257803681eb2adc9788b02813f43f43188b030c7a2bda02ec15f03b100b607a809f01fa))))) (q (q (q (ReplayFast.packedGroup 6 0x28a45108ffd1419011e001850b006a0e9c62b87c50e16307c00b871b036a43fa01ac01108ce0044016817d0006031462b87cb0d121f1437a8c1f036a005c03d823310fa0a144ec402d988e18ec0018c570f961a243e2870b0dea307c0da8beb002e01ec15880050466017450481dd13f9005e0168035002236a428585c5002e06cc18680ae802f011c0168035183e18ec00884970a16171400180171f76409c23a803b1afe30c48289541082a028a023c035183e004424b80e0806b000c0238035050e469c82185d9039a0044169818703fa4984184831511a20d1201ac003002207b431d8597008e00b403d8035039a00342e381fd109636ac692830700ae01c402595411239011e10d85c9002204a4001807b0c7627c42cb884b056a315c3e586e3006a2f0402391b901f60cca023c1b5043608841398249040a082c67f83050d4a3a9201ac63b000602142cb81ed00f60ac45f8917f162d00b601a802c8023004404740358006104a008c047021236a405389810b9202640018c51006a01ec00887130f9e162462b4011802206d41b440a7808e001c04c8011036a042401a80470b92000c03d8c51014e031462b87c50f961c2c3448ffd16b64ba424087f5122210d41ea40c58b1201ea053c0470b92000c0848c51013200440da803500f6162462b80c50f8a220c59c40998212023c60f80471b520264551408f800618ec2ce84750211022644e8f5701b101e66d4835f075100d60428acb000600d4537807b00f22a0c32987b5155901e602385c90006314201ac085006a2b2c02380030a160f0a01ac71b008e000c03d80351b522fac03c81411312307c3608c57036a1f3c196873710a2400203cc8fb158a000c0238037006a36a438d83c114de01ec31d861f14e62b344298ab70d16111424087c50ed6094422e82430d82038c073824d06d6074c7e4405da5e23ff4507404780f616240018c570f961a243e286f5008e1c6c008800d050a06d411980c51419011e03d85890006315c3e586890f8a1c2c37a8047183e06d411988e7141a4a745254047810a2b2c4a8814b0545002e13d827f1455000e005800300b9002e005808501fa003c28883fd000618ec02384b503220242023c00300161c6c02380850361011e02385c7000618e4005808501fa0d8427c85d100f63cc43e586891576023a038c5c70ff20b041a240478006002c31d8091008e002c04280fd0b8e01e428883af076e342418784af153641a431c81d4808f01c40fe800b010a03f428883fd06be011c3d1834511a64ae41848083151101c6005808501fa1c6c4b385c700f20b3c001851100f618ec30f805303ce01c48ca85630ad20b9a03cc4b503c5000e03c944b043614441ab87ab05a2377c2e4800b010a03f431c83610112021c69b8297000603448c680a70a6a0742053c187014d03461b0907d1abd0226288807906ae0b446ef800b010a03f41da808907020ab4526408980f2086c6ef863b0112073c04691b90cea0c2418040898016021407e8007271d01e6005808501fa0dac03d807901121c6c1568b5f162e2fa45e894a109021f143e687810f32034426f841901b600dc09d9177022a257206dcddf07d20eca068c7810ed612041e08085097e3f0c01b84c10276493c128895d0066045433b408980f202240c385110c72114455381a88113002c04280fd00f214440b181e7232a15a4044407981a201e40b181e70016021499385110c76036c2b1407981a2002c04280fd0c7604240e7867505b202346ef85c90702097c03c828b025903466ef851101a20c3c3aa8277076503460058085264e034406dc5d100f602145c48abb25d61caa068c6390a222464a3c800b010a03f41b08566813f037c08b409b89020f52047cb3514b1021e0d487ab06ae0cd416883570436077a02ec00b001b18ec1718090801717146d4807b0c76009c0b080ef012a05a42c6800d04b60174158800502da2b14212922d08ea067400590b5086e0bcc0a88a95141a1b04428400b97324ccc2ab8c1d0016514a02ec5c50626003403d80ef012a16340b4825b0c861f343cc87c50ed61c2c3e385c502c206d46d4805d013e026c04786c1006e021c21290ff09ca0da412888fb150629cc0958295028d026e2e2816100ba07240e380ef01a2155c4ca809a81a3003407784370b8a058402e81c9038e08f4140889d1eae1c1414c409f80ba17140b084970392071c14c823c80bb17140b0800d00f603bc04a858d02d2096c32187c50f0201740078275006e027c0c087a3204e072ca299095034a0e940f084430932044c876409f80ba003c6d4809f031602ba04fc5c502c206d4077809502d2003402e8275006e0344923800f00f6163412d86430f8a1e043858027013e40a4813803b01b6155c61883a501ea044c5438d5b1a1607dc1c188d9048e368c095897c81eb43bc07a40db812a048c1b840d180f6163412d86430f8a1c2c09f890a813f03bc0b485c502c2491c02e8275006e1944006807b012a1634a2985570246027c4d3809502d2096c8ea85bd11cd027e10a8685050101762e281611f76003403d80ef012a1634288805d013e514c2ab8555212a10dc0b4809504b6190c3e281b51b52034416781df0c32071414040d1831a034204fc05d1b52027c0c5895f216630c2068c3c92799027e2e28161204e) (ReplayFast.packedGroup 6 0x12dc0ad80810c320934036801f1ae6062404840af945a02b622d82c081533eec006408d8b3e10dc0b681cd1ce9020e040802c803711e400d401181020b4c1ec884b010602ac0c08d73237a007c837801081070b4c00d884b030a05540469141015e020c0638913065e0a02046c2d3109606146b983d9011a4acc42382bf05a635cc425822f20de18e4828408d85a6212c0c2815502a602340658101062d023642580ae8037087c046806d015202b400d8251043a349a046c2d3043e071c04683d902b62df400f408d843e08f404641c785a6087c0d581c70486094412684171af5071e10f815b05a60f640e38d73003d071e0c2867482b7089c120824c827f020404840fb84b64c32040c08102b60bcc040922521f6020407d84790226056c09f87830b920ae41d290ef01a104fe7c48081002e0a340ad92db0b92006c2648c1a81f70b4c07d821b059503ee040815b05e5023610180368103023410f80810cea0972040c08d043e020447b8203046600da046c6510102125c0c6808d01c216fc07d82d30b92086c89282cb051a0b6c0f18197002e039c0da92e115dd020604680fb092e11e410d85110b9205243d585b30102244c2fb8c1a81f7125c0c6808d01c216fc2e4816f0a02036409f82e713e203ec3d8879d24f2329c0b481b5217a2f0433a40fb843617242f48e170ba209cc07d88f2811b086c2e4808d097a07f48dc867503ca071a119c2331a4d0b9e21080d8858710dc0b282c31dd50ab62b4925a84a311e410f8250831f0cc42fe921682c305840c78c1e837b081c0de418f82c219cc0c782ad0b9a0b544bb82f522fa0c72156cccb02c3058415682e682c306340b080f502de01a4291801685cf01a40c6816f02da40dc00b407380e60382171c5bd00590b3e167801685af41b41c542cf81d20212034c069055e021415782cf01d2005a167d24d01a1033611588b480d345c406f8189096e0b5c0a9942b1642033403442299b863abc1148e6e85873bcc2488e3480e701cc01642c18c42122a15ec18d037e005a15dc40512250486123810b0242093215ac10b048e0942026c36b009904ee1b5813a854f0dac1a7429986d60d5204ac37301290a561c380948523161404a428987120252142c425012909de1b7809484eb0e1404a425f871a025212dc47f012909662c5809484ab123c2694127891e049a01bc4a5006d09462538036849b12a401b4247876e00da121c3bb006d09061de8036847b133401b423389a200da115c4cb006d089e22a8036843f12c401b420b895a00da103c4ab006d080e228803683c7377c1f841e18c4224820efc0410aa107562dc939a8293377c0a441d383e25362013c02717d501a60349056839718843a541c98b7246ba0e3cc63060106ce6d486c0824710840914039838225242e89403041a3ca401c8ce30ded06c62be8094834b0cfc04a419f8c660f7a051c291051e028a045d2e513c9014e168805300da022c00f419d883a02520cbd077002d06460b8822a8007000c92e418d80062fca0c5c003033d061e001837880bf000c02f417d800615120b7c00317e905b60018b4682d3000c359416580062e3a0b1c003147d05860018bb482a3000c38e414f80064c2a0a3c00316ed050600188ba827f000c461413b80061222096c003165104ae0018ba88247000c555411780062ec208ac00312710426001895481fb000c47240f5800627ea077c0031491039e0018b8c81c3000c5dd40db80062d8a06cc00317d903460018bd4818b000c59e40a78006287a051c00315b9026e0018b488133000c50b408f8006246a042c00312c501ee0018a0a80e3000c4b940638006262a02ec0031339012e34087d51f123fbc031403580062c6a016c00314b9005e0018ace80230d8c1d68338801b172c9b74003801a00b40088c1f036a005c001807b0b12315c3e2870b08ce43fa006c00d005a00d4008817d05ee000c9b587e1183e06d4094807b0b1221fc025820700860174562848107aa2ab202ec03500064dac03d887f005a004400687e1183e06d40258207008616243e2870b02fa0bdc00b81291ffa2d6c24083d5167d012e001936b00f621fc3e2870b0b1200340168035002205f417b87e1183e06d400b8129008a012c15d85bb00ba2c7404d8b5a80bb000c566404b83ba2b7c7fe8a72806b003401680030022307c03d863b146a0ac411d804b006a1674437403586d6012c03d80350aee000c006802d0022307c31d82b118ae1f2c3718a35048208ec0da8221025209fc10587d31b75012e0168003183e463c31d82b1000a01ec01a81dd15d5011e13f8aea806b003401680030022307c8c7863b0562001451a82410476005c177807b010a4ce40a88ea91b7a07e476a859d07320e5c7658ed1112e3b32016c017010a31a4008800d000601ec30f858918ae1f1401a802d25d61e9a016c2d9097a0234218802d03a2010411393f6806b000c03d858918ae1f1438580350e3e1c2c0068017002202145af8063159500d600b8085030e06d45af8ffd159500b62e485190e3208649f3400d802e004403d80850c7600b463480350b1216f4048800d0b8e1c6c10e83d2806b00b40428a58805b004401680030a1600d41d38c570f8a1e043858c1f002e350c01b84bd14d60e940da82d726d601ec02390ef0226112481394530ba2)) (q (ReplayFast.packedGroup 6 0x440a680d900f601f40da82a10e221dc422f825b01ea1724132811f0319009e1108053002218940388027010e05440be4027844200d2001c00300b2009c3398651040e084a013c00300d201c4013405980a600d406d40538566004403d801a8023004404080db01ea0044038889b057a1f8422380e0803701c40a880a31f35004601a802d01ea0cdc06d40038006006c00b8011028e01c495680828037005c0088003028e01c4956801a8007004400b862500e2000c02c805302a2195c389807e80b308c40e6800301a2005c00880710b8a021401686ff04fa1944045807901c1000e0da80030a3a0242001c011010a005c038805302a2034400180e90c4a1f6c3b886570e263a7ca188605018a0b940474003802e1894038805302a2195c38980d101d21f6c3b886cb0b923a7c96980030c0a307c0c680b1027210bc03140038e2603a40298011000600ac235404b8c4a195c3898ffd227201da00dc0530259004600d807101a20384025802d0022036c00b833701e9012e0a7805301b6005c95680df1136039c16c805902660b840a880610e6e080417f816702b2054c0378113161e0664106805302a2088402c812904ba28d41088675031a1bb426a881f0da6108c0bb401b802e012c285801b00e2226c0da927c80970244935801b00e2012c00b401b8036036a03bc15d0f7a1be45168f3b047203ac13480b500ee0bac394869c8097194c025401b8b8e006a046c2470b8e0ad4126861509fd020e01a812c80f3091c28585b3021614e403183eb22f6006c10a4071828216e40c6807105c6025c4c1850b2852020c0468079003d023626a935127e9003628594290019020e2dd80e105c616e40c6850b028216dca1489830106003608582470b66003400f40838b72063417181b301b603442dc818d05c6005c3f08445010a046c1e3407f9ffa021c151407180e20b8c2dc818d0b761f840704071802e01c404682d50b7206340a085b700fe06cc522809b179501fe038808d0b72063428585bb0b6e04ac03f8115037a055c0b080c50c72020c0b9816b06ae142438486190aae0e947c994dd092502362dc818d0b7a0232038c5b9031a16f4038808d82c603bc00b80fd006a029c0ab8203024101c600b85b9031a05042db8071012e0344046809b821202665ad806780ce055c08540978b760382046c0d1096a02142dc818d00e205042db806701b500364a0800c80cf142ca14943102ae1c241238fef0b66083410c90f90226056c00f40038006019a045c5ff05ae0a7203fc5bb022d01f603e861700a6448c3d5943280fb005c02982d1043605cc83c818d050616e4065814902dd014e179808100e2014c0398c1b0e0a491c832807d01aa0ac4088407d85161c12039c5c9109601f44d18097082201ca03ec21b058e0b44165807f012d014e10d85c910960b4426786170b660bcc165807d00a601fe03f949104824d8a03ec2970c32306c0ef81d080e705242ec405381160ed4029407180e2001c06840718b9a020422b8071010a05cc14686170f7e005c1588aae80e316ec0d980e0806f080c1158479006d00d6008803480c7042c12383e2806b00b400b8063000e16f4042807101b201ec01a933d26f6194410182070456088c123803700e604da038c085006a039c068827d0f59018e03180170c4a01c42de86811f1201f4457803480e30234038408f983e0632046c06300fa005c17c802c80c7005c031816f005a03d4559803480c7194403182030caa01f400b86390a2206a40168297000e034407a81bb04ca063c0c68a8d27e901f6003807b859e0342031c2070199001e003912a80bf370c71a812f1c01009e9bd8034800f41ec25d81010972082c2598007011a03fc21b82812922047423b82c2800f489422580070c7244ac07b9189011e001ca1f9188800f0234003871b02c605bc013818d0b2e27c4280808d031a18840b681cd0a52321c7b64027811a05bc89580df000e1c6c233907b296a082c32880270c4a026c15188af013206ec02e402782c601f4031807b030e017c2ba827b227a009c612409b8ca20234003871b02c63daa047c1b90989023683d865d0b463ed2008c0110b8a006a043c08f01d2026a041c50b010e4e1460f407d82462b12036c22d01f5016610f8667003612f406d80e1002e01640c681e11f12343407a4059897a03842dd84b70976034410f86670036062c31180e7097a03843288197036a03d429b82e70559014612c80b70be1006e07a8083006a0204171801b0ca2030c00b402f86860d2a008c13f05a606040088479043e056c1ec94951ae62d12008c08100da031c288818108ce01f4a3c8011011a01440f38019003a016492f85b512260aec05581af020e00ba02cc95f00b2369a028d4790c72144402885b30bae34dc0dc401180da51e43288511010606342e08621097a171c856801101a20e940898f4480fb020403680c70a220734041833b00fa12f42e387a307fa004400f8225058a326203ec511031a02348ca85690ca201f400b408d82ca233404640cb806a109c07a40c7810207b40b7816d039a063404189f10b2e321c7328471030d01b600b818d0106070406385c70b8201b432882c1145a49340b440c7843a04fa036c4b705a611e400d815b07b201b4a0f82cd0b4a094411e80f3157d01b6169847907b2) (ReplayFast.packedGroup 6 0x3bcc02f8ee50a6a4a541ff81d1040606540d181a1024e3a8400282b304ce40643758fe3054e0a6419585471dd64abc77b405f800600dc31b80331dea16541cb8edd1a9a017c0e88473036d017e01480371de200fc0208dc31c0202cc22d804d0efa04ea02bc003006e227c31b8595003e48747758477039a088400f80371dca14d41fc832b03a20a9c0ca81a3034206dc3a28ea1000a12747f38267288100ce5408002803f000c3e88003006e165400f8e6f0296014c00f8e6f002600cc00281f1091a419475740338006007c01b91550b9200ac011c0531ba9007e00180370b2a20142fb81cd00ae085c00f81950346068475080330046004a019c053000600dc2ca88050bee015c00f81a1000a01140d18ea1032a073410b82211c6a0e5c76e8ee5064a01bc01981450dd6083c1778ed0806700cc02f406f81ba017e07f8e008047014c11080371c6a35349998eaf04920bc46e18ed10166008c107903d0099015e01b8ef11c6a015c01f80411a9a3b746e1805f1c0202cc35b40378006014c01b86351682192c32d865f00de227403c88c90006014c01b8b4100de18d4325865b0cbe01e4737889d1a1e3d847788287065208a412d8007041101e604481cc80df01bc77840379de200dc037cd4d052a3b7201bc06f000600dc89f87d10fc6033c2d38c3080df000c60f80ce807310542ec40379dca3bc413b8edc805f014c09e8428802701e402989c1131a00dc4f7802f010203a4009803913ea16e403e92ad267a27544d892a10b9e01bc1f68053216a1c1201cc0530006004c4c68081006e27bc4e088230fce173401c89d50366019c4d8401380a6263404080e90252115c31289c1006e27bc4ba807b027a0a1c00989f51886171428587be8103014c46e802f131a18944e08085010200ac1698975280e3692040c02f11ba02144c680870102125c3f089b1088e2752040c98d0c4a27d42dc86810f3e022c0da8a2d08b202bc040408b80a600bc2dc824f006e27bc4c6843113aa10841a1881f11da01bc04f4087931a18944ba85bd0d023e2404389f5029601fc05692ec810f014c00189c1131a189401b89ef0b7a1e9c3d886570dfa1f9c2e2850b01a60a1443489d50c8217b2042c053104619446f782d308f2056c1ec801f0616112460f808380a607340a5813d050e31da040c9f50b72378c98a80df13aa1e5c03fc053039a052c09e80a0805f01fc01788dc80ff014c001865d00fe4e744fc898d01d219ac333803713de2704312914513ea40dc2dc807d05be06d44ea846b101e042a03fc053131a03a43358667006e27bc4e0825b0072275408586510fde06443b989750e260c8a01cc25b045a06742318f9f136900be01b89ef097a087c4ea802f0b7601b2017c003097a275410f865d273a45144fc802f13e900de04089f5007227540418651040e37bc4c6803700fd020e001803913aa02044fa85bf0cde263403f84b704ba052c04181a50581020e00180810cde27d401c89d5131a01fc25b825d02964f140e589f88103000c3f380790006014c01c89d5045a188c337876913f202e405b85bb138202041d283d10eba1ee47968975021a1f6a040c0030a1617143378769186213fcaa08bbc8073014c00180810cde171c01c8769010610644fc80b9133e263441189c1183e06d4978870f0d123cb44ba890500ea0a4c46e89b100ce2782041c4b51ebe0f8c44e913f050100e6029898d13ea267c04085c7138206c42dc808312ea4e4c01c89f88107000c4c6899f051e19bca3f807511ba37bc74f80788103171c00180810fce27d2040c003096a4f144fc871b13c210bc219898d0a02060c4cf83e311ba067c123407f91ba01e403ec5bf068605d203dc0531382146c0e6897505be04f41438c77026101e600389e0801f001c004c003001204a45628bcb00f201ec0079375045a1f8425e85cb14aa4a6c03e86510ca62d6c23c808c80fb014c5c3827d0c4a195c6d2873724821474025400f80a6002403c807b17962e1c562862511da037c00784371bca2ecc66f801713dd003e45c84bd00fa19443298b5b05a611e40a9808d001e4faa03ec053170e1f8452a827d078201ec09486250cae369439b924125a2012a03dc5bd0b7629543f08bb280f32f2c5628be9016206c41d594e680132b144ab800700c603a400486b117d202c4476400980f214740044079917216dc2de85bb14aa2ecc0d980988013014c03c868901d223b4956818f26ea2d6c00482750be206cc4b6407981d21c3c3b782a325a606d40588c1f17d101c62dd8050802f09642dd801680c7018c5e889e1156e2c0c00180530fce2de40388069179601dc580865102fe2f4c28682b680d30964034407180a622a45bc85b70b7634d45d5802b036601c44c18b4b1796130c006406380c62f2c03b8651046d01de08c800280e3000c2e780f080c7014c2dc8b7902e227841a4857f1b0e194420c84211756171c0314069850a361a02dc05316f22adc02d89e080c32acc485405d913e000a02cc2911e85014e1578002806b06c412c8986805b0b4c9b285c918362f042644027800605ec0e18436803734ec14a8eaa802f02dc92d40119fc6094a001c007002e014c0018011010e006a001c01100f6189403880030cae1c4c01a829f05464dec02e828d02e60af2001c027005a03442ff85fd0006))) (q (q (ReplayFast.packedGroup 6 0x940588623048a1cb447880350b721a343b68f7112b211842fa86030336140c01880e314e651cc15581930db2074c07f913d096a37da012cacb0037006c012822d01d2115c328802f26f651142de8bb714b21c2c39780c1096a07a406a9001002500be00d8b16804b03a422280c111da386c4cb85bb15ea2b6c2de80751429006e074801a804709f413f8964803f194403b401d810e4e0a00dc0b10b7223b2005c00b12e209f404440058026006c00e811901ee022c00f8007019600cc070802b0cb615a4012800500462b345e98bf1037e099422d94e6804707740114025a0924882011ca73013a2c5a00fc01b01ee041c0118929003d008e00e801b0232034c77e8ccf0116088400984190bba176c77d8087000e032c02e865b0046001413780251246075c08e839708424ffc6a781b5047609247518dc5111642445d586ff1559009656684c717e1007600d805d001e033c00e401b8026006c05c80f5018e023404080c1001e001c012827f007e028c058825b1dbd009600d80c7011a02e404080c1000e003c07a80131d6232bc12d81128037004c0128029005e09fc75880391d5a44fc00d889d1bba0f9421c801e807309dc755402f806615a40128acd0052004c0438bf104fe16e46578fca804b07b4009800503ba00940238256804b004c00281dd005e0124012808714e62c5c0498044804b004c2cc889d007210b42b4800700ba0094004811b02060a146c785bd195644f201ccf5b003e017408b402f802634b48f794130192550401c801f012a14d404381d1005e068c0d385c917ad032600994131a5a00140ee80c901ca006c0438393003e004c02e811d09ae11dc759411d958a02745f440e5808e004a064c00501ca03242a391ea805f07340a5802e8237022c0818cae8233023406340238cbe01fc8c78022803b0a1400f401980c6251200ac01d003200541a2409584be02546a5410d821a2bda08bc285001d045606090b9281a13ca089c23517a1035606a80b101b5010616880410bee092c9238217028606aa029c0971345011e02980468223014c80a410f80a608fa005c053001504360298a848213014c14d400382f6000a083c0531011040e029813c8203014c13540ff83b6000a07ec053137503ee0298d3281ef014c81f40f59682000a079c053086103c60298e3081df014c42140eb80a60b72073c9050005038636b800281bb014c28340db80a64c9a06cc05326710356029919281a7014ca3b40d1a8fe000a067c0532169033694d8002819746ac00140c79ec2000a062c6490005030e3238002818319bc00140bd8c6e000a05cc635000502d60298b708167014c47f40af80a6249a056c053165502ae029892a814f014c57140a380a62de2050c05316d5027e0298b6c8137014c46f409980a60bba04bc05305e502460298a94811f163c001408d8b26000a045c053050d022602989bc810f165400140818c96000a02fc053145d01360298ae4808b014c575403f80a62e2201dc053110d00a60298b8a8043014c50d401180a62c9a000c0010202007a000c003011202042ca85930116017c0438dfb0002004468a81d1007e00ac00981f71be607bc7f040118006000402f8089010216543f440018006000470680871bf6017c04580890102165400f8e0f0c8e19140db81a1034637cc6fa8045004234541cb810f011e382c7048de91c225184060815f07fe0042010c05f034637d40d08df3010e37ec0458221011200847044001810e37ec02f803b1a2a00040d08df303ee004a010c1f7017a00a40468e6c8003000c04480810b2a017c01d8d15010e37ec05e83a5011608840e88021007e38240008ccd0f921a8434a804c8077000c02f80890102165401d81d1011202041cb8e0b07f202447f380871bf6017c7de8df304c2022c1108195034608446fa4091811202041cb8e0b1c124c1c707408f881e1724081802b07ba13d2043c053010e017c0458249000202245df80b3009a000c044808100be164c8c78df3011608ec6fa8221011b1a4437382a880bf37b404680131bf602042b480071896023c0df805f156d023e0298003011202042c994771c2a022c2ca8bf10b922f9c6f981f30a8e34541cb8e0a811b004c0018ded011202042c981f103da37ca045c053000602240408595050e37ec0e68ded0026014c13f86708103014c0018e130026022c6fd903f01023844326863728e2095410181b91be607ec0fa8d151bda0f140e240819c260224009808b1bf60204046808f1bd21364707408f80a6022c8078dfa811b15fc001805328e215d45f2906526f9022e0fc81ff1be63ef46f64089803e383c7048295020e3452043d0651a2902163f380028103000c3f3805301020c9c2e682868103384c68a82891c1101f69e3800280f7087c081407980c624fa037c2d308f20b2a02fc5b90be2015e61187b0806f51c4001401f800600dc01985950b26007c73780130296015c77b806f037e017c5f8406f8006015c77b80370066165400f8e6f0296004c2c98acd00bf17245f38005091a151c1cb8ee480af000c0298013006e00cc2c9801f1cde51dc02b8eaf037e4fa202bc00300a6004c01b80330b2a164c00f8e6f28ee3abc0f889bb000a1724a4981ad144500ce3e88002803f000c01b91550006007c01b80331dea16540e6822100ae) (ReplayFast.packedGroup 6 0x6c00980e9004a00cc730801902e200540748033004201fc00280e9063600cc2db810b054900860028e61004a09b45854019800a001c005801500f203a413f91ff1bd6392c397808b0e164b14020810880230014003801100160054012801309fa106400c81bf001215a405887a8802300242b480150016004c0df8011000e2f2c14280ec803b007400a81bf001215a4008c0b129cd002e0098007000a002401f85b90046028c0008015037e0084058808d004e12f40fe801104ba022c0e6800b009e39a2013c007001200fc0518021016202340008015015e03a41324021800e001400a803f037e00242b485b90046028c00081350a5e1e943898021011a00440fe929d015d008600a803f004616e40048569037e14bc3d28713004a008400381bf01462cbc15180df01d245340594021800e0014012803f0b7200242b48015037e14bc3d287130dfa04d401183c10146022c0e682a301d2009c01081fd0135009e00380a304f608e47348e4504b64262011c007007e00242b480a3004602c400a94e90025008e00380090ad2028c0008015011a004c02a809e800300b4011803f000a009c01a8a75000e004c042802d004e00d43f08001014e028c2dd84b7043e01b40264001800e1f8404280a30a7a07740f680e7006210dc0008e9908b63a5201ac007008e004c0048569004e1734042804503ba18cc01680a30a7a0054055803b01e2511438787110eb61e843b88ccb006a02b42e88067186202d41d285bb045a02dc1e84047805a008c01f4045805a011201cc5bb005f08b40ba402d805e00e44858039002a009c009802f005a14f41e78ccb01b900e60028015004e004c016853d05b21f840f6803901ce3c6c10f8651010a07743128017000e10dc00781171756096c74c4039802a009c009802d0c4a00143f0808515ee005c328807a805b00bc011895d002a004c0138023162e00e41e781b5005900be00a8013005e021413f80470e5e1ec4800860700e20014013853d199603ac052810c808f001c03180e90e1605e201ac5490a9a180422f827708c100be09480150026009c0118b1700720f3c0da82db01b601cc60d4027802600bc01a802700c2005201ac007005e00540dd808b0046189403180e905463e2401a81cd01fa31dc8b04035800e005401781bb00c603a4151870f0d121be401a81bb001215a41644035802a00bc5598044805f009c4738a19000e009c0178015051e18cc0ee944509ee1c22013c0050116004c011853d002a18940818035010a009c50c805f03ba0f5c510934f03da29046468016804f00140098015004600d40428103001215a404581bb156616f444d8adf269e171405d8af7004e02dc65b403594b22acc58b4005800a0022011c015013a004a00ac0150025006e2cc8008802b005401181b5183e006c56540158012006c5658091011e00545668a7307ae332c5414023941a0024011801b011e2b2a011c569012209e400d8acb159a29cc79386e10dca1bd43dd82c88037146c004801b00460234041814b03962b32011c0350162024400d8023001215a428d807f029628340e4825f008d00d60038ab6803700d4004801b011a024456685270f4a1e7439b87b103aa174480082db134625345414035800e00240028ab706862ab4024801b011a2b3428085b9002a15a401a8cf911f606d407940498ca2194c08581e9150500d62dc8009000a15a43108091227a0d2420c816702e200d200dc007003602c455b401b800e002400286210a36024400a8ab70b7229cc02488fb297201a45418ac505a2006c103824e8093001c55b804904b603445624049801200140e78df71e2604047614047852201643548064806f0234004403589fa2b1200ac27f0121003600d8076801311d400380130012024413f8ab70c4629cc56585b9001a52e4541400d800e00240098acb0afe00d42dc800d01222adc02985d100ae0752006c0130012024413f86550ca62a0c23a80831596014c168821b0b9215fc2e885eb0f622d84088400988ea00242fd8013002a003407c803e802b002404186530bf6194400980c1040e03e41318b5e801b0024041810f0ca617ec328800d002609fc00a80f917d22d7c3d6821b12ba025c0374015800e19444f38bd1003a016c1688479043e059c0ad8d73042d00260038013001200542638bd0802b004c2638047002600dc0048025001a0fec5f4803f14b209fc84591390f5a0b6c06d92eb12ba00548a690e701e5011e0098037001200340da814b037e2fa401f827f0f5a257407992eb15de00b616d802d01b500e600981dd0aea0a3c66886e1040a09fca27803e806b040c01a4009806e004c01c8085001100760038018801302f400e800d008e4b040f580090b9a031432f80ef04e100260038009022e10dc7918e9b04b605fa023c5cd019900760098039006e022c0818ec9010a001c00680130012001c12d83fb149500360068013008e19543298adf08ea020c58b805300d615fc7e9400d800e2c0c4368013098e2c5c00e85b70b7a16ec50c8af7258206cc00687e115be055c485401d802600dc2638b171622011c312850b0026007401cc08504b100760228ff524b62bdc00e8284806b052c07d4033866217f42ff878680630a1405b80a0800b030c002402f80c62382012c1050009006e32884450036)) (q (ReplayFast.packedGroup 4 0x401480050012023c0008003001a16ec5dc400d8002000c0028009011e003400880e7001e00545dc802f12c1004600b8003000a00240478001147a004452d4017800a002404780011631004600280150026000c13f8009011e00049a58bb90e1e1a240284003800a004c13f800d0012023c00085cb096a004404580a9022a006c00180d90132005a00dc011001a0014004808f002a004c0008a5b000e007c17c40179d7a3aec13b8eb88023003425a800500560082007c0050012023c0008018801b0014004808f002a004c31280010052006458c800f04fe096c14287ad12c2003400d8bb9086e33d400b400d800a00240478001001e0a1400c825b0052004c13f80d901323af40678f06800b00340088651000a020a008c0270046004c0088025001a04a400a800b0c4a09fc00b802d039a022c0a58a591c8a16f40258da4805b037c8a68bb6804f008c009800d002a002c312801705f2296400e8bb68047005426380128023003400a800b002600442dc80d708320a1403e8022800b001403d4007800e13c2011c007179500860028f1a803b00140e7401b800a4d3a00cc00717a500460038bd0801b003400e8012801b001c03c800d002a257401c8bb6801b00444ae80070016004403c801904b600345f44019800e0054005801100f2) (q (ReplayFast.packedGroup 2 0x1400a8009001600642dc801300fe06fc00e81251771002e0028bf0801300145f8800d0026001400a81bf0032002c02180090ad209fc2dc806b01ae1b8439787b1017e081480091ff03aa09bc0ae84dd07ee00f420581d8801b00140058003000a004c01b80150002024c5f84005810a000e0028009011e) (ReplayFast.packedGroup 0 0xc01b8001002a00240058019000a001c2dc8032800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31540 : (runProg 6 (evenMask 217) (s31540,get4 s31540 0) p31540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h56 h63 h64 h75 h76 h84 h87 h90 h98 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u73 := (R u107 (R u76 (R u75 Z523 75) 76) 107)
  have u79 := (R u107 (R u76 (R u75 Z526 75) 76) 107)
  have u91 := (R u107 (R u76 (R u75 Z529 75) 76) 107)
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31540 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4093,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z986,(R Z5196 u90 90),Z986,Z986⟩,⟨(R u7 Z1996 7),Z5966,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R Z7132 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z287,Z4444,Z287,Z287⟩,⟨Z1203,(R Z5334 u90 90),Z1203,Z1203⟩,⟨Z2254,Z6382,Z2254,Z2254⟩,⟨Z3323,(R Z7588 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u76 (R u75 Z575 75) 76),(R Z4954 u91 91),(R u76 (R u75 Z575 75) 76),(R u76 (R u75 Z575 75) 76)⟩,⟨Z1633,(R Z5471 u91 91),Z1633,Z1633⟩,⟨(R u57 Z2509 57),(R Z6694 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,(R (R Z7772 u98 98) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5078 u84 84) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1830,Z5632,Z1830,Z1830⟩,⟨Z2680,(R Z6893 u98 98),Z2680,Z2680⟩,Z3735⟩⟩,⟨⟨⟨Z35,(R (R (R Z4187 u63 63) u84 84) u127 127),Z35,Z35⟩,⟨Z1076,(R (R Z5234 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u56 Z2044 56),Z6038,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7300,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4564,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1312 u28 28),(R Z5363 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2339,Z6450,Z2339,Z2339⟩,⟨Z3375,(R Z7647 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z646 u73 73) u79 79),Z4983,(R (R Z646 u73 73) u79 79),(R (R Z646 u73 73) u79 79)⟩,⟨Z1658,Z5513,Z1658,Z1658⟩,⟨Z2573,Z6788,Z2573,Z2573⟩,⟨Z3593,(R Z7828 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),(R Z5102 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5696,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u117 Z2746 117),(R Z6928 u108 108),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4271 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R (R Z5267 u63 63) u127 127),Z1108,Z1108⟩,⟨(R Z2082 u120 120),Z6126,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7390,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4731 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1485,(R Z5398 u90 90),Z1485,Z1485⟩,⟨Z2403,Z6530,Z2403,Z2403⟩,⟨Z3446,(R Z7707 u98 98),Z3446,Z3446⟩⟩,⟨⟨Z684,Z5016,Z684,Z684⟩,⟨Z1726,Z5543,Z1726,Z1726⟩,⟨Z2620,Z6834,Z2620,Z2620⟩,Z3641⟩,⟨⟨Z882,(R (R (R Z5126 u63 63) u84 84) u127 127),Z882,Z882⟩,⟨Z1924,Z5763,Z1924,Z1924⟩,⟨(R u62 Z2790 62),(R Z6995 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4340 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5314 u90 90) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2161 u46 46),(R Z6310 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3204 126),Z7490,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z446,Z4927,Z446,Z446⟩,⟨Z1556,(R Z5431 u91 91),Z1556,Z1556⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6614 u98 98) u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3509,(R (R Z7746 u28 28) u98 98),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5050 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1799 107),(R (R Z5580 u63 63) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2660,Z6864,Z2660,Z2660⟩,Z3689⟩,⟨⟨Z938,(R (R (R Z5156 u63 63) u84 84) u127 127),Z938,Z938⟩,⟨Z1966,(R (R Z5831 u63 63) u127 127),Z1966,Z1966⟩,⟨(R u56 Z2888 56),(R Z7072 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4100,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z995 u28 28),(R Z5203 u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u71 Z2012 71),Z5986,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),(R Z7147 u98 98),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z291,Z4485,Z291,Z291⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5342 u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2266 u12 12) u43 43),Z6398,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3335,(R Z7592 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z583 76),(R Z4964 u91 91),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1641,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1641,Z1641⟩,⟨(R u121 Z2535 121),Z6713,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z7791 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z800,(R (R Z5083 u84 84) u90 90),Z800,Z800⟩,⟨Z1834,(R (R Z5642 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u56 Z2684 56),(R Z6897 u108 108),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4195 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,Z5241,Z1088,Z1088⟩,⟨Z2057,Z6058,Z2057,Z2057⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4588 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5368 u90 90),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R Z2346 u125 125),Z6486,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3382,(R Z7688 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z652,Z4989,Z652,Z652⟩,⟨(R u1 Z1669 1),Z5519,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2582,(R Z6796 u28 28),Z2582,Z2582⟩,Z3606⟩,⟨⟨(R u65 Z849 65),(R Z5107 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1894 u53 53),Z5715,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2761 117),Z6937,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3792⟩⟩,⟨⟨⟨Z141,(R Z4283 u90 90),Z141,Z141⟩,⟨Z1114,Z5275,Z1114,Z1114⟩,⟨(R u57 Z2093 57),Z6150,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3118 u108 108),(R Z7434 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4907 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1496 u125 125),(R Z5406 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6546 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3456,(R Z7728 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z692,Z5030,Z692,Z692⟩,⟨Z1736,Z5549,Z1736,Z1736⟩,⟨Z2635,(R (R Z6840 u28 28) u98 98),Z2635,Z2635⟩,Z3647⟩,⟨⟨Z909,(R Z5132 u84 84),Z909,Z909⟩,⟨Z1931,Z5772,Z1931,Z1931⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7032 u108 108),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4364 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5319 u90 90) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6331,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u126 Z3208 126),(R Z7518 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z459,(R (R Z4937 u90 90) u91 91),Z459,Z459⟩,⟨Z1565,(R Z5438 u91 91),Z1565,Z1565⟩,⟨Z2488,Z6634,Z2488,Z2488⟩,⟨Z3519,(R Z7752 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z761,(R Z5062 u84 84),Z761,Z761⟩,⟨(R Z1814 u67 67),(R (R Z5597 u63 63) u127 127),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2666,(R Z6874 u108 108),Z2666,Z2666⟩,Z3707⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z5171 u63 63) u84 84) u127 127),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1974,(R (R Z5842 u63 63) u127 127),Z1974,Z1974⟩,⟨(R (R u56 Z2899 56) u64 64),Z7077,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4127 u84 84) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1046 u53 53),(R Z5211 u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2019 71),Z6002,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z7164,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z295,Z4515,Z295,Z295⟩,⟨(R u57 Z1242 57),(R Z5347 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,(R Z6411 u28 28),Z2310,Z2310⟩,⟨Z3351,(R Z7596 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4968,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1649,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1649,Z1649⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6732,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3569,(R Z7800 u98 98),Z3569,Z3569⟩⟩,⟨⟨Z804,(R (R Z5089 u84 84) u91 91),Z804,Z804⟩,⟨Z1838,(R (R Z5662 u63 63) u127 127),Z1838,Z1838⟩,⟨Z2695,Z6919,Z2695,Z2695⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4223,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1097 u30 30),Z5248,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2069,Z6079,Z2069,Z2069⟩,⟨(R u57 Z3022 57),(R Z7349 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z334,(R (R Z4647 u63 63) u127 127),Z334,Z334⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5375 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2384 126),(R Z6502 u98 98),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3388,(R (R Z7693 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z663,Z4996,Z663,Z663⟩,⟨(R u65 Z1700 65),Z5525,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2590,(R Z6810 u98 98),Z2590,Z2590⟩,Z3616⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1900 117),Z5736,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6941,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3827⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4308 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1119,Z5292,Z1119,Z1119⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6247,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7448 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4911 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1535 126),(R Z5418 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2438 107),(R Z6558 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3471,(R Z7736 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z700,Z5036,Z700,Z700⟩,⟨Z1788,Z5564,Z1788,Z1788⟩,⟨Z2642,(R Z6846 u28 28),Z2642,Z2642⟩,Z3663⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5142 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1945 u46 46),(R (R Z5778 u63 63) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2825,(R Z7058 u28 28),Z2825,Z2825⟩,Z3866⟩⟩,⟨⟨⟨Z262,Z4371,Z262,Z262⟩,⟨(R u7 Z1149 7),(R (R Z5325 u90 90) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R u75 Z2228 75) 107),Z6350,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u126 Z3303 126),(R (R Z7527 u28 28) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z466 u12 12),(R Z4944 u90 90),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z5452 u91 91),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2500,Z6650,Z2500,Z2500⟩,⟨Z3525,(R (R Z7759 u28 28) u108 108),Z3525,Z3525⟩⟩,⟨⟨Z774,(R Z5068 u84 84),Z774,Z774⟩,⟨Z1822,(R (R Z5607 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u56 Z2671 56),Z6885,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3713⟩,⟨⟨Z971,(R Z5178 u84 84),Z971,Z971⟩,⟨(R u7 Z1981 7),(R (R Z5856 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7097 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4159 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2030,Z6026,Z2030,Z2030⟩,⟨(R u121 Z2963 121),Z7296,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4551 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R Z5355 u90 90),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨(R Z2320 u46 46),Z6431,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3357,(R Z7623 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z620,Z4973,Z620,Z620⟩,⟨Z1654,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1654,Z1654⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6764,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3575,(R (R Z7813 u98 98) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5095 u84 84) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1863,Z5680,Z1863,Z1863⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6924 u98 98),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4251 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1102 u30 30),Z5258,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2078,Z6094,Z2078,Z2078⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7360 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4672 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1470 u30 30),(R Z5390 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2391 126),(R Z6517 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3415,(R Z7697 u98 98),Z3415,Z3415⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5010,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1706 u98 98),Z5532,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R Z2611 u98 98),(R Z6825 u108 108),(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3620⟩,⟨⟨Z873,(R Z5120 u84 84),Z873,Z873⟩,⟨(R u117 Z1909 117),(R (R Z5746 u63 63) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6976,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3831⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4315 u91 91),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1126,(R (R Z5302 u63 63) u127 127),Z1126,Z1126⟩,⟨Z2145,Z6286,Z2145,Z2145⟩,⟨(R u126 Z3200 126),(R Z7461 u98 98),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4916 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1546 126),(R Z5424 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2461,Z6594,Z2461,Z2461⟩,⟨Z3500,(R (R Z7741 u28 28) u98 98),Z3500,Z3500⟩⟩,⟨⟨Z704,Z5042,Z704,Z704⟩,⟨Z1792,Z5570,Z1792,Z1792⟩,⟨Z2646,(R Z6858 u98 98),Z2646,Z2646⟩,Z3672⟩,⟨⟨Z922,(R Z5150 u84 84),Z922,Z922⟩,⟨Z1953,Z5818,Z1953,Z1953⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z7063,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,Z3875⟩⟩,⟨⟨⟨Z270,Z4399,Z270,Z270⟩,⟨Z1193,(R Z5329 u90 90),Z1193,Z1193⟩,⟨(R u107 (R u75 Z2234 75) 107),(R Z6362 u28 28),(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨Z3318,(R Z7568 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z484,(R Z4950 u90 90),Z484,Z484⟩,⟨Z1614,(R Z5465 u91 91),Z1614,Z1614⟩,⟨Z2504,Z6679,Z2504,Z2504⟩,⟨Z3531,(R (R Z7763 u28 28) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5074 u84 84) u90 90),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1826,(R (R Z5616 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2676,Z6889,Z2676,Z2676⟩,Z3727⟩,⟨⟨Z977,(R (R (R Z5186 u63 63) u84 84) u127 127),Z977,Z977⟩,⟨(R u7 Z1990 7),(R Z5915 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),(R Z7118 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4095,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z989,(R Z5197 u90 90),Z989,Z989⟩,⟨(R u7 Z1997 7),Z5970,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),(R (R Z7133 u28 28) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z288,Z4464,Z288,Z288⟩,⟨Z1222,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1222,Z1222⟩,⟨Z2256,(R Z6386 u108 108),Z2256,Z2256⟩,⟨Z3326,(R (R Z7589 u28 28) u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R Z4958 u91 91),(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨Z1634,(R (R (R Z5472 u63 63) u91 91) u127 127),Z1634,Z1634⟩,⟨(R u57 Z2515 57),(R Z6698 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3547,(R Z7778 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5080 u84 84) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1831,Z5633,Z1831,Z1831⟩,⟨Z2681,Z6894,Z2681,Z2681⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,Z5237,Z1077,Z1077⟩,⟨(R u56 Z2046 56),Z6042,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7302,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4567,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5365 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2342 u125 125),(R Z6462 u98 98),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3376,(R (R Z7648 u28 28) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R (R Z647 u73 73) u79 79),Z4984,(R (R Z647 u73 73) u79 79),(R (R Z647 u73 73) u79 79)⟩,⟨Z1659,Z5514,Z1659,Z1659⟩,⟨Z2576,(R Z6789 u108 108),Z2576,Z2576⟩,⟨Z3594,(R Z7844 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),(R Z5103 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1869 u108 108),(R (R Z5697 u63 63) u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u117 Z2748 117),Z6933,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4272 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1110,Z5269,Z1110,Z1110⟩,⟨Z2083,Z6127,Z2083,Z2083⟩,⟨(R (R Z3097 u28 28) u64 64),Z7391,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4732 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1487,(R Z5401 u90 90),Z1487,Z1487⟩,⟨Z2405,(R Z6534 u28 28),Z2405,Z2405⟩,⟨Z3451,(R (R Z7708 u98 98) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z685,Z5019,Z685,Z685⟩,⟨Z1729,Z5544,Z1729,Z1729⟩,⟨Z2623,(R Z6835 u108 108),Z2623,Z2623⟩,Z3642⟩,⟨⟨Z884,(R Z5127 u84 84),Z884,Z884⟩,⟨Z1925,(R (R Z5767 u63 63) u127 127),Z1925,Z1925⟩,⟨(R u62 Z2792 62),(R Z6996 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4344 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5315 u90 90) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2162 u46 46),(R Z6318 u98 98),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3205 126),(R Z7491 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z447,Z4931,Z447,Z447⟩,⟨Z1558,(R Z5432 u91 91),Z1558,Z1558⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6618 u98 98),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3512,(R (R Z7747 u28 28) u98 98),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5056 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1802 107),(R (R Z5586 u63 63) u127 127),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2661,(R Z6865 u108 108),Z2661,Z2661⟩,Z3690⟩,⟨⟨Z940,(R Z5165 u84 84),Z940,Z940⟩,⟨(R Z1971 u98 98),(R (R Z5837 u63 63) u127 127),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u56 Z2891 56),Z7073,(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4116,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z996 u28 28),(R Z5206 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2013 71),(R Z5990 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2951 121),Z7153,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z292,Z4487,Z292,Z292⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5344 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6406,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3337,(R (R Z7593 u28 28) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1642,(R Z5488 u91 91),Z1642,Z1642⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6715,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3564,(R Z7792 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5086 u84 84) u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1835,(R (R Z5646 u63 63) u127 127),Z1835,Z1835⟩,⟨(R u56 Z2685 56),Z6898,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4199,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1089,Z5242,Z1089,Z1089⟩,⟨Z2058,(R Z6062 u28 28),Z2058,Z2058⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7328 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4623,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5371 u90 90),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u126 Z2377 126),(R Z6493 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3384,(R (R Z7689 u28 28) u98 98),Z3384,Z3384⟩⟩,⟨⟨Z653,(R (R Z4990 u63 63) u127 127),Z653,Z653⟩,⟨(R u1 Z1672 1),(R (R Z5520 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2584,Z6804,Z2584,Z2584⟩,Z3613⟩,⟨⟨(R u65 Z851 65),(R Z5108 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1895 u53 53),(R (R Z5716 u63 63) u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2764 117),(R Z6938 u98 98),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3818⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4284 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1115,(R (R Z5276 u63 63) u127 127),Z1115,Z1115⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6151,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3120 u108 108),(R Z7440 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4908 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1497 u125 125),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2428 107),(R Z6550 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3458,(R (R Z7733 u28 28) u98 98),Z3458,Z3458⟩⟩,⟨⟨Z693,Z5031,Z693,Z693⟩,⟨Z1738,(R (R Z5550 u63 63) u127 127),Z1738,Z1738⟩,⟨Z2637,(R Z6841 u28 28),Z2637,Z2637⟩,Z3649⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5136 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1934,(R (R Z5773 u63 63) u127 127),Z1934,Z1934⟩,⟨(R u126 Z2815 126),Z7053,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4367 u63 63) u91 91) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5320 u90 90) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2187 u98 98),(R Z6334 u108 108),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u126 Z3209 126),Z7520,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z460,(R Z4938 u90 90),Z460,Z460⟩,⟨(R Z1579 u63 63),(R (R (R Z5442 u63 63) u91 91) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2489,(R Z6638 u108 108),Z2489,Z2489⟩,⟨Z3521,(R Z7754 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z762,(R Z5063 u84 84),Z762,Z762⟩,⟨Z1818,Z5601,Z1818,Z1818⟩,⟨(R u56 Z2667 56),Z6875,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3708⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5172 u84 84),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R Z1975 u98 98),(R (R Z5846 u63 63) u127 127),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7078 u108 108),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4135 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1047 u53 53),(R Z5212 u91 91),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2021 71),Z6010,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),Z7165,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z296,Z4523,Z296,Z296⟩,⟨(R u57 Z1245 57),(R Z5350 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2316 u46 46),(R Z6418 u98 98),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3352,(R Z7605 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z599,Z4969,Z599,Z599⟩,⟨Z1650,(R Z5494 u91 91),Z1650,Z1650⟩,⟨(R u121 Z2547 121),Z6733,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R (R Z7808 u98 98) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z5091 u84 84) u91 91),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1850,Z5665,Z1850,Z1850⟩,⟨Z2700,Z6920,Z2700,Z2700⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4227,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1098 u30 30),Z5251,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2071,Z6082,Z2071,Z2071⟩,⟨(R u57 Z3033 57),(R Z7353 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4648 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1447,(R Z5376 u90 90),Z1447,Z1447⟩,⟨(R u126 Z2386 126),Z6506,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,(R Z7694 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4997,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z5526,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2607 u98 98),Z6811,(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3617⟩,⟨⟨Z859,(R Z5116 u84 84),Z859,Z859⟩,⟨Z1902,(R (R Z5737 u63 63) u127 127),Z1902,Z1902⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6942 u108 108),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3828⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1123,Z5296,Z1123,Z1123⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6254 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7449 u28 28) u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4913 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1536 126),(R Z5419 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6562 u28 28),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3472,(R (R Z7737 u28 28) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z701,Z5037,Z701,Z701⟩,⟨(R Z1789 u43 43),(R (R Z5565 u63 63) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2643,(R Z6847 u28 28),Z2643,Z2643⟩,Z3665⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5146 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1948 u46 46),(R (R Z5782 u63 63) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2832 56),Z7059,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3868⟩⟩,⟨⟨⟨Z267,Z4379,Z267,Z267⟩,⟨Z1182,(R (R (R (R Z5326 u63 63) u90 90) u91 91) u127 127),Z1182,Z1182⟩,⟨(R u107 (R u75 Z2230 75) 107),Z6354,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u126 Z3306 126),(R Z7529 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4945 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R Z5453 u63 63) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127)⟩,⟨(R Z2501 u108 108),Z6666,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3527,(R Z7760 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z778,(R Z5071 u84 84),Z778,Z778⟩,⟨Z1823,Z5610,Z1823,Z1823⟩,⟨(R u56 Z2672 56),Z6886,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3715⟩,⟨⟨Z973,(R Z5181 u84 84),Z973,Z973⟩,⟨(R u7 Z1984 7),(R (R Z5862 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2938 57),Z7102,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4167 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1058 117),Z5222,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u56 Z2038 56),Z6029,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7297 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4552 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1296,(R Z5356 u90 90),Z1296,Z1296⟩,⟨Z2332,(R Z6434 u108 108),Z2332,Z2332⟩,⟨Z3359,Z7625,Z3359,Z3359⟩⟩,⟨⟨Z621,Z4977,Z621,Z621⟩,⟨Z1655,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1655,Z1655⟩,⟨Z2560,(R Z6775 u108 108),Z2560,Z2560⟩,⟨Z3579,(R Z7823 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5096 u84 84) u91 91),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z5686 u63 63) u127 127),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R Z2716 u84 84),Z6925,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4255 u90 90) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,Z5262,Z1103,Z1103⟩,⟨(R Z2079 u120 120),Z6098,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3071,(R Z7362 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),Z4688,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1472 u30 30),(R Z5391 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2393 126),(R Z6518 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,Z7698,Z3441,Z3441⟩⟩,⟨⟨Z679,(R (R Z5011 u63 63) u127 127),Z679,Z679⟩,⟨Z1718,Z5537,Z1718,Z1718⟩,⟨(R Z2612 u98 98),(R Z6829 u28 28),(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3632⟩,⟨⟨Z875,(R Z5121 u84 84),Z875,Z875⟩,⟨(R u117 Z1911 117),(R (R Z5752 u63 63) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6982 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4328 u91 91),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1127,(R (R Z5306 u63 63) u127 127),Z1127,Z1127⟩,⟨Z2151,Z6294,Z2151,Z2151⟩,⟨(R u126 Z3201 126),(R Z7463 u98 98),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z386,(R Z4919 u84 84),Z386,Z386⟩,⟨Z1553,(R Z5425 u91 91),Z1553,Z1553⟩,⟨Z2463,(R Z6602 u98 98),Z2463,Z2463⟩,⟨Z3501,(R (R Z7742 u28 28) u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),Z5045,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 Z1793 107),(R (R Z5571 u63 63) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2647,(R (R Z6859 u98 98) u108 108),Z2647,Z2647⟩,Z3675⟩,⟨⟨Z924,(R Z5151 u84 84),Z924,Z924⟩,⟨Z1954,Z5821,Z1954,Z1954⟩,⟨(R u56 Z2881 56),(R Z7064 u108 108),(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3876⟩⟩,⟨⟨⟨Z271,(R (R Z4419 u63 63) u127 127),Z271,Z271⟩,⟨(R u56 Z1195 56),(R Z5330 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6366,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨Z3319,(R Z7578 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z491 u73 73) u90 90),(R (R (R Z4951 u63 63) u90 90) u127 127),(R (R Z491 u73 73) u90 90),(R (R Z491 u73 73) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5466 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2505 u108 108),Z6682,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3533,(R (R Z7764 u28 28) u108 108),Z3533,Z3533⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5075 u84 84) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1827,Z5625,Z1827,Z1827⟩,⟨(R u56 Z2677 56),Z6890,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3729⟩,⟨⟨Z980,(R (R (R Z5192 u63 63) u84 84) u127 127),Z980,Z980⟩,⟨(R u7 Z1992 7),Z5947,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2942 57),Z7123,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4096,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z992 u28 28),(R Z5201 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2007 71),Z5974,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),(R Z7135 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z289,(R (R Z4467 u63 63) u127 127),Z289,Z289⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5340 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2259,Z6394,Z2259,Z2259⟩,⟨Z3328,(R Z7590 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 (R u75 Z578 75) 76),(R Z4959 u91 91),(R u76 (R u75 Z578 75) 76),(R u76 (R u75 Z578 75) 76)⟩,⟨Z1637,(R Z5481 u91 91),Z1637,Z1637⟩,⟨(R u57 Z2521 57),Z6702,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3548,(R Z7783 u108 108),Z3548,Z3548⟩⟩,⟨⟨Z798,(R (R Z5081 u84 84) u90 90),Z798,Z798⟩,⟨Z1832,Z5636,Z1832,Z1832⟩,⟨Z2682,Z6895,Z2682,Z2682⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4191 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,Z5239,Z1079,Z1079⟩,⟨(R u56 Z2047 56),Z6049,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7303 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4584,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1362 u11 11) u28 28),(R Z5366 u90 90),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R Z2344 u125 125),Z6466,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3378,(R Z7650 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z649 u79 79),Z4985,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u1 Z1663 1),Z5515,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2579,Z6793,Z2579,Z2579⟩,Z3595⟩,⟨⟨(R u65 Z845 65),(R Z5104 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R (R Z5701 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u117 Z2755 117),Z6935,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1112,Z5270,Z1112,Z1112⟩,⟨(R u57 Z2089 57),(R Z6130 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3106,Z7400,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4905 u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1490,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1490,Z1490⟩,⟨(R (R Z2422 u43 43) u63 63),(R (R Z6538 u28 28) u98 98),(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3452,Z7713,Z3452,Z3452⟩⟩,⟨⟨Z687,(R (R Z5020 u63 63) u127 127),Z687,Z687⟩,⟨Z1734,Z5545,Z1734,Z1734⟩,⟨Z2630,Z6837,Z2630,Z2630⟩,Z3644⟩,⟨⟨Z887,(R Z5128 u84 84),Z887,Z887⟩,⟨Z1928,Z5768,Z1928,Z1928⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z6997 u28 28) u108 108),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4347 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5316 u90 90) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2183 u98 98) u108 108),Z6322,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u126 Z3206 126),Z7499,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z450,Z4935,Z450,Z450⟩,⟨Z1559,(R Z5436 u91 91),Z1559,Z1559⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6622 u98 98),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3515,(R Z7749 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5057 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1805 107),Z5591,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2663,Z6866,Z2663,Z2663⟩,Z3691⟩,⟨⟨Z941,(R Z5166 u84 84),Z941,Z941⟩,⟨(R Z1972 u98 98),Z5838,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u56 Z2894 56),(R Z7074 u98 98),(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4119 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z5994,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),Z7158,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z293,(R (R Z4511 u63 63) u127 127),Z293,Z293⟩,⟨Z1235,(R Z5345 u90 90),Z1235,Z1235⟩,⟨(R Z2268 u12 12),Z6407,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3339,(R Z7594 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z586 76),Z4966,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1643,(R Z5489 u91 91),Z1643,Z1643⟩,⟨(R u121 Z2541 121),Z6716,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R Z7798 u98 98),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z802 76),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1836,(R (R Z5652 u63 63) u127 127),Z1836,Z1836⟩,⟨Z2686,Z6899,Z2686,Z2686⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4211,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1092,Z5245,Z1092,Z1092⟩,⟨Z2061,(R Z6071 u98 98),Z2061,Z2061⟩,⟨Z3018,Z7338,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),Z4627,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1366 u11 11) u28 28),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R u126 Z2380 126),(R Z6494 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3385,(R Z7690 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z654,Z4992,Z654,Z654⟩,⟨(R u1 Z1674 1),Z5522,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2585,Z6807,Z2585,Z2585⟩,Z3614⟩,⟨⟨(R u65 Z853 65),(R Z5109 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,(R (R Z5731 u63 63) u127 127),Z1898,Z1898⟩,⟨(R (R u117 Z2766 117) u125 125),Z6939,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4288 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1116,Z5285,Z1116,Z1116⟩,⟨(R u121 Z2115 121),Z6162,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3121 u108 108),(R Z7444 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4909 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1498 u125 125),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2429,(R (R Z6554 u28 28) u108 108),Z2429,Z2429⟩,⟨Z3469,(R Z7734 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z696,Z5034,Z696,Z696⟩,⟨Z1765,Z5559,Z1765,Z1765⟩,⟨Z2638,(R Z6843 u28 28),Z2638,Z2638⟩,Z3651⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1937,Z5774,Z1937,Z1937⟩,⟨(R u126 Z2816 126),Z7055,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4368 u63 63) u91 91) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5321 u90 90) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2188 u98 98) u108 108),Z6338,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7522 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4939 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R Z5444 u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨Z2490,Z6642,Z2490,Z2490⟩,⟨Z3522,(R (R Z7755 u28 28) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z768,(R Z5066 u84 84),Z768,Z768⟩,⟨Z1819,Z5603,Z1819,Z1819⟩,⟨Z2668,Z6876,Z2668,Z2668⟩,Z3710⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R Z5173 u84 84),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R Z1976 u98 98),(R (R Z5852 u63 63) u127 127),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7090,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4139 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1049 u53 53),(R Z5216 u91 91),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2022 71),(R Z6014 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),Z7166,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z297,Z4531,Z297,Z297⟩,⟨(R u57 Z1248 57),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2318 u46 46),Z6422,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3353,(R Z7607 u98 98),Z3353,Z3353⟩⟩,⟨⟨Z609,Z4971,Z609,Z609⟩,⟨Z1652,(R Z5497 u91 91),Z1652,Z1652⟩,⟨(R u121 Z2548 121),Z6743,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,(R Z7809 u98 98),Z3572,Z3572⟩⟩,⟨⟨Z811,(R (R Z5092 u84 84) u91 91),Z811,Z811⟩,⟨Z1851,Z5670,Z1851,Z1851⟩,⟨Z2706,(R Z6922 u28 28),Z2706,Z2706⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4231,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1100 u30 30),Z5256,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2074,Z6083,Z2074,Z2074⟩,⟨(R u121 Z3046 121),(R Z7357 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4651,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1461,(R Z5380 u90 90),Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z6514,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3412,(R Z7695 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5000,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z5530,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,Z6813,Z2608,Z2608⟩,Z3618⟩,⟨⟨Z864,(R Z5117 u84 84),Z864,Z864⟩,⟨(R u117 Z1903 117),Z5741,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6961 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3829⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1124,(R (R Z5297 u63 63) u127 127),Z1124,Z1124⟩,⟨(R u121 Z2126 121),Z6271,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3181 62),(R Z7451 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4914 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 Z1541 126),(R Z5421 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,(R Z6566 u28 28),Z2454,Z2454⟩,⟨Z3495,(R Z7739 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z702,Z5040,Z702,Z702⟩,⟨(R Z1790 u43 43),Z5566,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2644,(R Z6852 u108 108),Z2644,Z2644⟩,Z3668⟩,⟨⟨Z917,(R (R (R Z5147 u63 63) u84 84) u127 127),Z917,Z917⟩,⟨(R Z1949 u46 46),(R (R Z5788 u63 63) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7060 u98 98),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,Z3873⟩⟩,⟨⟨⟨Z268,Z4383,Z268,Z268⟩,⟨Z1183,(R Z5327 u90 90),Z1183,Z1183⟩,⟨(R u107 Z2232 107),Z6358,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7559,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4946 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R Z5458 u91 91),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨(R Z2502 u108 108),(R Z6675 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3528,(R Z7761 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1824,Z5611,Z1824,Z1824⟩,⟨(R u56 Z2673 56),Z6887,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3725⟩,⟨⟨Z974,(R (R (R Z5182 u63 63) u84 84) u127 127),Z974,Z974⟩,⟨(R u7 Z1986 7),(R (R Z5868 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),Z7113,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4172 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),Z5227,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2041,Z6030,Z2041,Z2041⟩,⟨Z2965,Z7298,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z306 7),Z4559,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5361 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2334,Z6442,Z2334,Z2334⟩,⟨Z3372,(R Z7628 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z625,(R (R Z4978 u63 63) u127 127),Z625,Z625⟩,⟨Z1656,Z5509,Z1656,Z1656⟩,⟨Z2561,(R Z6785 u98 98),Z2561,Z2561⟩,⟨Z3589,Z7824,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5100 u84 84) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1866 u98 98) u108 108),Z5691,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6926,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4259 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,Z5263,Z1105,Z1105⟩,⟨(R Z2080 u120 120),Z6114,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3092 u64 64),(R Z7366 u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4691 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1481,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1481,Z1481⟩,⟨(R u126 Z2394 126),(R Z6519 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,(R Z7701 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z680,Z5014,Z680,Z680⟩,⟨Z1723,Z5540,Z1723,Z1723⟩,⟨Z2613,(R Z6831 u98 98),Z2613,Z2613⟩,Z3633⟩,⟨⟨Z877,(R Z5122 u84 84),Z877,Z877⟩,⟨(R u117 Z1914 117),Z5761,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6992 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3833⟩⟩,⟨⟨⟨Z194,(R Z4331 u91 91),Z194,Z194⟩,⟨Z1128,(R (R Z5312 u63 63) u127 127),Z1128,Z1128⟩,⟨(R Z2157 u46 46),Z6298,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3202 126),Z7469,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1554,(R Z5429 u91 91),Z1554,Z1554⟩,⟨Z2472,(R Z6610 u98 98),Z2472,Z2472⟩,⟨Z3505,(R (R Z7743 u28 28) u98 98),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5046 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 Z1796 107),Z5575,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2649,(R Z6860 u98 98),Z2649,Z2649⟩,Z3677⟩,⟨⟨Z926,(R Z5152 u84 84),Z926,Z926⟩,⟨Z1959,(R (R Z5822 u63 63) u127 127),Z1959,Z1959⟩,⟨(R u56 Z2884 56),Z7069,(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3877⟩⟩,⟨⟨⟨Z272,(R (R Z4420 u63 63) u127 127),Z272,Z272⟩,⟨(R u56 Z1197 56),(R Z5332 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6370 u98 98),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3321,(R Z7584 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u76 (R u75 Z573 75) 76),(R Z4952 u91 91),(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5467 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u108 108),Z6686,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3534,(R (R Z7765 u28 28) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5076 u84 84) u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1828,Z5626,Z1828,Z1828⟩,⟨(R u56 Z2678 56),(R Z6891 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3732⟩,⟨⟨Z982,(R (R Z5193 u90 90) u91 91),Z982,Z982⟩,⟨(R u7 Z1993 7),Z5954,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2943 57),(R Z7124 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4099,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z994 u28 28),(R Z5202 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2010 71),Z5978,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2948 57),(R Z7141 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z290,(R (R Z4468 u63 63) u127 127),Z290,Z290⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5341 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6395,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3333,(R Z7591 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u76 (R u75 Z580 75) 76),(R Z4960 u91 91),(R u76 (R u75 Z580 75) 76),(R u76 (R u75 Z580 75) 76)⟩,⟨Z1639,(R Z5482 u91 91),Z1639,Z1639⟩,⟨(R u57 Z2522 57),Z6710,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3550,(R Z7787 u108 108),Z3550,Z3550⟩⟩,⟨⟨Z799,(R (R Z5082 u84 84) u90 90),Z799,Z799⟩,⟨Z1833,(R (R Z5637 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u56 Z2683 56),Z6896,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4192 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,Z5240,Z1082,Z1082⟩,⟨Z2052,Z6050,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7316 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4587 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),(R Z5367 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2345 u125 125),Z6471,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3380,(R Z7656 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),Z4986,(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨(R u1 Z1666 1),Z5516,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2581,Z6795,Z2581,Z2581⟩,Z3596⟩,⟨⟨(R u65 Z847 65),(R Z5105 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R (R Z5707 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u117 Z2758 117),(R Z6936 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4276 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1113,Z5271,Z1113,Z1113⟩,⟨(R u57 Z2091 57),(R Z6131 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3115,(R Z7413 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4906 u84 84) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1495 u125 125),(R Z5403 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2423 u43 43),(R Z6542 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3454,(R Z7723 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z689,Z5029,Z689,Z689⟩,⟨Z1735,Z5546,Z1735,Z1735⟩,⟨Z2632,(R Z6839 u28 28),Z2632,Z2632⟩,Z3645⟩,⟨⟨Z897,(R Z5131 u84 84),Z897,Z897⟩,⟨Z1930,Z5769,Z1930,Z1930⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6999 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4348 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5317 u90 90) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2185 u108 108),Z6330,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3207 126),(R Z7512 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z458,(R (R Z4936 u63 63) u127 127),Z458,Z458⟩,⟨Z1564,(R Z5437 u91 91),Z1564,Z1564⟩,⟨Z2482,(R Z6626 u98 98),Z2482,Z2482⟩,⟨Z3517,(R (R Z7750 u28 28) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z758,(R Z5060 u84 84),Z758,Z758⟩,⟨(R u107 Z1808 107),Z5596,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2665,Z6867,Z2665,Z2665⟩,Z3696⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R Z5170 u84 84),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R Z1973 u98 98),Z5841,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u56 Z2897 56),Z7075,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4049 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4120 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,(R Z5208 u91 91),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R Z5998 u98 98),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),(R Z7163 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z294,(R (R Z4512 u63 63) u127 127),Z294,Z294⟩,⟨(R u57 Z1239 57),(R Z5346 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,(R Z6410 u28 28),Z2295,Z2295⟩,⟨Z3341,(R Z7595 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z589 76),Z4967,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1646,(R Z5492 u91 91),Z1646,Z1646⟩,⟨(R u121 Z2542 121),(R Z6727 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,(R (R Z7799 u98 98) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5088 u84 84) u91 91),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1837,Z5661,Z1837,Z1837⟩,⟨Z2694,Z6900,Z2694,Z2694⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4215,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,(R (R Z5246 u63 63) u127 127),Z1095,Z1095⟩,⟨Z2067,Z6074,Z2067,Z2067⟩,⟨(R u57 Z3020 57),Z7348,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u79 79) u87 87),Z4644,(R (R (R u71 (R Z333 u67 67) 71) u79 79) u87 87),(R (R (R u71 (R Z333 u67 67) 71) u79 79) u87 87)⟩,⟨(R u76 Z1439 76),(R Z5374 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2382 126),(R Z6495 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3386,(R Z7692 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z657,Z4995,Z657,Z657⟩,⟨(R u65 Z1698 65),Z5524,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2586,(R Z6808 u28 28),Z2586,Z2586⟩,Z3615⟩,⟨⟨(R u65 Z854 65),(R Z5113 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,Z5732,Z1899,Z1899⟩,⟨(R (R u117 Z2767 117) u125 125),Z6940,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3824⟩⟩,⟨⟨⟨Z164,(R Z4291 u90 90),Z164,Z164⟩,⟨Z1118,(R (R Z5291 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u121 Z2117 121),Z6234,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3123 u108 108),(R (R Z7445 u28 28) u98 98),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4910 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u126 Z1530 126),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2432 107),(R (R Z6555 u28 28) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3470,(R Z7735 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z699,(R (R Z5035 u63 63) u127 127),Z699,Z699⟩,⟨(R Z1787 u43 43),Z5560,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2640,(R (R Z6844 u28 28) u108 108),Z2640,Z2640⟩,Z3661⟩,⟨⟨(R Z913 u84 84),(R Z5138 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1943,Z5777,Z1943,Z1943⟩,⟨(R u126 Z2818 126),Z7057,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3864⟩⟩,⟨⟨⟨Z247,Z4369,Z247,Z247⟩,⟨(R u7 Z1148 7),(R (R Z5322 u90 90) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2226 107),Z6342,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3302 126),(R Z7526 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4940 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R Z5447 u91 91),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨Z2495,Z6646,Z2495,Z2495⟩,⟨Z3524,(R Z7757 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z773,(R Z5067 u84 84),Z773,Z773⟩,⟨Z1820,Z5606,Z1820,Z1820⟩,⟨Z2670,(R Z6879 u108 108),Z2670,Z2670⟩,Z3712⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z1977,Z5855,Z1977,Z1977⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7091 u108 108),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4151 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1054,(R Z5220 u91 91),Z1054,Z1054⟩,⟨(R u71 Z2023 71),Z6022,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z7294,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z298,Z4548,Z298,Z298⟩,⟨(R u121 Z1279 121),(R Z5353 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2319 u46 46),Z6430,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3355,Z7613,Z3355,Z3355⟩⟩,⟨⟨Z615,Z4972,Z615,Z615⟩,⟨Z1653,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1653,Z1653⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6744 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3574,(R Z7810 u98 98),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5094 u84 84) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1854,(R (R Z5671 u63 63) u127 127),Z1854,Z1854⟩,⟨(R (R Z2714 u84 84) u120 120),Z6923,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4248,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1101 u30 30),(R (R Z5257 u63 63) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2077 u120 120),(R Z6086 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7358 u28 28) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4671 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1469 u30 30),(R (R (R Z5381 u63 63) u90 90) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2390 126),Z6515,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3413,(R Z7696 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5001 u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R (R Z5531 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2610 u98 98),Z6816,(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3619⟩,⟨⟨Z866,(R Z5119 u84 84),Z866,Z866⟩,⟨(R u117 Z1905 117),(R (R Z5742 u63 63) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2772,(R Z6972 u28 28),Z2772,Z2772⟩,Z3830⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1125,Z5301,Z1125,Z1125⟩,⟨Z2136,Z6274,Z2136,Z2136⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7457 u108 108),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4915 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 Z1542 126),(R Z5423 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2459,Z6574,Z2459,Z2459⟩,⟨Z3498,(R Z7740 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z703,(R (R Z5041 u63 63) u127 127),Z703,Z703⟩,⟨(R Z1791 u43 43),Z5567,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2645,(R Z6856 u98 98),Z2645,Z2645⟩,Z3670⟩,⟨⟨Z921,(R Z5149 u84 84),Z921,Z921⟩,⟨(R Z1950 u46 46),Z5817,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2863 117),Z7061,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3874⟩⟩,⟨⟨⟨Z269,Z4391,Z269,Z269⟩,⟨(R u56 Z1191 56),(R Z5328 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6359,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨Z3317,(R Z7562 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z481 76),(R Z4947 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1606,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1606,Z1606⟩,⟨(R Z2503 u108 108),Z6678,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3530,(R Z7762 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5073 u84 84) u90 90) u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1825,Z5615,Z1825,Z1825⟩,⟨Z2675,Z6888,Z2675,Z2675⟩,Z3726⟩,⟨⟨Z976,(R Z5185 u84 84),Z976,Z976⟩,⟨(R u7 Z1987 7),Z5899,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),(R Z7114 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R Z4184 u84 84),(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R Z1070 u87 87),Z5233,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u56 Z2042 56),Z6031,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7299 u98 98),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z312 7),Z4563,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2336,Z6446,Z2336,Z2336⟩,⟨Z3373,(R Z7643 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z635,Z4979,Z635,Z635⟩,⟨Z1657,Z5511,Z1657,Z1657⟩,⟨Z2567,Z6786,Z2567,Z2567⟩,⟨Z3591,Z7825,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1867 u98 98),(R (R Z5692 u63 63) u127 127),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6927,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4263 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,Z5266,Z1107,Z1107⟩,⟨(R Z2081 u120 120),Z6118,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7383,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4707 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1484,(R Z5397 u90 90),Z1484,Z1484⟩,⟨Z2401,Z6526,Z2401,Z2401⟩,⟨Z3445,(R Z7705 u98 98),Z3445,Z3445⟩⟩,⟨⟨Z683,Z5015,Z683,Z683⟩,⟨Z1724,(R (R Z5541 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2619,Z6832,Z2619,Z2619⟩,Z3635⟩,⟨⟨Z879,(R Z5125 u84 84),Z879,Z879⟩,⟨Z1919,Z5762,Z1919,Z1919⟩,⟨(R u62 Z2789 62),(R (R Z6993 u28 28) u98 98),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4332 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5313 u90 90) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2159 u46 46),Z6306,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3203 126),(R Z7484 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z440,Z4924,Z440,Z440⟩,⟨Z1555,(R (R (R Z5430 u63 63) u91 91) u127 127),Z1555,Z1555⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6611 u98 98),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3506,(R (R (R Z7744 u28 28) u98 98) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z714 7),Z5049,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1797,(R (R Z5576 u63 63) u127 127),Z1797,Z1797⟩,⟨Z2658,(R Z6861 u98 98),Z2658,Z2658⟩,Z3679⟩,⟨⟨Z935,(R Z5155 u84 84),Z935,Z935⟩,⟨Z1965,(R (R Z5827 u63 63) u127 127),Z1965,Z1965⟩,⟨(R u56 Z2885 56),Z7071,(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3878⟩⟩,⟨⟨⟨Z285,Z4432,Z285,Z285⟩,⟨(R u56 Z1200 56),(R Z5333 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2253,Z6374,Z2253,Z2253⟩,⟨Z3322,Z7586,Z3322,Z3322⟩⟩,⟨⟨(R u76 (R u75 Z574 75) 76),(R Z4953 u91 91),(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5468 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z6690 u108 108),Z2507,Z2507⟩,⟨Z3545,(R Z7766 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5077 u84 84) u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1829,(R (R Z5631 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u56 Z2679 56),Z6892,(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3733⟩,⟨⟨Z983,(R Z5195 u90 90),Z983,Z983⟩,⟨(R u7 Z1995 7),Z5958,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2944 57),(R Z7128 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4091⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31540 ok31540)
