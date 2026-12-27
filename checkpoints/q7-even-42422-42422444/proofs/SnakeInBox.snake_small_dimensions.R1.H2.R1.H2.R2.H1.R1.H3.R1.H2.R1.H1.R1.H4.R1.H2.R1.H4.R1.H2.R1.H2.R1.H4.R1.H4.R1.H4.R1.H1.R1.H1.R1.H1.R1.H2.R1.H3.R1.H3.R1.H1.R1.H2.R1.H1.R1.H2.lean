import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s38814 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 891794097059708948) (lf 90117)) (node (lf 55528357437477) (lf 8486403077401597247512) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514274869385) (lf 112157300195392) (lf 110514274869385) (lf 110514274869385)) (node (lf 17181802672) (lf 137999044771866) (lf 17181802672) (lf 17181802672))) (node (node (lf 110511187435657) (lf 9328656436) (lf 101166479114282) (lf 110511187435657)) (node (lf 103915460059301) (lf 109959619084328) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396576851988690042896) (lf 9150566957436944203852) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007277) (lf 16845832272) (lf 2007277) (lf 2007277))) (node (node (lf 11879456905) (lf 123158725222472) (lf 11879456905) (lf 11879456905)) (node (lf 12416508055) (lf 8486457131592242069548) (lf 12416508055) (lf 12416508055)) (node (lf 9224371956382669815962) (lf 1117018060370149476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211559) (lf 828744803935240200) (lf 3211559) (lf 3211559))) (node (node (lf 101165338640520) (lf 15033491582) (lf 101165338640520) (lf 101165338640520)) (node (lf 46734412128323) (lf 126458870415412) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808136231) (lf 1130534357749841932) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260753) (lf 7453151215494289850380) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1138823) (lf 1035911486507892760) (lf 82470352125974) (lf 1138823)) (node (lf 1368103) (lf 1117015863091724312) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 126458870415424) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007267) (lf 134701180977188) (lf 2007267) (lf 2007267))) (node (node (lf 5167751181) (lf 126453166161972) (lf 891820490707484740) (lf 5167751181)) (node (lf 4228259887) (lf 119855223881768) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369429) (lf 1008926177526235220) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105569) (lf 138001863278660) (lf 2105569) (lf 2105569))) (node (node (lf 1220629) (lf 123158993657932) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 9150620983040286703660) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451407) (lf 1130493675550572552) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506477) (lf 738665112659066888) (lf 3506477) (lf 3506477))) (node (node (lf 761883) (lf 136347495776263) (lf 761883) (lf 761883)) (node (lf 112713432342661) (lf 123157785083962) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500755017) (lf 1103490770289606676) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539291) (lf 8781343810401557757964) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483134469) (lf 15032713223) (lf 747687705076613156) (lf 2483134469)) (node (lf 57727649128485) (lf 1026915279751708712) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947140) (lf 1008922878185996360) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007269) (lf 1130525563401519142) (lf 2007269) (lf 2007269))) (node (node (lf 385055) (lf 123157785698362) (lf 7305793463174249873470) (lf 385055)) (node (lf 16040452263) (lf 918828887084269612) (lf 16040452263) (lf 16040452263)) (node (lf 14161600663) (lf 1117009263874359380) (lf 14161600663) (lf 14161600663)) (node (lf 3293449) (lf 138002265997386) (lf 3293449) (lf 3293449))) (node (node (lf 10256524826167014998022) (lf 1026937272601968724) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685099180) (lf 125351036977204) (lf 12685099180) (lf 12685099180)) (node (lf 17181712604) (lf 137997836812296) (lf 17181712604) (lf 17181712604)) (node (lf 3440955) (lf 882806691161735176) (lf 3440955) (lf 3440955))) (node (node (lf 6375596055) (lf 1035911484024356888) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 954865382698156090) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176132714901618730) (lf 1103473178237517846) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3457387) (lf 882782498684698636) (lf 3457387) (lf 3457387)))) (node (node (node (lf 319495) (lf 918828887084204043) (lf 882806693175001126) (lf 319495)) (node (lf 783720904639398026) (lf 102263037575208) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 1026930673317609544) (lf 6376005711) (lf 6376005711)) (node (lf 1007723) (lf 1130534359763107882) (lf 1007723) (lf 1007723))) (node (node (lf 1695903) (lf 119852807749643) (lf 108858631127110) (lf 1695903)) (node (lf 3557187603) (lf 1116987273641459756) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 1117012562812010586) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 134706147213416) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346069) (lf 1117012562409111563) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033746499) (lf 112157300195380) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 1130496974353940492) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227973) (lf 74772696924168) (lf 3227973) (lf 3227973))) (node (node (lf 2886000675) (lf 1116976278525083672) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 9150611983537613340730) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076833871) (lf 137998776467478) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506553) (lf 738671708655091732) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 155659) (lf 9060565003) (lf 81370840432660) (lf 155659)) (node (lf 55528357404677) (lf 9150503878454858579992) (lf 55528357404677) (lf 55528357404677)) (node (lf 110514207752328) (lf 1026937269984591936) (lf 110514207752328) (lf 110514207752328)) (node (lf 1007735) (lf 1103473179177041956) (lf 1007735) (lf 1007735))) (node (node (lf 900803497552822404) (lf 112159514787892) (lf 7453367404769078444074) (lf 900803497552822404)) (node (lf 97318390243469) (lf 1035940071326973992) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 123158993387596) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 16443179112) (lf 1941693) (lf 1941693))) (node (node (lf 1812127763) (lf 1026930675532202056) (lf 1812127763) (lf 1812127763)) (node (lf 12819161239) (lf 1008926174841880620) (lf 12819161239) (lf 12819161239)) (node (lf 761947) (lf 136347898544234) (lf 761947) (lf 761947)) (node (lf 3326247) (lf 675614716802023432) (lf 3326247) (lf 3326247))) (node (node (lf 6107389979) (lf 125351439925259) (lf 6107389979) (lf 6107389979)) (node (lf 55531042054213) (lf 1035953265466703924) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 1130488178797658132) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391829) (lf 666609717644263436) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204363) (lf 94560953106443) (lf 7010528444612839030810) (lf 1204363)) (node (lf 10847144907794660253702) (lf 9150611964845915668504) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 981897982156300426) (lf 1035953265466703936) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056403) (lf 137999715991588) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835717) (lf 136347495333899) (lf 107764488405060) (lf 112711552835717)) (node (lf 7449468971) (lf 136354475212840) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632852) (lf 981901275455766612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3227907) (lf 1130534361507938372) (lf 3227907) (lf 3227907))) (node (node (lf 46732801155093) (lf 112157300195339) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559979) (lf 1116987274044571692) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913288357382577569822) (lf 1130496974085505032) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244337) (lf 828753600028393480) (lf 3244337) (lf 3244337))) (node (node (lf 761877) (lf 9329164394) (lf 761877) (lf 761877)) (node (lf 125908377247941) (lf 1008916280176607290) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738601) (lf 134700107169812) (lf 66527500738601) (lf 66527500738601)) (node (lf 3318163) (lf 738667310608580620) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 125353654517800) (lf 828759099465662500) (lf 9463472261)) (node (lf 10920940892388331913224) (lf 112155286732840) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 112713566560397) (lf 9150539933640156676168) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800679) (lf 134702523826218) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 102261695397899) (lf 891817186803892286) (lf 1187979)) (node (lf 35737416622121) (lf 1026915279751774252) (lf 35737416622121) (lf 35737416622121)) (node (lf 14094483606) (lf 1035951074228093018) (lf 14094483606) (lf 14094483606)) (node (lf 3244301) (lf 16442392656) (lf 3244301) (lf 3244301))) (node (node (lf 87421443301523) (lf 1117009264881107028) (lf 87421443301523) (lf 87421443301523)) (node (lf 69823350956063) (lf 8456241204) (lf 69823350956063) (lf 69823350956063)) (node (lf 6778806339) (lf 137997836943368) (lf 6778806339) (lf 6778806339)) (node (lf 3244351) (lf 101164197281800) (lf 3244351) (lf 3244351))) (node (node (lf 14966579355) (lf 774702702281457688) (lf 14966579355) (lf 14966579355)) (node (lf 113812943986883) (lf 8412697184591615311930) (lf 113812943986883) (lf 113812943986883)) (node (lf 7315742765) (lf 134702523662358) (lf 7315742765) (lf 7315742765)) (node (lf 3309935) (lf 909804097522712588) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1368199) (lf 123156845395975) (lf 101166210547750) (lf 1368199)) (node (lf 1417261) (lf 15032909864) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1117002666804592712) (lf 7449731147) (lf 7449731147)) (node (lf 2056379) (lf 138000521101360) (lf 2056379) (lf 2056379))) (node (node (lf 1140957193) (lf 125351036977163) (lf 1071967769371213898) (lf 1140957193)) (node (lf 1466531) (lf 900814490588217388) (lf 1466531) (lf 1466531)) (node (lf 104576584816600607743361050) (lf 125359358984292) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244315) (lf 5682227753418909384712) (lf 3244315) (lf 3244315))) (node (node (lf 1677893641) (lf 125359359058020) (lf 1677893641) (lf 1677893641)) (node (lf 13624713411) (lf 123159530078260) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304034852) (lf 1103489670241091596) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260743) (lf 1071931485487562760) (lf 3260743) (lf 3260743))) (node (node (lf 12013838499) (lf 8043618169236979400728) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 1116994970223198266) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503516619794991923246) (lf 1130494776270176282) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375485) (lf 891813891221798932) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548883) (lf 83571943833624) (lf 828753600967917590) (lf 548883)) (node (lf 125905692565667) (lf 954846691000483864) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 116556688949312) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007715) (lf 134702523777060) (lf 1007715) (lf 1007715))) (node (node (lf 221195) (lf 119852807651339) (lf 909820590197129258) (lf 221195)) (node (lf 8707709976289488486564) (lf 1026937269984591912) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916739) (lf 1026932872340865100) (lf 14295916739) (lf 14295916739)) (node (lf 69826975096895) (lf 138001460625470) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10403094675) (lf 109960491778120) (lf 10403094675) (lf 10403094675)) (node (lf 104465954029718) (lf 1035951071141085228) (lf 104465954029718) (lf 104465954029718)) (node (lf 15101305051) (lf 16845283408) (lf 15101305051) (lf 15101305051)) (node (lf 3195179) (lf 6272586614173472079880) (lf 3195179) (lf 3195179))) (node (node (lf 120409073868947) (lf 1117018061242564708) (lf 120409073868947) (lf 120409073868947)) (node (lf 112713432342723) (lf 1117019159478976564) (lf 112713432342723) (lf 112713432342723)) (node (lf 130857387704486) (lf 1103475377126588436) (lf 130857387704486) (lf 130857387704486)) (node (lf 3178841) (lf 6125012663782550487052) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597587) (lf 4295294987) (lf 765696606027989018) (lf 1597587)) (node (lf 1035923583015338118) (lf 1116976278525526040) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 136347495776320) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 134702523793446) (lf 1728691) (lf 1728691))) (node (node (lf 918828891648401546) (lf 102258876825611) (lf 111063023091786) (lf 918828891648401546)) (node (lf 11879702699) (lf 1117018059967332392) (lf 11879702699) (lf 11879702699)) (node (lf 121510330671253) (lf 1117015867118256212) (lf 121510330671253) (lf 121510330671253)) (node (lf 3350935) (lf 134703462678598) (lf 3350935) (lf 3350935))) (node (node (lf 83572884127876) (lf 1117004867103031372) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015911211163) (lf 123157785034804) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070927) (lf 1130507969201946632) (lf 14967070927) (lf 14967070927)) (node (lf 3375413) (lf 8781397851398063046664) (lf 3375413) (lf 3375413))) (node (node (lf 253979) (lf 83566373699608) (lf 253979) (lf 253979)) (node (lf 8412670172896167502018) (lf 900822188511789114) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030211084331) (lf 1103503964429336596) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424613) (lf 828755799320117260) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000375941) (lf 7113867275) (lf 855774095059959844) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 7113965608) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990904631520952460) (lf 9150566955237920948296) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1693419988264583272) (lf 1130512369530224682) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695889) (lf 102263910547514) (lf 891820484265033796) (lf 1695889)) (node (lf 11215908654132681342992) (lf 94566456131628) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972287513) (lf 8486529214475047567450) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244303) (lf 138004682096720) (lf 3244303) (lf 3244303))) (node (node (lf 10671562903) (lf 123159932780551) (lf 10671562903) (lf 10671562903)) (node (lf 12819325103) (lf 1026930672914726964) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 666609718919331852) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 855758701897170952) (lf 3375425) (lf 3375425))) (node (node (lf 999903581552459926) (lf 83567179104280) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503794375) (lf 981886981804605498) (lf 15503794375) (lf 15503794375)) (node (lf 1941733) (lf 1130511268676403222) (lf 1941733) (lf 1941733)) (node (lf 3391859) (lf 675621313871790100) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79790579942186610048679940) (lf 94565113888779) (lf 7453376409769309945894) (lf 79790579942186610048679940)) (node (lf 26941055082509) (lf 8456241192) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 1008922878454431820) (lf 13893198023) (lf 13893198023)) (node (lf 2105595) (lf 134702926594110) (lf 2105595) (lf 2105595))) (node (node (lf 139273) (lf 9329000512) (lf 6980042832) (lf 139273)) (node (lf 1387172460461703204) (lf 1008918478260371500) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066955) (lf 136354475212906) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490077) (lf 630578720528236552) (lf 3490077) (lf 3490077))) (node (node (lf 84122774184073) (lf 126458870415371) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161600707) (lf 1117009263874179124) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260004) (lf 134699570298892) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195211) (lf 6051198665889813790732) (lf 3195211) (lf 3195211))) (node (node (lf 15235080355) (lf 9150422813661565763608) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 123158724673600) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407076245678) (lf 138001058578458) (lf 131407076245678) (lf 131407076245678)) (node (lf 3473789) (lf 855765300040679444) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138821) (lf 954846693215076376) (lf 101165136936982) (lf 1138821)) (node (lf 1026915284114751620) (lf 981868290106933272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 119853881704512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 1103492970386636836) (lf 811059) (lf 811059))) (node (node (lf 1269899) (lf 15032811531) (lf 891809490222497840) (lf 1269899)) (node (lf 8707709976289488437388) (lf 116556688949288) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728659) (lf 1035940072937799756) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902398014) (lf 138001460822078) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14161207443) (lf 109959619084299) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 8486529189186280128556) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 1103464381204840456) (lf 15101305037) (lf 15101305037)) (node (lf 3375405) (lf 6272631650169745866760) (lf 3375405) (lf 3375405))) (node (node (lf 981886983751221386) (lf 1117019159478976523) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907840311491) (lf 136347898544180) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071983720075411622) (lf 101165002874900) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359067) (lf 7305604284502109274124) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 112159514787880) (lf 891797395594592282) (lf 872488965)) (node (lf 26940786663433) (lf 900814488306286632) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551710733) (lf 8412634141893413404744) (lf 59928551710733) (lf 59928551710733)) (node (lf 958565) (lf 1130514568285077542) (lf 958565) (lf 958565))) (node (node (lf 385041) (lf 954865384912748602) (lf 12348883032) (lf 385041)) (node (lf 11745452199) (lf 126452293746728) (lf 11745452199) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 9150611997831264501844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 138001997692998) (lf 3178761) (lf 3178761))) (node (node (lf 116558232961156) (lf 123159530078219) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150619963546) (lf 112155286831156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101313244) (lf 1130514566271811592) (lf 15101313244) (lf 15101313244)) (node (lf 3506485) (lf 8191120055436793167880) (lf 3506485) (lf 3506485))) (node (node (lf 2080595991) (lf 954846689523728408) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 918836585679126586) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 109412288176133265261609034) (lf 1130534358286712852) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3342697) (lf 891813890684928012) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221666949) (lf 8456044555) (lf 828755801064947750) (lf 13221666949)) (node (lf 96218878664867) (lf 1026922976333217832) (lf 96218878664867) (lf 96218878664867)) (node (lf 1062970472097415308) (lf 123158724952136) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140754200461496) (lf 138000118513706) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1302663) (lf 112155286831115) (lf 1071964470836396100) (lf 1302663)) (node (lf 97318457409680) (lf 954857684640202796) (lf 97318457409680) (lf 97318457409680)) (node (lf 1549287205720621080) (lf 9150621008329054142554) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3162391) (lf 16845176920) (lf 3162391) (lf 3162391))) (node (node (lf 1302679) (lf 1035947767908483083) (lf 1302679) (lf 1302679)) (node (lf 175926223028272) (lf 981896874993221684) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 1103466580496564236) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 882780299661443080) (lf 3522881) (lf 3522881))) (node (node (lf 1297071879068254224) (lf 123155503284248) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 1646665) (lf 1117015865373425722) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 137998776270870) (lf 15906676909) (lf 15906676909)) (node (lf 3408249) (lf 828747003763834900) (lf 3408249) (lf 3408249)))) (node (node (node (lf 79791760605869320014209030) (lf 94567329153068) (lf 1071947978162110502) (lf 79791760605869320014209030)) (node (lf 11068532859376786243596) (lf 1026930672914726952) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714439) (lf 954875279644983372) (lf 16040714439) (lf 16040714439)) (node (lf 2105589) (lf 138001998348358) (lf 2105589) (lf 2105589))) (node (node (lf 663569) (lf 954873081225707592) (lf 663569) (lf 663569)) (node (lf 12416606375) (lf 9150503889449974857772) (lf 12416606375) (lf 12416606375)) (node (lf 9224371956933029675210) (lf 9150621013826612281444) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277089) (lf 666607517010395144) (lf 3277089) (lf 3277089))) (node (node (lf 828746454143238280) (lf 136354475212807) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8338874188302428700867) (lf 119853881704500) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1130525561656688652) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 828743704692031500) (lf 3490125) (lf 3490125))) (node (node (lf 1351717) (lf 1116976278525181976) (lf 1351717) (lf 1351717)) (node (lf 57730333810761) (lf 1117002666804314176) (lf 57730333810761) (lf 57730333810761)) (node (lf 140753462198448) (lf 1130512368456482842) (lf 140753462198448) (lf 140753462198448)) (node (lf 3383707) (lf 8191237155624174780436) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 909808493958610964) (lf 155653)) (node (lf 29139809902597) (lf 900803495471939608) (lf 29139809902597) (lf 29139809902597)) (node (lf 13490503876) (lf 1117004865827602496) (lf 13490503876) (lf 13490503876)) (node (lf 958563) (lf 1130525562596212762) (lf 958563) (lf 958563))) (node (node (lf 684626317392527492) (lf 109960223064116) (lf 7453340383171314171946) (lf 684626317392527492)) (node (lf 95119232770189) (lf 954875276826345512) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513254010252525584) (lf 981896877409255500) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007261) (lf 16443179096) (lf 2007261) (lf 2007261))) (node (node (lf 96766755176584) (lf 1026930672914726919) (lf 96766755176584) (lf 96766755176584)) (node (lf 12819259559) (lf 954857686116761644) (lf 12819259559) (lf 12819259559)) (node (lf 1810525) (lf 1117019159479009382) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 7231799291609604079624) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 15033417739) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 15033253940) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798918) (lf 1103464382010146836) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293521) (lf 666609716033650700) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1204359) (lf 1116976279532273688) (lf 6272631660065350516762) (lf 1204359)) (node (lf 10846892702916925472774) (lf 123155503890456) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 120410282221763) (lf 15033253952) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007251) (lf 1103503965503078436) (lf 2007251) (lf 2007251))) (node (node (lf 81000834017446539126980612) (lf 9060565044) (lf 909834889216999492) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 125359358771240) (lf 7449485359) (lf 7449485359)) (node (lf 51133264076821) (lf 8412697198885266473044) (lf 51133264076821) (lf 51133264076821)) (node (lf 3162371) (lf 134703328460868) (lf 3162371) (lf 3162371))) (node (node (lf 3556941843) (lf 1026932871938015243) (lf 3556941843) (lf 3556941843)) (node (lf 11585104751532957909018) (lf 1035922480751755308) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451359) (lf 1103473177297993736) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522861) (lf 8781388844198808289288) (lf 3522861) (lf 3522861))) (node (node (lf 1812111373) (lf 136347495776267) (lf 1812111373) (lf 1812111373)) (node (lf 125908377215173) (lf 1116994970222854202) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500754985) (lf 1130512368053829652) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162463) (lf 6272631652368769122316) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4630618117) (lf 15033491496) (lf 8781397866791225835556) (lf 4630618117)) (node (lf 57727112224777) (lf 1035922479140667432) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 8412670170690432434248) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007253) (lf 137999850209318) (lf 2007253) (lf 2007253))) (node (node (lf 647199) (lf 1026922976333217803) (lf 882809985938522174) (lf 647199)) (node (lf 16040583343) (lf 954857684640104492) (lf 16040583343) (lf 16040583343)) (node (lf 14966907031) (lf 116556689129556) (lf 14966907031) (lf 14966907031)) (node (lf 3326217) (lf 1130525565817438282) (lf 3326217) (lf 3326217))) (node (node (lf 1252013892092182534) (lf 1035944469373550603) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1564735) (lf 126450682822708) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1103503963624030216) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 891813890416492552) (lf 3506491) (lf 3506491))) (node (node (lf 6375858207) (lf 83569997578264) (lf 6375858207) (lf 6375858207)) (node (lf 12027736542807803314182) (lf 9150539925943575281722) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941613) (lf 1130494776001740822) (lf 1941613) (lf 1941613)) (node (lf 3506539) (lf 8191237151226128269324) (lf 3506539) (lf 3506539)))) (node (node (node (lf 581639) (lf 918828891312324652) (lf 891813892429758502) (lf 581639)) (node (lf 837765199746654346) (lf 109955995140136) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449747535) (lf 9150611991234194735176) (lf 7449747535) (lf 7449747535)) (node (lf 1007707) (lf 1130507971886301232) (lf 1007707) (lf 1007707))) (node (node (lf 1695919) (lf 15033491520) (lf 108858631192646) (lf 1695919)) (node (lf 3959840803) (lf 7527172396562072010796) (lf 3959840803) (lf 3959840803)) (node (lf 104576584825608357357961290) (lf 1035953273654001764) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326231) (lf 138004682096744) (lf 3326231) (lf 3326231))) (node (node (lf 1677910025) (lf 1117012563684425818) (lf 1677910025) (lf 1677910025)) (node (lf 5570650179) (lf 1117004865827602484) (lf 5570650179) (lf 5570650179)) (node (lf 107598678076773038304280612) (lf 1130500272888872972) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162439) (lf 74773770665992) (lf 3162439) (lf 3162439))) (node (node (lf 3422904355) (lf 83571339853848) (lf 3422904355) (lf 3422904355)) (node (lf 57729796874311) (lf 1035930175990972474) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438324303) (lf 1130534358420930582) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539321) (lf 738671709728833556) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286731) (lf 83571943735320) (lf 81370840498196) (lf 286731)) (node (lf 55528894275589) (lf 1008922874964770840) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490503816) (lf 1035944469373550656) (lf 13490503816) (lf 13490503816)) (node (lf 974947) (lf 1130494776941264932) (lf 974947) (lf 974947))) (node (node (lf 900803498022609030) (lf 116557292929076) (lf 891806191687614506) (lf 900803498022609030)) (node (lf 103915728511117) (lf 1117004865827602472) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 1117015866581385292) (lf 6107603027) (lf 6107603027)) (node (lf 1810621) (lf 16845832296) (lf 1810621) (lf 1810621))) (node (node (lf 3422773267) (lf 1035937874518523976) (lf 3422773267) (lf 3422773267)) (node (lf 104465954128038) (lf 8412697176895033917484) (lf 104465954128038) (lf 104465954128038)) (node (lf 6241820749) (lf 137998776573974) (lf 6241820749) (lf 6241820749)) (node (lf 3408169) (lf 8191029983444245594120) (lf 3408169) (lf 3408169))) (node (node (lf 85232590957989897410068490) (lf 125353654567012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 125351439925300) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 1103472078591655956) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 8781316788803793485836) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 94567328481320) (lf 7231889373497756303386) (lf 1335435)) (node (lf 10847144907794593103878) (lf 1026904286380720152) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981896882577490058) (lf 125351439925312) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056371) (lf 1130534359360454692) (lf 2056371) (lf 2056371))) (node (node (lf 774698310208405636) (lf 136348770959412) (lf 108863999836230) (lf 774698310208405636)) (node (lf 4228243495) (lf 15033417768) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726246480931749908) (lf 1026943874570682452) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3252619) (lf 1130514570432561222) (lf 3252619) (lf 3252619))) (node (node (lf 5704687637) (lf 112159515033676) (lf 5704687637) (lf 5704687637)) (node (lf 103916399648923) (lf 900822184887795764) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101321435) (lf 1130500272620437512) (lf 15101321435) (lf 15101321435)) (node (lf 3309873) (lf 7010510420318724866056) (lf 3309873) (lf 3309873))) (node (node (lf 761869) (lf 136347898544139) (lf 761869) (lf 761869)) (node (lf 117111747289221) (lf 8412616119798322495546) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139051561) (lf 137998642053140) (lf 57731139051561) (lf 57731139051561)) (node (lf 3514795) (lf 738667311682322444) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 126452897726504) (lf 7453277329477995986980) (lf 10000343173)) (node (lf 1400875) (lf 15032811560) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 954873080621727816) (lf 121509793849485) (lf 121509793849485)) (node (lf 2039929) (lf 138001058709546) (lf 2039929) (lf 2039929))) (node (node (lf 1187975) (lf 102263910383674) (lf 104459510874174) (lf 1187975)) (node (lf 35737416605737) (lf 1035922479140732972) (lf 35737416605737) (lf 35737416605737)) (node (lf 14899789974) (lf 123159932911706) (lf 14899789974) (lf 14899789974)) (node (lf 3326221) (lf 138003608223824) (lf 3326221) (lf 3326221))) (node (node (lf 10268893331) (lf 1117009263874179083) (lf 10268893331) (lf 10268893331)) (node (lf 11732417495893935505438) (lf 918844280247222324) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181492323) (lf 1130534357481406472) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 101164197412872) (lf 3277119) (lf 3277119))) (node (node (lf 12819095703) (lf 8412490000317058220056) (lf 12819095703) (lf 12819095703)) (node (lf 13490512067) (lf 8486484160886587736122) (lf 13490512067) (lf 13490512067)) (node (lf 7315693645) (lf 138001058545686) (lf 7315693645) (lf 7315693645)) (node (lf 3342703) (lf 8781559983183671934988) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1630343) (lf 1026915279751708683) (lf 999900283486847014) (lf 1630343)) (node (lf 26941055131685) (lf 125351036977192) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 109959619362888) (lf 6375989319) (lf 6375989319)) (node (lf 1007725) (lf 1130525564072607792) (lf 1007725) (lf 1007725))) (node (node (lf 139277) (lf 125353654517824) (lf 111057654448202) (lf 139277)) (node (lf 1466515) (lf 9150485875051465343020) (lf 1466515) (lf 1466515)) (node (lf 104576584825607806998102042) (lf 126458870448230) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277083) (lf 828739306377019400) (lf 3277083) (lf 3277083))) (node (node (lf 5972893717) (lf 125359358771211) (lf 5972893717) (lf 5972893717)) (node (lf 14161584323) (lf 1026937269984591924) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 1130512367516958732) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 1071931485487693832) (lf 3293511) (lf 3293511))) (node (node (lf 15235063971) (lf 1008908581313396760) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 102263037968442) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503584176538181550126) (lf 1130496975293464602) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3391869) (lf 101165002588180) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548899) (lf 83572212269080) (lf 765694407004733462) (lf 548899)) (node (lf 125905692565637) (lf 9150539907251877609496) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 123159932780608) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007699) (lf 1103489671851704356) (lf 1007699) (lf 1007699))) (node (node (lf 352267) (lf 119856096297012) (lf 93465468403754) (lf 352267)) (node (lf 8707655931444491223180) (lf 1035944469373550632) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 9150611993433217990732) (lf 14295916691) (lf 14295916691)) (node (lf 69826438225983) (lf 134702925807678) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013707411) (lf 1117002667811340360) (lf 12013707411) (lf 12013707411)) (node (lf 104465551376534) (lf 123156845903916) (lf 104465551376534) (lf 104465551376534)) (node (lf 14832853205) (lf 1103458883646619656) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 7305604282303086018568) (lf 3244331) (lf 3244331))) (node (node (lf 837756402512576650) (lf 125352782102539) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111478853827) (lf 126452293746740) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071983720075411622) (lf 1130496974890811412) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3227993) (lf 6272586616372495335436) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597603) (lf 9328656424) (lf 891813891624452122) (lf 1597603)) (node (lf 26940786663461) (lf 83571340296216) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162635) (lf 136347898544192) (lf 59928820162635) (lf 59928820162635)) (node (lf 1126034062429536434) (lf 138001058676774) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 918828891447050372) (lf 900822189384204346) (lf 111063023288394) (lf 918828891447050372)) (node (lf 11879702695) (lf 125352782102568) (lf 11879702695) (lf 11879702695)) (node (lf 1098999269653364932) (lf 123159530422356) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3449251) (lf 138001997561926) (lf 3449251) (lf 3449251))) (node (node (lf 954846693886673028) (lf 112159515197516) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 102816351084699) (lf 1026922976333217844) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967070879) (lf 1103489669972656136) (lf 14967070879) (lf 14967070879)) (node (lf 3391797) (lf 828755799051681800) (lf 3391797) (lf 3391797))) (node (node (lf 253975) (lf 837753097467265048) (lf 253975) (lf 253975)) (node (lf 7822338331541218279556) (lf 8043699252721969889338) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930564976683) (lf 1130525562193559572) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457381) (lf 7453250294686092181516) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074117765) (lf 9329000488) (lf 999889283538681892) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 136347495333928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062962225558880396) (lf 981894678385999944) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693419988264583256) (lf 1130514568553513002) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302667) (lf 109955995140103) (lf 107758045757508) (lf 1302667)) (node (lf 11215908654132681310224) (lf 7527109346167288709164) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526426865689) (lf 1026940568922259546) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260687) (lf 134705073340504) (lf 3260687) (lf 3260687))) (node (node (lf 1253527) (lf 123159933182042) (lf 1253527) (lf 1253527)) (node (lf 12819325087) (lf 1117002666804314164) (lf 12819325087) (lf 12819325087)) (node (lf 15504007363) (lf 1130484879725854732) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 7305793433487435923464) (lf 3408193) (lf 3408193))) (node (node (lf 532511) (lf 900803493190074392) (lf 532511) (lf 532511)) (node (lf 15503777987) (lf 1026943872825851962) (lf 15503777987) (lf 15503777987)) (node (lf 1941709) (lf 1130512368188047382) (lf 1941709) (lf 1941709)) (node (lf 3424627) (lf 675621314945531924) (lf 3424627) (lf 3424627)))) (node (node (node (lf 79791760533807327459983364) (lf 94567328989228) (lf 909818391173873702) (lf 79791760533807327459983364)) (node (lf 11068532859376786292772) (lf 918844280247222312) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966972619) (lf 8412670172889455689804) (lf 14966972619) (lf 14966972619)) (node (lf 2056429) (lf 138001461477438) (lf 2056429) (lf 2056429))) (node (node (lf 3288473609) (lf 136348770959424) (lf 130849266401360) (lf 3288473609)) (node (lf 1387172460461703188) (lf 8412634126500250615852) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066907) (lf 15033417834) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522845) (lf 5534689829625983565832) (lf 3522845) (lf 3522845))) (node (node (lf 101715094462613) (lf 15033491562) (lf 101715094462613) (lf 101715094462613)) (node (lf 15235342531) (lf 116556688949300) (lf 15235342531) (lf 15235342531)) (node (lf 1099004218327990436) (lf 137998105182220) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244363) (lf 6124985642184786214924) (lf 3244363) (lf 3244363))) (node (node (lf 12013887651) (lf 837753102030815256) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745221) (lf 1026930672914726976) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960177) (lf 1130507970409906202) (lf 16040960177) (lf 16040960177)) (node (lf 3506557) (lf 7453367392674450538516) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 123155503964184) (lf 855766399552307222) (lf 1204357)) (node (lf 125355399856260) (lf 1026943870544150552) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385855918090) (lf 1117012562409111616) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 679987) (lf 1130514568150859812) (lf 679987) (lf 679987))) (node (node (lf 1400971) (lf 15033524276) (lf 96764003221552) (lf 1400971)) (node (lf 1433647) (lf 123159932780584) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 1117004865827848268) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544365527102) (lf 1130534361105285182) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013756563) (lf 109960491941960) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115739) (lf 1026915280154820652) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832804045) (lf 1103466580228128776) (lf 14832804045) (lf 14832804045)) (node (lf 3391789) (lf 6493992579054663139336) (lf 3391789) (lf 3391789))) (node (node (lf 8043618172539877081226) (lf 1117019160754192486) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377182403) (lf 918836583665762362) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 1103486372243030036) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 7453178237092054122508) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 116557292929064) (lf 84669375381530) (lf 1409359877)) (node (lf 57727649128487) (lf 918828887084204072) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 918844282260521032) (lf 44535388872717) (lf 44535388872717)) (node (lf 958549) (lf 137999850012710) (lf 958549) (lf 958549))) (node (node (lf 647185) (lf 981886982677020730) (lf 130854232637528) (lf 647185)) (node (lf 12819226795) (lf 136347495776296) (lf 12819226795) (lf 12819226795)) (node (lf 1098999269653250196) (lf 1026937271729553492) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3211529) (lf 1130534361642156102) (lf 3211529) (lf 3211529))) (node (node (lf 116558434312324) (lf 123159530528852) (lf 116558434312324) (lf 116558434312324)) (node (lf 9224218816401005428890) (lf 116553870213172) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140752589668572) (lf 134699301863432) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522869) (lf 828759097586614280) (lf 3522869) (lf 3522869))) (node (node (lf 4228112411) (lf 981868287690604568) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167501956) (lf 9150503897146556252218) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 109412288176133265261609002) (lf 1130488178931875862) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359083) (lf 909828289194442764) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221798021) (lf 9329164328) (lf 828759099599880230) (lf 13221798021)) (node (lf 102816082665643) (lf 1035930175722176552) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 1117015866312949832) (lf 1695823) (lf 1695823)) (node (lf 16712106168) (lf 1130525563669954602) (lf 16712106168) (lf 16712106168))) (node (node (lf 1433735) (lf 112159514787904) (lf 909835983359918150) (lf 1433735)) (node (lf 1466419) (lf 123156845559852) (lf 1466419) (lf 1466419)) (node (lf 1549304248486395928) (lf 1035947769519194202) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3211543) (lf 138004682096728) (lf 3211543) (lf 3211543))) (node (node (lf 1253401) (lf 1035947770391609434) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 123158993141812) (lf 1597507) (lf 1597507)) (node (lf 59930430971941) (lf 1130488178260787212) (lf 59930430971941) (lf 59930430971941)) (node (lf 3547567) (lf 891787498379329544) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 1026904284635496472) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 123157785591866) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906480301) (lf 134700241453078) (lf 15906480301) (lf 15906480301)) (node (lf 3424633) (lf 7305604288900155785236) (lf 3424633) (lf 3424633)))) (node (node (node (lf 84122371432581) (lf 102258474123275) (lf 7453277332776530870314) (lf 84122371432581)) (node (lf 97318390292645) (lf 1035937872303685672) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 1008926176989364300) (lf 16040845519) (lf 16040845519)) (node (lf 2105581) (lf 134703731900490) (lf 2105581) (lf 2105581))) (node (node (lf 5436219409) (lf 981894679258415176) (lf 5436219409) (lf 5436219409)) (node (lf 12416606359) (lf 8043735273822407524396) (lf 12416606359) (lf 12416606359)) (node (lf 9224371956933029675162) (lf 1035953267077333092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178789) (lf 666607517547266056) (lf 3178789) (lf 3178789))) (node (node (lf 84122707067016) (lf 136354475335800) (lf 84122707067016) (lf 84122707067016)) (node (lf 1613893) (lf 1117012562409111604) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 134699570495500) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178833) (lf 7010429357724455305228) (lf 3178833) (lf 3178833))) (node (node (lf 29139809902627) (lf 7822320290746845429784) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933703852041) (lf 954875276826345536) (lf 48933703852041) (lf 48933703852041)) (node (lf 15973843120) (lf 1130514567479771162) (lf 15973843120) (lf 15973843120)) (node (lf 3408255) (lf 882786897804951572) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 286725) (lf 102263909990407) (lf 909808495569223700) (lf 286725)) (node (lf 55528894308389) (lf 900803496814116888) (lf 55528894308389) (lf 55528894308389)) (node (lf 110514207752328) (lf 981901273039798336) (lf 110514207752328) (lf 110514207752328)) (node (lf 958547) (lf 137999044902938) (lf 958547) (lf 958547))) (node (node (lf 7379382255801213173892) (lf 109960491499572) (lf 855777393057972266) (lf 7379382255801213173892)) (node (lf 103915460059277) (lf 123158993141800) (lf 103915460059277) (lf 103915460059277)) (node (lf 1513254010252492816) (lf 1026943874033811532) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007229) (lf 12349038680) (lf 2007229) (lf 2007229))) (node (node (lf 1204243) (lf 1026930675263766600) (lf 1204243) (lf 1204243)) (node (lf 12819259543) (lf 9150539918246993887276) (lf 12819259543) (lf 12819259543)) (node (lf 6241869909) (lf 126452293779558) (lf 6241869909) (lf 6241869909)) (node (lf 3260711) (lf 7305586267904576503816) (lf 3260711) (lf 3260711))) (node (node (lf 6107160603) (lf 15033524350) (lf 6107160603) (lf 6107160603)) (node (lf 46734412161093) (lf 136354475212852) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 1130485979774369812) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 666609716570521612) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335431) (lf 83571944439832) (lf 828753601236353050) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 8486529178191163850776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043708269824413548682) (lf 136354475212864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007219) (lf 1130525563267301412) (lf 2007219) (lf 2007219))) (node (node (lf 112709673787525) (lf 7113965579) (lf 107764488208452) (lf 112709673787525)) (node (lf 3154468903) (lf 126458870415400) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 981901274113589332) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 1130525565414785092) (lf 3187075) (lf 3187075))) (node (node (lf 3556974613) (lf 1026932874555457612) (lf 3556974613) (lf 3556974613)) (node (lf 11585104751532957843482) (lf 1116987273641803820) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1576312102422429726) (lf 1130494775062216712) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3178801) (lf 6272640657369000624136) (lf 3178801) (lf 3178801))) (node (node (lf 6241345549) (lf 136348770959466) (lf 6241345549) (lf 6241345549)) (node (lf 117111478853765) (lf 7527172404258653405242) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273269289) (lf 1103492969312894996) (lf 57731273269289) (lf 57731273269289)) (node (lf 3244383) (lf 7010501415318493364236) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630683653) (lf 15033524264) (lf 6494019616045590200356) (lf 4630683653)) (node (lf 57727649128457) (lf 1116987273641295912) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939107644646129676) (lf 8486457146985404858440) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523817079) (lf 1130534359494672422) (lf 8523817079) (lf 8523817079))) (node (node (lf 647215) (lf 1026922978950807610) (lf 882809986475393086) (lf 647215)) (node (lf 1450033) (lf 981879282806980652) (lf 1450033) (lf 1450033)) (node (lf 14899888326) (lf 1117009264277127252) (lf 14899888326) (lf 14899888326)) (node (lf 3178765) (lf 138002266128458) (lf 3178765) (lf 3178765))) (node (node (lf 1252017190694215686) (lf 1035944471856726100) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 69823350956091) (lf 7114063924) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 1130525561388253192) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 909828288926007304) (lf 3522875) (lf 3522875))) (node (node (lf 10671579287) (lf 1116976278524985368) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106405347334) (lf 954865384040333370) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315742821) (lf 1103475377260806166) (lf 7315742821) (lf 7315742821)) (node (lf 3539307) (lf 882782499758440460) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1122439) (lf 954857684640038923) (lf 909828290939273254) (lf 1122439)) (node (lf 837764100167843978) (lf 116553870213160) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 1026930674659786824) (lf 5302214727) (lf 5302214727)) (node (lf 1007675) (lf 1130512369932877872) (lf 1007675) (lf 1007675))) (node (node (lf 7600842271574581133446) (lf 15032909835) (lf 1071965570348154950) (lf 7600842271574581133446)) (node (lf 11289668610479358230546) (lf 1008916279237083180) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 104576584825608357357961242) (lf 125359358820452) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490073) (lf 5460866824533992112136) (lf 3490073) (lf 3490073))) (node (node (lf 5972893719) (lf 119855828156506) (lf 5972893719) (lf 5972893719)) (node (lf 6644392003) (lf 112158642372660) (lf 6644392003) (lf 6644392003)) (node (lf 107598678058756990325784612) (lf 134702523580428) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211591) (lf 999873890375893000) (lf 3211591) (lf 3211591))) (node (node (lf 11208532131) (lf 7527109335172172431384) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 9150620990736868098106) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324271) (lf 1103472078994309146) (lf 69826438324271) (lf 69826438324271)) (node (lf 3187075) (lf 828753600833699860) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 83565568262155) (lf 999880488116797460) (lf 548875)) (node (lf 88253503491431971867082756) (lf 8412670144302153367576) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490487432) (lf 116555346772032) (lf 13490487432) (lf 13490487432)) (node (lf 974931) (lf 1130496975964553252) (lf 974931) (lf 974931))) (node (node (lf 1138699) (lf 116553870114827) (lf 909820588586516522) (lf 1138699)) (node (lf 130304007577741) (lf 981901273039798312) (lf 130304007577741) (lf 130304007577741)) (node (lf 1745107) (lf 123158993551436) (lf 1745107) (lf 1745107)) (node (lf 9445858999802391134396) (lf 1130512370872401982) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 5570256915) (lf 1035937874786959432) (lf 5570256915) (lf 5570256915)) (node (lf 104465954128022) (lf 981879285223211052) (lf 104465954128022) (lf 104465954128022)) (node (lf 761941) (lf 138001460928574) (lf 761941) (lf 761941)) (node (lf 3457321) (lf 6051225685288554807304) (lf 3457321) (lf 3457321))) (node (node (lf 120407194820755) (lf 1117018059967332359) (lf 120407194820755) (lf 120407194820755)) (node (lf 97926090784102505085681668) (lf 1117018059967332404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 1103473178103300116) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 675616916899020812) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597579) (lf 9328558120) (lf 7305676349792728727578) (lf 1597579)) (node (lf 15503515811) (lf 9150620972045170425880) (lf 15503515811) (lf 15503515811)) (node (lf 981897982089117834) (lf 1117018059967332416) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 1130496976098770982) (lf 1859795) (lf 1859795))) (node (node (lf 918813498284261508) (lf 8456142855) (lf 108864000032838) (lf 918813498284261508)) (node (lf 7449468967) (lf 1035953265466703912) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400518164) (lf 1035951073825439828) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3260675) (lf 134703462613062) (lf 3260675) (lf 3260675))) (node (node (lf 117108257235091) (lf 1117004865827602439) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916399583387) (lf 954865381221548084) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321423) (lf 134702523547656) (lf 15101321423) (lf 15101321423)) (node (lf 3326257) (lf 8191102041038283653128) (lf 3326257) (lf 3326257))) (node (node (lf 1279072873453092876) (lf 136348771008632) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 125907840311429) (lf 900822187169611834) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500509225) (lf 134700107235348) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375461) (lf 828753600296828940) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074084997) (lf 126453166161960) (lf 792723701350400036) (lf 11074084997)) (node (lf 58826892337187) (lf 125351036878888) (lf 58826892337187) (lf 58826892337187)) (node (lf 121509793800333) (lf 1008926176720928840) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528440295513) (lf 1130507971483648042) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1302673) (lf 1116994970222805003) (lf 104460584681534) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 94565113954348) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122059885166742) (lf 1117015867520909402) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162383) (lf 16442523728) (lf 3162383) (lf 3162383))) (node (node (lf 10268893331) (lf 1117009265149542484) (lf 10268893331) (lf 10268893331)) (node (lf 11732696719620923834398) (lf 954873077803057204) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15504023779) (lf 666609718516678668) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 7231979435594699227144) (lf 3309887) (lf 3309887))) (node (node (lf 14966579351) (lf 9150359763266782461976) (lf 14966579351) (lf 14966579351)) (node (lf 13893181639) (lf 981886980462428218) (lf 13893181639) (lf 13893181639)) (node (lf 7315693613) (lf 1130507970141470742) (lf 7315693613) (lf 7315693613)) (node (lf 3482023) (lf 76972793987084) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 1026915282369413164) (lf 101166210678822) (lf 1122313)) (node (lf 26941055131661) (lf 126450682822696) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1117002667207360584) (lf 7449731143) (lf 7449731143)) (node (lf 893021) (lf 138000521297968) (lf 893021) (lf 893021))) (node (node (lf 3288473613) (lf 126453166161984) (lf 1071967769371410506) (lf 3288473613)) (node (lf 12550824099) (lf 7822338316140471222316) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350227) (lf 1117019166458445926) (lf 122610379350227) (lf 122610379350227)) (node (lf 3375389) (lf 7010393326728413020168) (lf 3375389) (lf 3375389))) (node (node (lf 5972893705) (lf 125359359090788) (lf 5972893705) (lf 5972893705)) (node (lf 15235326147) (lf 1035944469373550644) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 1103492968776024076) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342663) (lf 5534689831825006821388) (lf 3342663) (lf 3342663))) (node (node (lf 11476983971) (lf 8412553050711841521688) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 1116994970625966138) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911055) (lf 1130500273828397082) (lf 16040911055) (lf 16040911055)) (node (lf 3416479) (lf 101165002719252) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83567178874887) (lf 792716004769005590) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 954846692342661144) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979607107) (lf 1026940568519524416) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007667) (lf 1103490771363348516) (lf 1007667) (lf 1007667))) (node (node (lf 614411) (lf 15032811527) (lf 101166881636400) (lf 614411)) (node (lf 8707709976289488486540) (lf 116555346772008) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1794259) (lf 1026932873683042380) (lf 1794259) (lf 1794259)) (node (lf 14093884496544902529118) (lf 138001460691006) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161191059) (lf 1117002668079775816) (lf 14161191059) (lf 14161191059)) (node (lf 16711622809) (lf 1117015864433901612) (lf 16711622809) (lf 16711622809)) (node (lf 14832853197) (lf 1130480481410842632) (lf 14832853197) (lf 14832853197)) (node (lf 3260715) (lf 693629115311538184) (lf 3260715) (lf 3260715))) (node (node (lf 981871590588432522) (lf 125353654730852) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907571876035) (lf 136347495776308) (lf 125907571876035) (lf 125907571876035)) (node (lf 127008761233574) (lf 1103478675661520916) (lf 127008761233574) (lf 127008761233574)) (node (lf 3277145) (lf 828747003226963980) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7158066364012550996100) (lf 109960223064104) (lf 101165405372442) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1116976278928293912) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 8043699260418551283784) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007157) (lf 1130507971215212582) (lf 2007157) (lf 2007157))) (node (node (lf 139275) (lf 918836587893719098) (lf 12348883024) (lf 139275)) (node (lf 12819243183) (lf 126450951569448) (lf 12819243183) (lf 12819243183)) (node (lf 1098999269653364884) (lf 8486529211176512684116) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3514795) (lf 1130525565549002822) (lf 3514795) (lf 3514795))) (node (node (lf 116558434312338) (lf 981901276328181844) (lf 116558434312338) (lf 116558434312338)) (node (lf 9224227824150620029098) (lf 102261695397940) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008928926708908190) (lf 1103490769484300296) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424565) (lf 7305676339897124077576) (lf 3424565) (lf 3424565))) (node (node (lf 516127) (lf 900803493189976088) (lf 516127) (lf 516127)) (node (lf 8412634141899923931268) (lf 1008918479199895610) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076604459) (lf 134700107366420) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539301) (lf 7453277316283856453644) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221601413) (lf 136347495235595) (lf 1071946878650351652) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 900822184887795752) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062970472097464460) (lf 1026943873765376072) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1693419988130267224) (lf 138000118448170) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1433739) (lf 109960223064128) (lf 1071964470836330564) (lf 1433739)) (node (lf 11879702701) (lf 837764095804915756) (lf 11879702701) (lf 11879702701)) (node (lf 66526426767385) (lf 9150612001129799385178) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293455) (lf 138003608223832) (lf 3293455) (lf 3293455))) (node (node (lf 10671546515) (lf 1026940568519524363) (lf 10671546515) (lf 10671546515)) (node (lf 105015844126878) (lf 109959619084340) (lf 105015844126878) (lf 105015844126878)) (node (lf 15504007331) (lf 1103464381473275916) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 7453367386077380771848) (lf 3440961) (lf 3440961))) (node (node (lf 532505) (lf 954846689523826712) (lf 532505) (lf 532505)) (node (lf 15503843527) (lf 1035951072080609338) (lf 15503843527) (lf 15503843527)) (node (lf 1941677) (lf 1130514567211335702) (lf 1941677) (lf 1941677)) (node (lf 3252619) (lf 6125012668180596998164) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605864921497911300) (lf 1116987273641295883) (lf 8781559997477323096102) (lf 79791760605864921497911300)) (node (lf 11068532859376786292748) (lf 954873077803057192) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040714443) (lf 954875278302806092) (lf 16040714443) (lf 16040714443)) (node (lf 2056413) (lf 134703329247300) (lf 2056413) (lf 2056413))) (node (node (lf 5435957257) (lf 8456241163) (lf 5435957257) (lf 5435957257)) (node (lf 11363716796102272647188) (lf 8486421102795223040044) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245001371) (lf 136354475262072) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 6124985639985762959368) (lf 3178785) (lf 3178785))) (node (node (lf 101715094462601) (lf 15033253899) (lf 101715094462601) (lf 101715094462601)) (node (lf 14161633475) (lf 123159932780596) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 134699570364428) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391821) (lf 6272559594774731063308) (lf 3391821) (lf 3391821))) (node (node (lf 15235113123) (lf 123155503382552) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 1035937872303685696) (lf 48933166948361) (lf 48933166948361)) (node (lf 17248936113) (lf 1103489671180615706) (lf 17248936113) (lf 17248936113)) (node (lf 3539325) (lf 882786896194338836) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335429) (lf 123155503996952) (lf 891795196571336726) (lf 1335429)) (node (lf 1026915284114751620) (lf 1035951069798907928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 119855223881792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 111830139851395718072385586) (lf 134701180911652) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1663115) (lf 125351036878859) (lf 96764003287088) (lf 1663115)) (node (lf 3288719403) (lf 119853881704488) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 112158642618444) (lf 14698569875) (lf 14698569875)) (node (lf 2105593) (lf 1130512371275055172) (lf 2105593) (lf 2105593))) (node (node (lf 14161240211) (lf 954875280517398604) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 9150611975841031946284) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008927827197329612) (lf 1130488177992351752) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3440941) (lf 828752500516749320) (lf 3440941) (lf 3440941))) (node (node (lf 221205) (lf 126452293746699) (lf 221205) (lf 221205)) (node (lf 117111747322053) (lf 954865381221597242) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273498697) (lf 1130507970007253012) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473755) (lf 693631313797922828) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 116557561364520) (lf 6494001601647080685604) (lf 2483101701)) (node (lf 57727112241161) (lf 954857684640038952) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132727140365) (lf 9150503904843137646664) (lf 51132727140365) (lf 51132727140365)) (node (lf 958517) (lf 134701315194918) (lf 958517) (lf 958517))) (node (node (lf 385035) (lf 123157785665594) (lf 122058139566174) (lf 385035)) (node (lf 16040452267) (lf 8456585256) (lf 16040452267) (lf 16040452267)) (node (lf 14967005383) (lf 9150621005030519259220) (lf 14967005383) (lf 14967005383)) (node (lf 3227913) (lf 134703731048522) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 1026937272333533268) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 119852807749684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140752589668572) (lf 137997836746760) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359035) (lf 7305703361494888349704) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 123155503185944) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 8043735281518988918842) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261412394) (lf 1103472078725873686) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391851) (lf 101164465651724) (lf 3391851) (lf 3391851)))) (node (node (node (lf 73735) (lf 94562295316491) (lf 792724800862027814) (lf 73735)) (node (lf 102815948431523) (lf 102261695397928) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 123158725115976) (lf 5436465227) (lf 5436465227)) (node (lf 2056315) (lf 134701583761450) (lf 2056315) (lf 2056315))) (node (node (lf 1695879) (lf 116553870213131) (lf 8781560015069509140550) (lf 1695879)) (node (lf 3959857203) (lf 1026915279751872556) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 1117012562409242714) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 138003608305758) (lf 3227927) (lf 3227927))) (node (node (lf 1677910037) (lf 119853881704459) (lf 1677910037) (lf 1677910037)) (node (lf 4765294659) (lf 1026932871938015284) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1103472078054785036) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 891787498916200456) (lf 3178821) (lf 3178821))) (node (node (lf 2617548835) (lf 1035911484024455192) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 8486529196882861523002) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 1130525562327777302) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 7453178241490100633620) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110510650499205) (lf 102263909990452) (lf 891813892698193962) (lf 110510650499205)) (node (lf 103915728511147) (lf 109958276907048) (lf 103915728511147) (lf 103915728511147)) (node (lf 1071978770998051014) (lf 8412697194487219961932) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105565) (lf 138002266783818) (lf 2105565) (lf 2105565))) (node (node (lf 9731940489) (lf 123158724673543) (lf 9731940489) (lf 9731940489)) (node (lf 12819308711) (lf 1008922876306948140) (lf 12819308711) (lf 12819308711)) (node (lf 9224371956933029609626) (lf 1117018059967381604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195173) (lf 5682272789415183171592) (lf 3195173) (lf 3195173))) (node (node (lf 101165338640532) (lf 136354475212811) (lf 101165338640532) (lf 101165338640532)) (node (lf 46734143692867) (lf 119855223881780) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029942616103) (lf 137998105378828) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211601) (lf 7231790286609372577804) (lf 3211601) (lf 3211601))) (node (node (lf 55528088969251) (lf 1008916277894905880) (lf 55528088969251) (lf 55528088969251)) (node (lf 57729796874249) (lf 981896874993221696) (lf 57729796874249) (lf 57729796874249)) (node (lf 140753462198448) (lf 137999044706330) (lf 140753462198448) (lf 140753462198448)) (node (lf 3441023) (lf 8781532965983954173972) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 548869) (lf 125353386082315) (lf 81369766690836) (lf 548869)) (node (lf 55528894341157) (lf 8412634115505134338072) (lf 55528894341157) (lf 55528894341157)) (node (lf 110514207752328) (lf 123159530078272) (lf 110514207752328) (lf 110514207752328)) (node (lf 958515) (lf 1130534358689366042) (lf 958515) (lf 958515))) (node (node (lf 900799099506311300) (lf 112155286732811) (lf 8781505956480817807402) (lf 900799099506311300)) (node (lf 103915728511141) (lf 1026932871938015272) (lf 103915728511141) (lf 103915728511141)) (node (lf 1513254010118275088) (lf 1035951073288568908) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1941725) (lf 16845832280) (lf 1941725) (lf 1941725))) (node (node (lf 1543675923) (lf 1026930672914726923) (lf 1543675923) (lf 1543675923)) (node (lf 12013854871) (lf 954857687458938924) (lf 12013854871) (lf 12013854871)) (node (lf 6241869901) (lf 1117019159881777254) (lf 6241869901) (lf 6241869901)) (node (lf 3309863) (lf 7453160220494521352200) (lf 3309863) (lf 3309863))) (node (node (lf 6107127827) (lf 1035953267949748324) (lf 6107127827) (lf 6107127827)) (node (lf 55530505183301) (lf 15033417780) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 1103466581033435156) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375445) (lf 8191020978444014092300) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597575) (lf 83571339624459) (lf 6494019610548032061466) (lf 1597575)) (node (lf 10847144904496058220550) (lf 1026904285038542872) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 927853687049044106) (lf 15033417792) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056419) (lf 134701181108260) (lf 2056419) (lf 2056419))) (node (node (lf 112711552868493) (lf 9329000500) (lf 107764488273988) (lf 112711552868493)) (node (lf 4228243499) (lf 15033253928) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632900) (lf 9150566961834990714964) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3195139) (lf 134703328591940) (lf 3195139) (lf 3195139))) (node (node (lf 5704458261) (lf 1035940073810214988) (lf 5704458261) (lf 5704458261)) (node (lf 11585104749883086422042) (lf 94566456573996) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1576329145188204574) (lf 1103475376321282056) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3211569) (lf 6494001586253917896712) (lf 3211569) (lf 3211569))) (node (node (lf 172045) (lf 8456585227) (lf 172045) (lf 172045)) (node (lf 125907571875973) (lf 8043681238323460374586) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500738633) (lf 1130514567077117972) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277151) (lf 7453223273088327909388) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630814725) (lf 125351036780555) (lf 7453250307880231714852) (lf 4630814725)) (node (lf 10920688686960707141640) (lf 109955995041832) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 121509793849541) (lf 954873079279550536) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147495) (lf 1130500274902138922) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 1035930178205564986) (lf 891817185730150462) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 123156845461548) (lf 35737416622125) (lf 35737416622125)) (node (lf 14899888278) (lf 1026943874973335642) (lf 14899888278) (lf 14899888278)) (node (lf 3195149) (lf 1130534361910591562) (lf 3195149) (lf 3195149))) (node (node (lf 1252017190627065862) (lf 116555346771979) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 69823350956079) (lf 136347495432244) (lf 69823350956079) (lf 69823350956079)) (node (lf 7181475939) (lf 134699302060040) (lf 7181475939) (lf 7181475939)) (node (lf 3162431) (lf 101164197216264) (lf 3162431) (lf 3162431))) (node (node (lf 12819095707) (lf 83571339755544) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106338197510) (lf 1008926175781404730) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742797) (lf 1130496975025029142) (lf 7315742797) (lf 7315742797)) (node (lf 3285391) (lf 891789699013197836) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 981879282806915083) (lf 101166210482214) (lf 1237127)) (node (lf 837765199679471754) (lf 119852807749672) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 9150620998433449492552) (lf 6375989323) (lf 6375989323)) (node (lf 2056411) (lf 1130514568956166192) (lf 2056411) (lf 2056411))) (node (node (lf 1187857) (lf 15033524288) (lf 111057654382666) (lf 1187857)) (node (lf 1532083) (lf 8412616112101741101100) (lf 1532083) (lf 1532083)) (node (lf 104576584825608357357895706) (lf 1117018066946818148) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195163) (lf 5534653800828964536328) (lf 3195163) (lf 3195163))) (node (node (lf 48929945346057) (lf 119856096591962) (lf 48929945346057) (lf 48929945346057)) (node (lf 13356277955) (lf 981901273039798324) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 1130507969470382092) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 74773770731528) (lf 3227975) (lf 3227975))) (node (node (lf 11476967587) (lf 7822257240352062128152) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745223) (lf 1035930177333149754) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438291503) (lf 1130493676758532122) (lf 69826438291503) (lf 69826438291503)) (node (lf 3219847) (lf 792714905257377812) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 83566373568519) (lf 693636812966674454) (lf 286739)) (node (lf 88255274378863047984037892) (lf 8486457120597125791768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 1117009263874179136) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 1130500274499485732) (lf 974899) (lf 974899))) (node (node (lf 106507) (lf 116557561364532) (lf 8191264189316566958122) (lf 106507)) (node (lf 6936768500368374268044) (lf 123159530078248) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698586323) (lf 8486529206778466173004) (lf 14698586323) (lf 14698586323)) (node (lf 69826975227999) (lf 1130514569895690302) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10134659219) (lf 109960223342664) (lf 10134659219) (lf 10134659219)) (node (lf 101167016493206) (lf 1026943871886327852) (lf 101167016493206) (lf 101167016493206)) (node (lf 761933) (lf 138001997799494) (lf 761933) (lf 761933)) (node (lf 3162411) (lf 6125012661583527231496) (lf 3162411) (lf 3162411))) (node (node (lf 120409073901723) (lf 1117018059967332363) (lf 120409073901723) (lf 120409073901723)) (node (lf 97926681079912863791333380) (lf 125352782102580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130857387704518) (lf 1130494775867523092) (lf 130857387704518) (lf 130857387704518)) (node (lf 3539285) (lf 6051225687487578062860) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335443) (lf 102263909990440) (lf 765696604417376282) (lf 1335443)) (node (lf 15503581351) (lf 1035911485635477528) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 1117019159478976576) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 1130500274633703462) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 9329164340) (lf 1071965575314260038) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 125351439925288) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 123159530258516) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 138001997496390) (lf 3318163) (lf 3318163))) (node (node (lf 117108257235077) (lf 1117004865827602443) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911276715) (lf 981886979388424244) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321375) (lf 138001058430984) (lf 15101321375) (lf 15101321375)) (node (lf 3277107) (lf 747672311913824264) (lf 3277107) (lf 3277107))) (node (node (lf 1302559) (lf 774702701744554008) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 9150485882748046737466) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282196222757233557544) (lf 137998642118676) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3391845) (lf 7453232280287582666764) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221568645) (lf 7113867271) (lf 101166076461092) (lf 13221568645)) (node (lf 58827831877675) (lf 126450682724392) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062970472097464516) (lf 8412697192288196706376) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13872496543863466164312) (lf 1130511270018580522) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1433745) (lf 1116994971498381370) (lf 891820483728162884) (lf 1433745)) (node (lf 11215841098488869093392) (lf 1116987273641361452) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426865737) (lf 123159933075546) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 16845176912) (lf 3211535) (lf 3211535))) (node (node (lf 10671562903) (lf 116556688949259) (lf 10671562903) (lf 10671562903)) (node (lf 11732696719070832476190) (lf 123158724673588) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15369789635) (lf 1103463281961631756) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 7305766411889671651336) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 837753097467363352) (lf 14966841503) (lf 14966841503)) (node (lf 127007486189767) (lf 9150566947541339553850) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315497005) (lf 1103489670912180246) (lf 7315497005) (lf 7315497005)) (node (lf 3359091) (lf 999876090070286348) (lf 3359091) (lf 3359091)))) (node (node (node (lf 40134926082057) (lf 1035922481624170540) (lf 1071957877524906022) (lf 40134926082057)) (node (lf 24741897609229) (lf 7114063912) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 8043735291414593568844) (lf 7449862223) (lf 7449862223)) (node (lf 1711434936395595868) (lf 1130534360165761072) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 5435957261) (lf 7114063883) (lf 122052099637328) (lf 5435957261)) (node (lf 12550824083) (lf 8043699245025388494892) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350171) (lf 126458870612070) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391773) (lf 7305541231908302716936) (lf 3391773) (lf 3391773))) (node (node (lf 10330573011789929414664) (lf 126458870685798) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13624729795) (lf 116555346772020) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260036) (lf 1130514566540247052) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162443) (lf 5682263784414951669772) (lf 3162443) (lf 3162443))) (node (node (lf 12013854883) (lf 837753100688637976) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874309) (lf 954873077803057216) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911023) (lf 134702523695130) (lf 16040911023) (lf 16040911023)) (node (lf 3441021) (lf 7231979442191768993812) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1106053) (lf 954846692946640920) (lf 101165136805910) (lf 1106053)) (node (lf 125355869642914) (lf 9150566928849641881624) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 1035947767908483136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 1130512369127571492) (lf 811091) (lf 811091))) (node (node (lf 1155211) (lf 15033491508) (lf 101166881767472) (lf 1155211)) (node (lf 8707709974640019669132) (lf 1117009263874179112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728707) (lf 9150621000632472748108) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529086) (lf 1130525565012131902) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403111059) (lf 109960223506504) (lf 10403111059) (lf 10403111059)) (node (lf 16644513944) (lf 123156846067756) (lf 16644513944) (lf 16644513944)) (node (lf 15101305045) (lf 1103463281693196296) (lf 15101305045) (lf 15101305045)) (node (lf 3326251) (lf 6125057697579801018376) (lf 3326251) (lf 3326251))) (node (node (lf 981886983952621706) (lf 126453166194790) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 117111747289283) (lf 8456585268) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857387475110) (lf 134702523645972) (lf 130857387475110) (lf 130857387475110)) (node (lf 3342681) (lf 7231817308207136849932) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1089541) (lf 109960491499560) (lf 7453340374375221149722) (lf 1089541)) (node (lf 57727112241189) (lf 94561490010152) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 1008918480139419720) (lf 42336231399437) (lf 42336231399437)) (node (lf 991349) (lf 1130512369261789222) (lf 991349) (lf 991349))) (node (node (lf 253969) (lf 954865381221548039) (lf 122058139484248) (lf 253969)) (node (lf 16040468655) (lf 1117019159478976552) (lf 16040468655) (lf 16040468655)) (node (lf 1098995421161226388) (lf 1026937270387376212) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3383707) (lf 134703462809670) (lf 3383707) (lf 3383707))) (node (node (lf 954846693886673028) (lf 123159530496084) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029082) (lf 1116994970222805044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668572) (lf 1130512367248523272) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473717) (lf 7453250292487068925960) (lf 3473717) (lf 3473717))) (node (node (lf 778271) (lf 918817891967893528) (lf 778271) (lf 778271)) (node (lf 8412670170696942895236) (lf 8412634134196832010298) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 58830516477995) (lf 1103512760522489876) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457383) (lf 882806691430170636) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074183301) (lf 136348770959400) (lf 1071946878650482724) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 123157785034792) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 1035951073020133448) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17181909236) (lf 134701583630378) (lf 17181909236) (lf 17181909236))) (node (node (lf 1695883) (lf 109960491499584) (lf 999906875724726340) (lf 1695883)) (node (lf 11879686289) (lf 900814488306450476) (lf 11879686289) (lf 11879686289)) (node (lf 1549304248486494280) (lf 1026940570264436826) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3326223) (lf 16442523736) (lf 3326223) (lf 3326223))) (node (node (lf 1237139) (lf 1026940571136852058) (lf 1237139) (lf 1237139)) (node (lf 4362592305) (lf 954875276826345524) (lf 4362592305) (lf 4362592305)) (node (lf 1035953273856082082) (lf 1130485979237498892) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473729) (lf 882780299124572168) (lf 3473729) (lf 3473729))) (node (node (lf 532497) (lf 981868287690702872) (lf 532497) (lf 532497)) (node (lf 8486430125394151096454) (lf 123157785428026) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676941) (lf 134700241387542) (lf 15906676941) (lf 15906676941)) (node (lf 3375481) (lf 6272586620770541846548) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79791760605869319544422404) (lf 1116987274916986924) (lf 91266445148198) (lf 79791760605869319544422404)) (node (lf 11068532857727317475340) (lf 123158724673576) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972615) (lf 9150539935839179931724) (lf 14966972615) (lf 14966972615)) (node (lf 2056381) (lf 134703463465030) (lf 2056381) (lf 2056381))) (node (node (lf 401425) (lf 918844284475113544) (lf 401425) (lf 401425)) (node (lf 1387172460461588500) (lf 918828889097732140) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 120410684874907) (lf 1035953265735155812) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 7305577260705321746440) (lf 3244321) (lf 3244321))) (node (node (lf 101715094446217) (lf 15033524330) (lf 101715094446217) (lf 101715094446217)) (node (lf 15235375299) (lf 1026940568519524404) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820014244) (lf 1103503963892465676) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3457357) (lf 6493920523659648335884) (lf 3457357) (lf 3457357))) (node (node (lf 8338730055520019054755) (lf 83569997774872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259970569) (lf 109958276907072) (lf 57729259970569) (lf 57729259970569)) (node (lf 17181819116) (lf 1130511268944838682) (lf 17181819116) (lf 17181819116)) (node (lf 3359103) (lf 882786896731209748) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 1035911486239457304) (lf 82470352060438) (lf 1597573)) (node (lf 125355869642884) (lf 123155503726616) (lf 125355869642884) (lf 125355869642884)) (node (lf 113813212455107) (lf 125359358771264) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056437) (lf 137999715794980) (lf 2056437) (lf 2056437))) (node (node (lf 1155085) (lf 125353654517812) (lf 104465953521726) (lf 1155085)) (node (lf 3288719399) (lf 1117012562409111592) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 1117004866230616140) (lf 1744981) (lf 1744981)) (node (lf 17249018081) (lf 134703328395332) (lf 17249018081) (lf 17249018081))) (node (node (lf 7748434236364146507923) (lf 981896878281670732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 1026915281496997932) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 1103472077786349576) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 7010501413119470108680) (lf 3457325) (lf 3457325))) (node (node (lf 221197) (lf 126453166358630) (lf 221197) (lf 221197)) (node (lf 125907840344261) (lf 981886979388473402) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498665) (lf 1103489670777962516) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490139) (lf 693631314334793740) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 119856096297000) (lf 828753601907441700) (lf 4630585349)) (node (lf 26940786647049) (lf 123156845396008) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 918844283602698312) (lf 59928551661581) (lf 59928551661581)) (node (lf 2040053) (lf 137999850078246) (lf 2040053) (lf 2040053))) (node (node (lf 647179) (lf 123157785034763) (lf 130854232637544) (lf 647179)) (node (lf 12819226791) (lf 136347898544168) (lf 12819226791) (lf 12819226791)) (node (lf 14967005335) (lf 1035944470984310868) (lf 14967005335) (lf 14967005335)) (node (lf 3260681) (lf 138002265931850) (lf 3260681) (lf 3260681))) (node (node (lf 10256524826167014998022) (lf 1026937269984591883) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685107373) (lf 15032909876) (lf 12685107373) (lf 12685107373)) (node (lf 17181712606) (lf 134699301928968) (lf 17181712606) (lf 17181712606)) (node (lf 3391803) (lf 792708308187611144) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 1026904284635398168) (lf 4228112407) (lf 4228112407)) (node (lf 12027628456416746422278) (lf 1008922877246472250) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 109412288167125515646877738) (lf 1130493676490096662) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3441003) (lf 101164465848332) (lf 3441003) (lf 3441003)))) (node (node (node (lf 188423) (lf 900814492534374444) (lf 855785095410728998) (lf 188423)) (node (lf 6862972516324592599178) (lf 1116994970222805032) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 8486529204579442917448) (lf 5436465223) (lf 5436465223)) (node (lf 1040507) (lf 138000118644778) (lf 1040507) (lf 1040507))) (node (node (lf 1433759) (lf 116557561364544) (lf 108857557385286) (lf 1433759)) (node (lf 3557187619) (lf 94565114052652) (lf 3557187619) (lf 3557187619)) (node (lf 51133398212635) (lf 119855224012890) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277079) (lf 1130534363252768862) (lf 3277079) (lf 3277079))) (node (node (lf 13745439023113) (lf 119856096428122) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033730115) (lf 1035940071326974004) (lf 5033730115) (lf 5033730115)) (node (lf 59930162274341) (lf 1130494775330652172) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195205) (lf 891787499989942280) (lf 3195205) (lf 3195205))) (node (node (lf 2885984291) (lf 83569997676568) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 1026922976736215098) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 134700241584150) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473785) (lf 8781343814799604269076) (lf 3473785) (lf 3473785)))) (node (node (node (lf 110511187370117) (lf 4295393291) (lf 101166478983210) (lf 110511187370117)) (node (lf 97318390292621) (lf 1117002666804314152) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 981896876067078220) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105533) (lf 16443179088) (lf 2105533) (lf 2105533))) (node (node (lf 11879456909) (lf 123158725189704) (lf 11879456909) (lf 11879456909)) (node (lf 12819308695) (lf 8412670155297269645356) (lf 12819308695) (lf 12819308695)) (node (lf 9224362949183415074970) (lf 125352782151780) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162407) (lf 6272568599774962565128) (lf 3162407) (lf 3162407))) (node (node (lf 828746454143238280) (lf 136354475368568) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 55530236715075) (lf 125359358771252) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731273252903) (lf 1103512759985618956) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 7305577262904345001996) (lf 3244369) (lf 3244369))) (node (node (lf 29140078370853) (lf 8412616101106624823320) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745161) (lf 1026932871938015296) (lf 57730333745161) (lf 57730333745161)) (node (lf 17181819056) (lf 134700509888538) (lf 17181819056) (lf 17181819056)) (node (lf 3473791) (lf 891794095985967124) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p38814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c398875110060bcc1ac8699020e03dc931484f8cea19c40e7853b154d13ae31e82dd05e50b1e16382c514de19a452e865d22d24952163cdf3043e37340d98667153a2af4428865d1cc629bc07b84eb058e495c6ce810724ce1d143ad880324ca177491344eb9cc603dc6f9821f1b9a06cc3338a9d157a214432e884f1c9a0a7492b8d9d020e499c3a284eb0eb6200c93252678cd2297432e9254a4cb1a6c931c5210d55213e6f9821f0cd22974429862b0cba092c19284eb1d360af48f6831289d71d143ad88030f42199c54e8abd0cba213c23784690d321834275484f8546214442791a2a4c310b4747525f84ce393292ec62b062545a61ac91690e79496e16e82f0a4b33a3c2348e9aa30b0264334826504c600bc06f9184843f071410f52578132199c33481110331495619182dd14a11fde3fc87f722e9494e6f585b51bf535166a28d1ca4a30a7414f8e2ca49f11ec29a523188d6119c918524d8b1a1332925c0fd0dfd46fe08891bea493079410a519f819a034c8cf5247a48e354c0ce8d5aa48f069c0cf8d88a45f18f491752458ce248f63398600a33348f4161866906aa073c0e59198a45f0b749175243836606c46dd5241827e04240838d88a47f031c8e88710a47b0b14913523b81fa020a91cc6671ca6451472852378faa1c0a37bc6f7246b1f5435e523380be0502918ce39228a38da355c05f0d5548be17886b5064548b63fc873ca457199c8a28eaea45318f417891730ca11c9e3888727059d489e33986710bf1489671c85811d551b1e3f386c6a347468c16752238cce37a46fd8581228a37e2886c61d0cde44343e752218d6e1a6290fc6370d6e45d290ec7e70e21486e030920ca4331b343f286c4a3e7015405746ff812e47ca358c46908da3aaa357c76d018e1ac436b46a58dfe1c1c35286af0d721dac8fe52178da2031a8fed1fd00e9485606383c10da2484e3ea8766a42301840318e36a41f076c133520d83c20892905c361078d482601782669ccb199c234846d1cce4514732421f8132087a903d1451d6948166fc91451bf5480e0388003027d1c9e3f38726a3ff47fc06352018faa1b728ffc6dd0faa1b42355c0c70da21aac36e81468e571abc39551fd800e0f028fdc091012637aa8fcc5df159547de04b919ea3eb1f9436c51f3809202aa8e3c05f238d47c602f803d01e2058c8f7c0712343031c8d086b88dd71f1c37551ed8cd207b413351eb85760d528dad1b50dfd47a60dc813ea3cf0afc18751e58d4a1b640a051e38fca1bfa8f0c0650105477e3348354a3bb19a48c951db853247660f38266a3af1f943b151d588be018c0de91d3818e1b443558767077d47463f386cea39f0ad41aa51cd818e472e8d086f49b7336e40cf80971b014726315806700d20c3a8e3c109238b031c8e1c6d10d56470636e8140a37f071c8c251bd80a602aa8ddc6df0f8e1c128dcc13f00e246de36c91b58fca1ae2894c09d225146ce3578706a363451426651af8092020a8d6c7fb0f7b1fb43de51a58e0e031c35786d4843f19a433391a4842f085c00e821ea35719a433391a98132065a8d3c1e10445469608b819a859b0b348d1c0c70e4a46863f286cc9b7306740cf8db91b02467e02880aaa33b199c235846723373aec8a28ec6a33318a4263519580ca4652044c0650111465e03482bf03ca08c28cac669010e464e06680cf06a946463228697231f43ec327518d803e462e0198214a31319248c3c6970d6f1fdc35b87e98fd219ba8c2c6690cce460e04c819aa1fb191487e51818c520f5c23b84c6a2ff19cc33885f6a2fb0bfc263517b8cd20b0c2f880e106a9458e321839d0a3612ca35ad1630e7907be0f781f10c65194e254878d0ca61ad43f0517982a60c3a8bbc37b08b145d63229166a2bb457439e51738fb21cce3f687328d671f6c359875506b145c61628358a2df2c748b6c63f0d3a195a8b5c1eb006945a635b8750a2cf197c34c51658fee458e3fc8730a2570bcc39ac66f22561cd28b0c6370ca51f4e3e9861c8f171f743c546e58d6a1b928afc05704311d0e3cf87ab0e851e663fc8798a2bb1fe43eb515b8c7e195a8acc7dd0e69455e01780310aad45560fa82bd04c1454e15d825ea2a30ae4130514f803600c41d9514d83d2079c89c514b866e44e48a4c09b03ce0aec130428183ce0a0412f514780ca0404041511586de44528a2c09d08e20dbc2165143821e04c28a0ca8318ee16a4639513fa27e3d841f18f5ca27f3d7c7b183e71eb544f6098802f043544ee16786ff0fca1c9219dc669067e0cea89cc669067544de06680d10a691d1e3f287469ebf0fe41f08f5ea26b0504899c76922631f1c36f512f81ae037401a512d8cde1ec4895c7dd0fdd07ae0f481eb0c6544a6239842ca24f17dc30082b7224b11ec07251238a321152890c62d098d447e22e84828f471f943d1511d8a32116288dc0650202021a88cc763222f1f943bd5115813a11c421251138ce219d42a04d459a7213846a251118cde0d643f587ed0ea5443e28386630822171c271c4e30cde1e64886c7f90fd1442e31b86510ac644263ec87af8fda1eba883c273220b19bc38f87cd0fe1440e28c868ca203198c29084eb08d21a5287fc6630a0e104427450fd8ca21a5c87dc7d721f31fe43fb50f7823a065287ac491092600d2327c6370c9d) (ReplayFast.packedGroup 6 0x15e42f84e6f846a08f49464d61833e358238ace6124de38aa2f0c05d02c606bc93286df0f8e1c5438286d3012203c407080cd01be078415280c7045615e416c85f104d2094c12891d10bc20c740e78e9a9b1f058c07881af01be01746c7809124ca1b6436f87e50f8e1ae4369870523fa08e411a823d1cca1c3c7144e65835e038406f8e0f03c20a94063822b1cca15e42f88e6ea3fb058c07881af01c2037c02e91b900e20a7c15282ad000a00f4707822724f615e42f88e609b1f058c078873f035e037c6c791b9053e0a946f6927b1bd5363e39f80df047208d44efd2411bd91cfe06f80d30cce19a40e4920f0e7e363c720473f8392087c07080df24e24a544ef873f08de1184235919d236317c42c68eae93bf199c3148093012a46c4729473fa4e207240e3821f035e01749528e4d01e2277c39f80c693bf49c407080df0c520abc4ef8e608e7f1cfc8fe52a5a3fa058c07891fd038e06bc07080df01b2034c02e86670cd206640178031020a10b409f86df0f8e1b4c3b480c7054e0aa41188e8f1d3615e42c6920b1d194a5693891fd0392071c0d7805d1d2e396c0788093054e4a54063873f8da21f5436e873ea52b072407080d30cce19a492b92951d85495e07080df08ca11a475a8edf1c0316342f84d8f9b1e38047164d8fa41e363c91891fd02c6071c71a80f1035e017404982a7018e1b343f286b91c8601cc1fe8e3a9b1f00ec92b8d8ea547017401f83f700e548c63339230a5430abc730529f81e2031a94ec35705a5383670691f10486397a94dc58d1c2e090c75c529387be0f028fec21f0392377494181c71b9a483c6e192711b8e0a9c07881af00ba024c06386d50f521f2436887d50ece1b343f286b903060b1c07080df01b2034c333929323fa378c2da8dd5085a00cc94b92998af208c28fec0e101be01742f8858d0af2374c6f083eb23f94a4e10f81c91bba4a0c0e38dcd241e370c9388dc7054e03c40d7805d0126031c36a87a90f921b343f2877b01be03649498dbf03ca08c42bc92971bc616346f08dd31bb20fac24252978d2617aa949c21f25254a56216803103314a4e1218de0a41f087c0e3862b04420c4a8dcc05d0d821ea43838223001e00148dc5203a41e396a360c05d0d821b84901529188de4672947c05d02c60512946ce29251749bc72f52898f8e1d2a39fc1af01a60174333866902c61cfc09f5287847a3a628e5c0c723960762942c0c70d9a1f9439282d2a507199c233846b1baa45146e94e019c02099a8e8c2a503c2024c3698705018e08ac2bc85e10be2467476f46a7802a031c8e886a69c1f19a47078e4723b3026c8ec5281856e17c2937c1e724dd1d863ea8760a4ff079c14a527d8e9e1db293dc0970cd209fc1315219a432031a93cc0530506079c10a52778d9e031a93ac0c7222f121488b86cca4e70adc2fb5271813627da937c669013609ec132526d833e357a935d2350d914996084813ea49b0c7412851bf8cd2071c8e74e01805e06626d7c09304a1294631b8a50832f0264333866905660b6406681969b130d141ac4a338562099a4fbc669237d0b1e32b806d058e087c92b817a93bf49342f8473f820a066234cc7ed0e7d0b1e32b82c71b1238044fb869906b208fc93289de8d3319a44f78a330cea197433887530eb21fb43ad873f10060c8c30786990a3e14ec50f4d89843e05a40b192571b09195e9228daf1b1218ac32b806500960404041817702e249ac18646578cae3472931c78523db1d3c3654e018cd2498a32bce0123da195a935c6690c520ad41aa81cb039e131a32bc6571c0949a602b8130a4ab00e401e8d5b2483379c387c0ff05120b6232bc05d1b5e3624163861f0ce2090c11e86571be2379c6f4805703ca0c0417e8317042a36ec6f9815b04d20a2413d81b31ab637ac8fd80f100720a9c03986b90fca1b64387813f001e094a8f6c3ff1c0936be6f88daf036a490c17f8df29b5f49546f681211be236bc92391bd1bce03fc04b815b24d637cc9368301056636ec8f682d900be49046f591fb04d21b7c15381df0f8e49a2936cdaf1be20b1c6f4925d046a05d468e526ba4aa37b40908df11b5e491c8de8de701fe056c17e82ff056a37a46dd82d900c20774920826904fe1b7c6f591fb0f8e0a94934c71504a5495633a81211be20b1c30f8629096a49541ab8df305fa37a411d8e04a4ab2d140958c0ca37b025c07f8289237936be6f892551bce04846d78d1d00ca013491d92469b5f36bc3348b35172e2d144ef834502be37cc17f8dbaa4cf08f470252658cba19a451989ef13ee0d1491752559b5e4952931ca3313de0d144fb4daf824219d430f8629096a36ba92ac2c70cd22cd45cb8b451be20d146f982fd1bd208dc70251bf83da0ae413351699b5e277c0938b6e9b5f04940958a109b3b1944553c66f0fb21fb43f5470d8f9a1c32537c6290989194e31b848b09a614143294a518c8a19423cdc7ed0f35214616285dd0bf11f6e3ee87da909f1b54063473d9be6087c6e642c78cd2297455e82c7068a29ba163c73d058e214c3338669109e0bfc6dd81c7032d213e6e5821f1be11cf6163873d138605940ae8e01237e36ba3c4c7ed0f111cf6163866914de297455e81b3027a199c54e88510c561974427835505360afc187831524ce2aec528873d0e8a18dc32282dd0ff2)) (q (ReplayFast.packedGroup 6 0x1dfc3ea876707820d6c1b092609b97068439f81d105fa372a6f6d2350efd379e02e8163028244cc1e24415854e0c7400880130316105412b4d638d5e0f12686d1451d851cf60b192648d631ac475d84651d8d1c1e74b81cd1b991a3e36680c683430684078873f1bd2024434781af00ba49447209231018e1b343f2877b1c8638ec1b1c3fd0909068634780e101be06842f8857924a21cfc02e83631c060244078873d0e0e038406f85f10cce189c2ca8ecb228a1174761473d86c649446b14707835e031c36887d50e06037c069866906ca483490143638d1e038406f81a10be215e439f81af01a60174333866906c61c1c078873d1a16099c01981db085a0d9404a8dfa9a1747ec6f581e106c91cf6333846708d64812383c09106c61a3c07080df034217c42bc81af01a6017433386270cd203c42ca83bd228a1c1c0ed81e104ce48e423380c70da21f5438182288e0f0d9423085e188ce3afa1b1c3630342494439f8239046a08f47028e6d01c2037c2f886750cce189c33886690b2a38a429e914524de3b1472f84e1063a2f1a1b1c68f01c2037c0d085f10af20d8c0e592510bc206bc02e873d1c163a5c04880f10e0e4a1c1b247078cce119c2358e8f228a3a32347c0df06c6072c2f0868f05560a7c152873d1c9a1c1c731468f81be0d8c0e5873f1bd238d415382a11c5a38bc93d926c83430d8c0e581a10837106c15682af1c69106e72282ab1d35068607883630396494439f81af01be034c02e8669034239147038e9b1dbe467404880c70d9a1f9435c86fb08363984133826303b6079c1348e2b046a00f41b28075041e1674771441b8e7e381c04881af00ba467406386cf0fce1c44066831d03c209441348db8834303c41b181cb24a21cfc33381a11c823a5c701841b1cb60c74347846908da30769038ec28d1f106c72d81e10e7e380c04881af01c2034c02e8667018e1b3c36887e70faa1c443b382570b6a3b0c8a2842d1d6a0d6c1b4858125263a9220dc73f1c0602440d780e101be0364069805d0cce19a4133803303b6079c2168e251d8608d401e846906ca031c2bc85810d9a3ad43f28d0a834303c41b181cb035e0174333846f0d1e06846868091018e1b443ea87670836379c71a8e391c5e1a4c60e4de781be37b46f38239046a383a6f6c1cb01be034c333866903b6077470582671c1e1a4c7298c1d86ae138460e4de788de06bc02e80911ba3031c36887d50e06088a686c363039611bc39f81af1bd237cc6f6869304720d5c47a920e83430d8c0e5868f08de1cfc0d78093034237a46f98ded04720d5c907468f88de03c439f81af01c2034c02e86670d1e0b1c6f48d0d23f637ac92980c70b6a451421686d1244637e41ad83690faa37dc3b392929a1b1cfc0d780e101be0364069805d0cd2099c93d926f0066076c6ad8de7011e00e411a80c706ca1b342bc85810fca37e4685c6b923f91a3e23780f1035e017404880c70da21f543b381a108361b4c3e387a706c6072c06f8d0b0d261a3c2708e5324f6067c6b74d0b81be3934383d27b033e359a347c1af0a51106e07080df01a601743338669081e10b4019835b06d2099c7278e2d083648e20d0c0f10341106e2c09292834349441b186710cea14f4069866701c2072c23781af00ba024406386cf0fce1c443b886d30f8e1d2c0d08429085e451436687e50ef619a420d8693063a2f6a20dce911d1a0f9423f41a1812211bc0d786670cba19a43838e351c16343474784e10b6a2f341298cdf0836107418f868f03411c1e349831d069d1b562da8bcc86c7178439f8dbb24a2377406980e10cce19a406f83631b8e099c019842d1baa13846e181e71b7e08d433a86710a7a2a6a1b2d1a504490d8e2f092511bba4a0c6e192410e7e36ec04881af01c2037c02e82a506c6378c2f8857924ba089438387a90daa031c07a8dd886c717846e182a524a2377494192410e7e36ec0488d0b035e0174333865d0cd237446ea84e10b6a337c5e6868f063e03c406386cf0fce1c443b88253083610740d0c5cf06c60d940d0910c9ba31cfc6dd8091035e0384069805d0cce45142168dd306b60da42c08dd107be0f043b387d50da24a7a92ec23d1bc149460e681cf24b9490606f80d30cd2076c0f082671b8d483e156805d01e64a128fec3d707b201d23e8c7ed0fa218726b1c23d1db91bd60f0831d0db309a412845e19ac6178439f8de902c603c40d7805d24ca1b643f286f503b1479602e8235007a01c28e8c31d06953a5639f8df30212058c07881af1ccb017403991e50d71382e06f80d30cd2076c0f0925e9b1f3a441fd8e949ac7058c078813d0e7e06bc02e85e11bd2024493286d90dbe1f943e386b90da6358c0638d8f1c1600f403882431c85363e07880cd01a601746c78071006e00e46af91bd015638bc14192509b1f1cfc6f482c91c5e46f49364d638c5648c472081cf062517860b180f10e7e06bc73785e11bda358c6f3926f1bd60a9493391b89ac7058c078873f035e038406f805d046a07748dc86c1055a1ea4703870723a117860d78e6f1b1e058c078805d0122499436c86df0fca1f1c35c86d30e0a17846b18e65007208d40384e6f82c603c411c829f2371178602e8163035e499436f87c70e0a1b643f286b901e2038406f85e11cde46e403882ad000a00f438a91d1844e) (q (ReplayFast.packedGroup 6 0x10c421a82551d4a35e413491f28db3017433489f704ce39040f382ab0db2389239fcd6f05860a6c07180d509c2199c39f8ee31d1e3a44216835b1aad1cfe6b782c1056e0a6c07180d509c206f4048805d0cce1cfc6c79145085210b4217835b06d2383471d8e691d5e3a8411c80f308d600fc1ef81d183a2031a706c1bd0122017407a84611aae031c74e86cd07e237463f28dbf8ef612026c7c05d1d7e399c71c80f508c2078411c8dd08e7f35bc15e80db09c206f439f4d6f834219d433386710ce636fc6b7809d1b1d35be6b784e1034219a41aa8e8e9b7f35bc270862908f211d46df84cc9adf068433a86670ce219cc6b7809d08ea363e214842d004e3a526b7cd8f054e13840de81890122017475f80f508c2031c36686cf0da21f943f387d50ef61c443b387031c363afc23080f501ae03746b74d8f89c206f404886671b1e383404e8475004e10b274ac0e506d2116473ec0ff0c01386e2f885791c363aac7008e391d8a391e11e920c9c371184707c05d07ca0f126b7c0d108f23aac1f28e0f1ade0942707c05d03b6004c0f083c1253238e26b7c6750ce609a46b780ab016201542274d6f9d7e11846b780a108fd383627081bd0122363c6dc873f8e7e48e26c7c6691d7e394c230809b13ee099c38381db03ce363a6dfce8f05fe39f26dcc66901360af413380330cce11d42164d8f80ba3aac75f8e391c3611e407a8461055608d42f8857906c935862ca85f08e7f11ac2708091034219d433386730cd21c1c04e8475085210b4019835b06d2116439f8d571caa0af41334d57812203d41f291d48e7f19a414d82a101ca099c07f8e468e0f01743348e531d7e03c404d89f7057a099c1f28e3903ce0aac70d86d9818e08d401e81d18da248d403a41a181e2068439f80e101be199c38381d11bf245147008e0e8d7b0c740c541d18d7a07440e78d570e0e199c3348d610db21ac48a29259063a2f445e685e31c191ac675d86b108c648aa36ccd610d7a037c07081a10e0e07440e78db3039a355c922873f24e247ec0d780cd00ba199c06386cd0d9e1f943f386b90dce1c443b88db90db245146df810903160c747478d8f02c637c400380729b7f37346ea84151be11b66746831d0db1358635e80df01c2068438381d1039e36cc0e692711b7e358235ec0df01c2068438381d1039e36cc0e692711c023944746831d0d7907460e8917e9b733a6c6dc831d04d2062c00782509cdb393472d85291cc107460d087071d2a1cfc93891fb035e038406f805d233a07443c281cb0e9e36cc36bc6d7018d379e6ee84e11ba936ce6d982a705523a347008e9a9b6749c47268e511c02379a6abcdb3039a06246ab80c50d7a068493887071b7e03140c38189248a1cfc8fd81af033a067c706846308d248ac6ea8da71ade46f48cf8e1b04d2077c12887130faa1b747174e0da33611747684dbfa47211a473046bd8e0e491439f81a124e247ec07080df00ba17c47008eb91ba6394475783fd033e058c36c8d6b0e2646f43ea929b0d79355e6d981cd039e068493891a51aae36166f38e6c9aaf36cc39f81a124e247ec0d7805d018e1b3c36887e70faa1c4436e818703120734922873f034249c48fd81af033a067c7178d851aae46f46df46d9833a067c6d18d6b237a467c36c8e169ac31cfc0d0927123f606bc9228dc71ac246f470651a58e0e491439f81a124e247ec0d780e101be17c47008dd31ca23a340cf82a71ad646f494d91f11c2d36ce6d9917f03a3068439f81d105fa1c1c07080df1c0239e235ec6bd00f136ce0d087071b663a5607080df0cce3a549488eb524ae343274ace011d6a11847574db3834249c43838e9503963b8c153831d0e7e47ec0d7805d0cce031c36686cf0fca1f9c3bd8711233a469475a8edf228a06740cf8ec31b6635e42da919f04d209528d2cee3063a13848cd86930cea19c4334853b17b5466e333919aa33b1c1c0d080e101be44d67008eb906c63aba771c6671d1a3a5c8a284e11d1d3a5691c84e11cb51c1e383917e9cdb39341548e9a8a531a4c2944e638d260d3a727c15f028136fe6e38d571b7e467c36cc1df0db138be02e8163028138ae06680df05b1383e0d092710e7e0b1c6fbd2531c0d37c62da841c9ac30684938873f1ac237aa6f3c2a725411c1e1de9245034249c439f80e101a601b433a861f0cce189c33986690e0e11ac232845f1d9639546fe8ecf1d7e073c1f58429085a3a441b4831d080e15bc7508459175615748de8e1e8e0f038406f85f10af2068439f927123f606bc069805d0cce1c1c6f88e5f1d9e0a9c1f280c71bce1b4424087d5085e1d9c21483c106c23b126f8c05d01c206bc0d092710e7e47ec06f85f10af21c1c1f58df11bee1d9c3b487d50f8e1b4436f80c7054e37ac72d81cd1c171cf46e34df780ba0f126f8c05d01a603840d781a124e21cfc8fd80df0be215e438383eb1bce0d0c28f81d1090a0c047404de78cce1dfc3c287d50e9e1d9c36b83c1018e0d6c1b082a7085a394a6e5c2a724e91c1e0d0873f0e0e37cc17e8df08e0f038406f85f10af206bc3838e991d9e072c1f28de71bc11c1e1f580e101be17c42bc81af00ba372c28f81cf0e0e058c0848df7226a0f026fbc0071d29372e1f580e101be17c42bc81af00ba37dc0e58dcb1bcf04246f34df781c2034c3338e91090a) (ReplayFast.packedGroup 6 0x19a406b80e3183a106c06386cd0fca1ae437d8ecb1c763b443498bd1063a395488c926f04ce098c01c8e1f003a00bc0ed8269046a4794106815b024a04c46d5410d8a1e0434085910c983b06ec23e809100ba11d423c8ebf1c763abc1b082ab018e1b443ea8767078e2e9e2bf8ece88fb11f48cf8e468edb1d9437ac7e70ee11b1604d82b101c910a604e842888fb0244333847d0d8a1cfc37a8e971c6a3a340de806b228a45fc0d082b70be235e42bc8e991c9a0ff41528dca8e7f199c230845d18391bd6362847d030a06845d3841b1abe199c8a280910376017406386cf0fce1dc40c28669222e0fec3b686f5063a2f4439f8eda8edb02440dd805d018e1b4c3e387a70d9e1f9c37381850022062c18e876d0e291cfe6f8873e8deb1b4c3e387a70d9e1f9c3b881bb030a024437a87149abf199c3348eb51d761a4c5e88965063a39441588d78974f06140d086670cd2358415b85f100d645142bc8d791abe35f47218e2d07fa0c741e88ba69afb06ec0c280910342017433386690556031c36787e70ee2372c1fe8ec51cbe105c21a831d1afa22ec07f80e49b97017406386cd0fca1dec2408d81047a08d47628e29086a1c3c6be4d8180ba031c36687e50d7201d400283649abf06ec048805d1abe390c1fe8dcb1c5935e6334809b04c6359e16b80e49abf004c0dd809100ba0aac06383650d9e08f411a87e71d8a38a43738711082a4a2a362c47d0d8a3a3423c917e8e7f1a4c76146f58a523b0c72d84171c1a10d46bc46c588fa01740c286c508b602440dd841b018e1cfc36987c70f4e1bd41fd81bb08b61db62948ed48e7f1b3c3f387110dce06ec048919b0e2a105436787e70ee2116c06880d7030a02448cd8417085e10c421a8ea91b02015405646f58d9a1f943bd845b09091b160dd845b01c6035c048866908ea11e47558e370556031c36686cf0fca1f9c36286e70e221dc437a8417000e10547288e0d04c635ac13480a28deb0aac06880d7012210bc21884351d3a35ac70680551ca21bd4057447d812201741de845f07ca11f46b0841b0eda3a5c0de873e8edb0ef423e8d6108360f9422f809100ba06ec39fc0c70da21f543b38707877a0efc1e2835b06c247cc9128ec688fb11f474b8e35037a45fc22f81850122017423a8e8f06c21c1c6c7857f1d311c1e3b287670fce1f543b886d1082e031c21a82a51ace3834726447d88be0ef4048805d03761c1c20d847d018e1b443ea87670d9a1f943bd80d707ca117c02e86670e7e0efa383c4750376038c06b83e508be024402e8669234a031c15382ab0e0e38b41b08e0d04c60efc6af82690eda10d48f686d8a34b017436786d10fce1f543738767077e06ec0c2809100220d840c5831d0e0d35be8bf82c31add06160c291a51c8f199c0d08e46a3fb0d6c1b091f31d7d4756160845f0be215e48ea4e3f88da0ef402e8e3f06b60d848f992251d420f128f9c667085b02742164e3f88da01741df83c707d2160471f51d5878a1d8e3b187e50ef612128d2c185233f11ec8bf519d88ee3aba89ac0690566039288ccd731c1a39526b0c6271ac13b761f8847e9d830274333842d06d2009c21486730566039407f911c9d7339147554e01858238026f1c627056e17c472285948def1bdc0ec414180ba378c084814102ce3b6a752c2b32269378e75d84c31bc538960dd80911c49386e02e85f10af2386c7674ea187d23b0274dc0d101c60b626b0c2b71ac13a5602e8e81077e0f1c1f485790be23b6a740c47b1da1382e72884c31c1539ae938836100ba0efc1f48e589b87017471b84c31b8604240a081671c7d391633a86670ce211dc2a0853493ef0fa476d47158da21f543818e61013627dc72283430836017438a823503ba088a734c45d1d5d399e333847b1c8f444c29a4e2582121aaa3a5ce25012206ec18e874a9c4b03d4765474ba44e199c8a28e251dbe3ad423682a900ba031c36687e50da21f543b38e4700d21b4c3e3874b0d9e1f9c388877b05663b2c7338de70af208c40ed82570bbe0d3a733c09d0cce1cfe1ad873e9c8f3b7c75a846d00ba39042c083c49c4b199c8a28eb507ca3b2a706c2b124f5355e17e8e808e7f10ac21784808db300e40514185a2fe199c39f8185013a451423a8429085a3ad4217835b06d23a9401f83df1d96024402e80f508be1b6414d82b705820b0c7358e411d2e08e40dd81d08db3117c07a85f10af2120488c8de6830b1cfc761809100ba3b2c07a845d030a0a6c15b82c105860af47358e411d2e396c11c81bb018e1b443ea8703234d061639f8ec31d9611740d086690db2061472d8d5703760d5474b4d578be215e439f8ec308ba03d4048805d1c1a3a5c6ab8d8f1d6a38047208edd054a078470dc23d06c9363e22e805d06c2363a706c5f10af2117407a809100ba0a9c06386cf0da21f9c3ea86e70e221d9c38184151bce3ad47008e411c8e3b726f3c05d1b1f0f941e041858e7e3b2c07a809103420174334809b13ee098c1338e4104d200940f380e51c4a0b5c11a8e6b053e06148d146d98e7e3b0c76586d91d2e35be33481a106a9355e761845d01ea024402e87670ed21f543e386d10dbe031c1528e4106121cf46f346d98e7e11e475a83e501a2035c22e80f50312024402e81bb0db2396c15380c70d9a1b3c3f287e70ef61c44240842f0822)))) (q (q (ReplayFast.packedGroup 6 0x1ac7228d7908fa0c4c10f8de91c0a0aac11e8d0a882b1bec38a419b8cea199c3398099012e02746ad84550e0e37ea0c2c10d0c5211ec23c819b030a10546fe419b821a11ec23e847908b6035c37d82b70342017433386690d2237e404982a7043e066c0638dd3020a04443688da30faa057c8e04185821a11ec23c84750c5206146fd8415843e13320c2c6af24e2043423d847d08b6037406b86fb056e068402e86670cd2105410f819b005e041408882310af2363c0c28769054e1f1c6e38d930dbe393a20ac0950d5e49c41f2810d08f611f422d86fb056e0b1402e8deb054e105406384350d9a356c3f286b91c0a49544ef824300e91abe086847b08fa11d422d80d70df60adc0d086670cd21cf471c86af1bf60aac04986d48e7b043423d847d08b6035c15b81a10cce19a439e819b005e099c3b882a713ef0aac716477186c202541f286fb00ba474a39ec10d08f611f422d86fb1bd20aac0c286b18afe3812163c10d03420b1c2dbd1ab1be50b1e08681a10dba1bec2db810d03421cf41638e01235637e2163c6670df616dc6b091450e7a0adc2f885790d620a9c049810d034201746f1847d0e7e031c36687e50ef60b1c71c8ec507fa372a163c6fb021a0b1c3a5c411223d1cf637d85b70e2b0ef44fb8d608df704340d080f50dbb46ac6fe45b7821a11ec23e847908ea116c06b86b1054e024c0d0805d0cce19a406386d10faa1b7437d85b71bfa087c0cd8dd9020a04447278daa8df704340d0805d0cce19a46fc821f0336374c08281111c9e368a2dbc10d0342017433386690b6e37ec10f819b1baa04140888e4f1b4d1b5610f819b1baa041435546b1821a06843589271235637aa35ed1d70d711ac636a82b7021a068433386b11ac217c403583bd228a15e46bc92391caa38b472f809508ba0aac1fe8e4508fa372a358c6d5056e043406b847508f611e435886910d5e11f415586bc8dab03a407a91188d7b025422d805d018e1b443ea87670b6e2e9c9054691821a068433386691bf21a4472846b1821a068433386691bd21a4471646af821a068433386691bf6394c348d209033516de08682c70822105223ec1bf0386377410f8e02882b02541f2805d041b031c6e886cc830b017404a86af1b1d0436078810c828311ec23c8a6e821b49140d0820d0566043422d814108fa050422d846508d6199c7658ebf1d8214d20a0c45b0cce117c231845d0e7e466c29a8e011d823aaa086c1b1082a08341599271021a0504184818508fb46c48bf41858122017472a86910552031c36887d50dba017439e8dd88283043420a820d056649c40c2809100ba11f48d88db3018e1b443ea86dd1d22050472a86670cd216da23ed19d08fa39543488e910daa199c334831d0d262f42348ced108fb11e4757410d882a08346ab8415041a0acc93881850122068402e8667021a1a446c280c70d9e1b443f387d50ee21d9c748847d0d7a1d2c29a8ec10d623a841b087151d2911f6048805d041a49c41598415021a1a446c2847d018d1a4602e85f11caa15e474891fd1d9e0a9c1f59214821b105410692710122017408686911b0a031c74886cf0fce1dc420a8691041a49c40c280910df61d2c2398e810e2a3afa348c47b1d95043620a820d24e2061402e810d1b0a3a44048805d018e105423ec1850cce19a423e85b7863a2f443498ed0821b0244333865d0cd211d475f8e911a2239541b082a7063a031c5e68bd10d9e16cc2db86910fce1b9c3b8810d031510560d88415041a068415991de828349c40c281a10cce19a436a853502823b045e5831d179a16d475c4bcb80ba382a36ac6670cd23ad472d8edf228a0c7436a8ec2882b024402e8415041a0acc5e58db3018e1b343f2877b22fe1054752820c979710545e5917e8d7b1b443ea87670d9e1f9c3b886e7041a49c40c2809103420174333874b0a6a3b041df86b100221af23a5c18501223b7c72d874b0e2a3b0a5e5c20d13ef0f9402e91d48e0f10d448f4415841a105417e870722fe11e473c47078e0e45fa38ac3611be11c1e3148415041a0c241de847b0999105620a917e8df749c472d84730d631b443ea876724e239ac729447d8da61f1c3d381850a521c5220ac20d24e20614048805d0cce1974334847b08ea11e42f0847d1d1a343c7288eb51d560c741538bcd17a2031c2d985b70d221b3c3f386e70e221dc40c58415021b043420b45e1837606f474b447d812201742f080c708fa1ac41538e728d630834938847d1c95178623e847507ca4694739447d88f211ec106862906021332106c1a10cd2473c106441b854a469a106c47d1d2211f40c281a10c56083420d8e670bc22f2c35845e188da3b4220dc45b0cce106c9488edf08da11a46868d5e8837116c3338d61228a1784765420d837611f404881a100ba083437d8e670836031c36887d50ece1b743838e3f1b86083423e86fb0376024402e81a11cce106c06386d10faa1d9c36e87071c7e1b343f286b90c5627dc5e5c4c3062527de759816d23ca067c70b91bd1ad51c1e02e814113ee1c1a37dc1850cce189c334847708f63a048ce8e3b0b3216045e58cdb068a305a106c1bb0122017423e820d0df6106c06386d30f8e1e9c7688ecb0376061429446fb8342358415b806b1af238ec72a82ab03c2386a106c1bb08fa0614048805d0cce) (q (ReplayFast.packedGroup 6 0x1d2607e804923c11cfe31e925a8e7b026c8aa471f8136454238ac09b22a50a0604d8280884b027421240b3812e02ca057c097015d15c63208570884f0274213442b813a10aa118c0690461099e04d826684bf026c12f426181360982131c09b04c5099604d8264866f19a419b44b58c8612d227dc66709f513f633384fc89ff199c27f44f98cce13e21ebc06b07ad021603280848117019404540ad812e02b2055c097015502c604b80b08adf19042b745778c8215da2b9c6410ae515d632085748977190c25d44b78c8612da259c643096512e632184b8810f0194043465b8c7e196a32cc63f0cb10cf6334833c867319a419c43358cd20cd2388c09921ed065604c8194832702640c9419981320662280c6670a01020e20780828b6f026c2db4707809a446a381c10d1a811bfe0868d388df7043469546e7821a348236fc10d1a911b763e6871e8da31a8429b46cf8bb60a42357c19f033a3e021e4c1bb00c249921c8c535092a13fa1bcc6c10f521d32063c2ab00c206ec8e880c7234d061615581bb063a469c1a780c78e061f543a44083828246fc31580c723920c3c0c2810106f2026c2db801d02a6020a1bcc1850c56031c187837902021aba1bcc1010c560c3c8e486ff0282072c15a8101012e0394024862b0c4e18a4144923b010e07dc0a58035015a0f241c883788d5f472412892468caf01348a3425180961aba0c2c21f018f050415a866906aa034c06c80cd04a219a40a082b506aa033406c80d305fe19d431586270ce618a40638185009246bc387808702ee07dc08f8035015a0e4422741858cd2050415a8355019a1b7416c40c7818e050433482b506aa073c0868d251a8a06140868667153a1c3c69082371a91061608681850cad031e0a08669056a0d5406680d901a6031c128ce0d0b6e007412886cf0105094608681851a39031e3348141056a0d5406682ff2486034c06382d901c219dc339917f1ac21b443348141056a09441aa46dd8cee19cc368c297009a451c367c177248d031e0868d251a520a942da80c71a9504fe083815d027d1b3601883b88b6f19a4519421f821a34ba0a0c19b02810686102910a8337087c31491ab0392131a063c09500c2043433482b71a7a16dc22e80c70da21f54381819b0456076c0f082671a51066e15b810d0af217c423c8d490afe34da0a0c1a11bf60504938819b0daa37e42328df31bd60a9c8fd8dfd1c0a0f8c03181b501f249d2358c1e504351a460f28218834349140d0917e84ab0f4426441a18dba0504159847b0daa17c42bc82551d1e068474886911d1a1c5474c425582820acc36e847b0be215e436a927123f606ec12a8e531d7e1ac47558ec5054e018c22f83e31ac509560dd814105661b7423d85f10af21b5493891fb0dbe040416c873d063a1cfc12a82a704d21b5437d8101056617c42bc806901f203ac38391b10e9601241b081df010e49341ec871724fa0f0212ac31d054e09a437d81bb018e1b3c3f386e70e220954926800f000a077c0c58411058e1b343a5ce1f051235ca39fc6d508f619a402f8063100a374c0e691348d9b0c7415386fb0376031c36686cf0fca1f9c3bd86e70e220954926800f0e96062a39ec6fb24e2395472f8e5101f21c561f1806306c21d8c1e0470781f203ac6b946fb88ca39a236fc10d1a5216dc69e8d371a920a9c22e806306c20f8c90a46d3818e1b4c3e387a70a491b768bf814114de1b5623c8e008bc30af42f8447d80ca013404342cd84660b3220ac09b0cee19cc33491db04c5050633881412479094602480cd01b2034c33a867304a1050631581410625094612880ac830b067c68a414182b245fc0c281410cd2026c1588267004a35e2163d219014506160c2917f082a37cc0df847d058e36ea20ac1bb037217846e682c789860b1a128c44f0802021a0c2c62b030a0c4a0cdcdf70cad06168bf82b700ce105408686750ce219cc0c286571bf634746fe810101f209446b080e50986025c0cd853d08aa10444904185830a05046b086710cea130c29e83bd056e019c08686690daa35147718101063a230407246d58ce219d4261853d056e019c08686670daa0c74698810112a6039236ac6670cd22f1a358c0f91d7d1a4607c8e908b6f043407c8d3c830b394c2db8e6108d238b40308deb082a47ec0c286908d5f05c404141859cc211a471680610da21f543b386af0986061472846af8da61f1c3d38e6108d2396c2708e6c8d23031c07c8e54830b0d840c28e5507820f8472c45b79caa0adc0868d29020237ac7298067082a19d4333867101f2094473380e50a7a396c2708952882b105415382a51c6910564fb8e4c84a311e4908847b08b647ec063841508b611e490880c70da21f5438182511bd237e40f086b10455094622d84792422031c36887d50e061b3c3f387110dce11e4908847b01a20adc16c826904a20c7471a8e8d1d3207842bf822a84a3094400781e1031638e42708e40882b1b4c3e387a708b6394c6f58e5b09c21492163c47b1ac104366b7810c832f01740cb80c68343116c2328e011d19065e02e91c2821b4914086917e830b39842c08e2c821b04340d085b7021a068436e8185058e04340d0819b082a065c6b086911c8a1cfa0cbc10d0342380489a8df905ae065a348c2b7030a17c42bc86fb021a068402e862b1ac2) (ReplayFast.packedGroup 6 0x3e140b38f6ca34f01ac26546bd8d7a0f12393c5b50e4d469602b8136a33f026c15d80e4a33b041c0848f6ea337017c8e2519180b600d28c0c5530c6545fe0538294a2ab11b42bd83c0a2a7038c0688231003a021a87ec47121f945460d991ff0289452e1988714a27b16ec1a1913b84960cd2146c28d01fe02ba3aad1590ea944961738334a23715142b151198a2e1a3288bc517096504ee0888192826b04ec00d81349dbb0e7c2b74999891e12ca400c80113321a7476e50fd86de0f5a87bc6f303593d7e3c987be9dc7174430043bb8ba21a321d8c3b1003e0eea76fc69d0d193b76400915b13313b6e3c687669dab144c24784b49da3171472c4ecb8a160e2c2224ec7891e12e2762c34506493b0e1d484b892e317242dec7e90f7216f2400c80112e13b061d1899d891a12da400c80112871a842a048018d0e19f44a1879f1002267432285f70a72177428f86949d7f1cbc3dd85be9d7718b42b8856f00b60dac1d94eb98a2e3ad624684b49d671ee438c4eaf875215d2755c74122b213aa754c15306193a961a183369d43054c2634e9d8aa200d274bc6890cfe17da74ac78b09513a4632291609d1f0e7c22c4e8d8aa2153c01a4e81892a13ea6b3c2d51acd39e619f868c9c9f14147274e73825606b2737c72304ed25663dd872e9287024404a85030a22145c4ac8e4f128539b61938e6ba45a1bb2734c66f0c124582733c7e905ba48b41934e61954e193a72fc2dd064d396e0f382609cb302540498e509cab2a9c8b04e538fb64582728c5470b7d393e24584e89c9b0254234868e9c97006c10a4e478a2a13fa722c0550159390e214842d06d24472720c057043538fe1e086bd8d7a01d23f5c05f0fd644cc0a34e3b8c82086a71cc03f01e609141fb80749c6f00fc1ef83c11c6b1af40394e2f809202b2716c5311c53125427c4e25838a045c0c9453f8bb6115a279c4f30e2114e629f867d0a71387e31981eb006a153c10e4e1b837e48ca70bc4950a2214ac27c404381de010c21d80a28e4f09ac3934e0d8b0e18ca705c5570c650dc61b983710c65381628c844e87930f248dd82229c070db41d94e01891a12ca6fed16d062d37de0ee91e5236a088a6f9c4610d1d37c607f91f69bcf019c0e580e49bc70ad416c4ddd87f601cc6ecc6c30f0a12125d3c057174d37560d38f9a9ba704046a4c04b1a91374690081449b9b0adc16c4dcb8a8a159a6e3c51b0d19370e17391389b77073c6be4db3891a458a6d5c35d077d369e02d83b29b4715e41eb4d9386da0eda6c2c22500260f026bec2c3224935e68dd82289ae70b741904d6f8a3612d26b5c7330ea60d626b1c3670765357e10e8d5b80660ed26abc6890cfe18026a5c29f0afa44ec1124d4982ee47826a2c72b05a50c7e18f910c9a83342c03c4d3d83d6087269cd1b5083534de91a80749a6311e41b383d69a5f06e46854d2b86ba0f02694c269015534962a2910a852711e4072428f85261a241474d21a25a159a68ec41b23761d2a68ac367076d1c9e14e81df0e4e094a1b6c36d06d618ca688c0711a1f46dc3a54d0d80e2342e35c8c1da3ea48ca60bc04b23c12f2e3829131028d2e9e087817302612a760b1874a94df48040a34a338212051a4fbc46f252d0b1e04782c686cb01841b249df8cbe4882352c0630d4920160d991f0830b01840c247f9812649323fac0f51db91fce23084848fe30a8494e47ef812a37c2294c46f0a511fb61558e248fd7119c90547e78cbe487a3f2c06b23011f7632f90fc8fab015c89e47d38cd2452a09fc1b3027d1f3e0d98e2e8f9b06cc73747cb88be379a36cc08f0db11f26332922e8f8f015c10a47c18cbe46423d8c3fb1ebd01d602e807480e30174038407780ba01da039c05d00e501e602e80788b8319842e045bd8cc216f22dfc6610b7d16ee33085ba8b7319842dc44e78cc6139a2b2c6390ac9159e31c85668447018411140a3811e028a129c09304a5062e048818a8787018c1e143c180c60f0220cc09508310efe03183be878f018c1e343c580c60f12113c061044d08ae030822a844b0184112422980c208a20a3c05f028d050e02f8142828b017c0a24417812a105a17ac63d05e90bce31e82f285ef18f417b44ad8c7612b2255c63b095512a631d84a885e318f417842578126095a20ec0950839194631b86508d2b197c34a43218cca0c82274c66309d1139633184e4864f199419343258cca0c92191c6650645195631b8654894f18ec25346978cbe1a5a34dc65f0d3515a631c85688ac318e42b045638c72158a128c06704a11eae3ee87d28f271f743d8474d8fda1d323bac7ed0ee91c6e3f6871a8ddf1fb437746a98faa1aa23b7c7d50f251a3e3f2868e8d471f94351475b8fca1dba3acc75b0eb11d163ad87448e771d6c39d47238eb61c8a379c75b0de51e7e3d5879e8f1b1eac3c647798f561de2378c7ab0de11eee3e687c08f6f1f343db47778f9a1dda3d9c7cd0f6518763fc861c8f731fe43dd474f8e9e1f2a3d4c74f0f711e5e3a787968f0b1d3c3c247a78f521f22172c7c705c91e563e387a68ee31f1c3ca46f98f8e1be23afc7e70ebd1bf63f386fc8cdf1fd433747678fe619ba3a6c7eb0cdd1cbe3f8866e8d5b1fbc337461d8f9e1872172c72f05c9005635680148d531aa400a46a38d46005220dc06108351d2e084805f23d1))) (q (ReplayFast.packedGroup 6 0x38fc11353618c5e16529afd1b700e50f0e026924886bb0d741e146a59c7e1a929aec47b26b7073c29a45ff83c217fa9acc05702714d5e85990bf0b6a42029aac38b23694d4e28b84b49f83069c7e0513f8a9a163a7edcfdb227d3d8e89c827b0fa51ec67ed8f630f623d9a878cb510256310a7edd0f11fb54d46261830ea69f0e2c1c48a729afb019407e8d7ca69b0fec24251bba3760512717c0fd1c5d4d2e025810f02e204ca9a4c48f09f54d1e0e4813aa68b18cc1b693438aaa00d28c7c645231e1a529a0c35f0862105a38fc1ed0e3d4cfe8f68266a67b011c1f7855d071d4cee23984f50a694ce62ea82d8a66f007c0985335856608c2999c27f26630154055532f87da10ec077845f257a484c3bf847ea65b484c1df532b8b96158294fc6470a8a4a7c32847d18a8a166c32887d90f5e1f443358560894f141424584a6a6531a5487d9160a58b0774962532782423ae298bc6b30ca90ca627a819485030ca41405311842a15d27d7c08f012a3eba7cfc1a7033a3e7a40dd31710354bd608392329e0b0704919481ba622206a77bc51508a9206e77b806b00ca3d74032806b00ce3c140b0812101b2008c0bd819d10363c4c97a84caa64b18b425c53238a3612ea990c06b00d21652138c27101454c7e0358067263b18b4266531b8e760bda98cc65122e60bca98bc06b00ca43c489f931707c23d8a878c3e921e14c5e0358065227e3d9a878c3e507d643c298ac1e106c94c4e2e6820705ee49642b4531180d63f6a90dc2a5243537de11a8df6a61f1fdc528530d886e105a78ac19f1e294b1611992c4a617123488b52f58a560652968c1650366076237fc027002e190c32083b68107020c37f523b8a0a48ea932d26509d53bde96b92f51ded22f61a292d111794bf628d8e009fff183c1794fdb9fb60fec1fe90e29fb7437c1ff90e09df33f6c0cf8f7e9def3be4032806b1ffe3bda77cd2fd1df14c2696589689df3019498483e11df14c260328efaa60f1da49099131242e00249195305a4260f1a981c5470b8a158a980c54d0ae14bfe31684c89e7f3cfc79752fd87d60fa480552fb8e660bda7ffd00107fe3ffa97cc51b1d694bde1ef90a4a5eb008c00b8138a5e7069c0ce8f98877719041dd4fd182c63f42978c48d1d87146c76152ef8c8a1a52976c34522e94bae1b08416a38f06e48e352e98e660bc2774c1a7033a3ba2973d0a11e8538fe00980051c7d4b9621783b8a5c717442b752e1871e1d7c35d50a187ca0fc485052df8d72475c1df52dd8bb21a3271bc35d1c6d4b6e035806709914b6692c82f0a5af01ac03392d5891a1322780cf4902ca3c025e5cbcb04554b4e1ac875910053cfe1198f3e9e37041c8cd4ef58afe3bd2445c23b1e3520464458810a47b48f427552d185ce0c4a967c239046a4122966c5d90aed4b2e0358069259315342ca522b8d0a48aa963c6bf0ed20f941df800700e54b1614f83648d4b1a9411252c384ce0984960c2e7257f0cfc19b52bd86ba0f741df52bb83ba0ab41124d379a6e1dfa95cc04901fa021295bd12f07ad4ad623c83d6a5670da4212418b89c2062a731c1c3055e398a519c1b914654ac624b83770c654abe00e81308bff0a9411545fb8bf619ec2ff52ad837e051a955c515084238b2954c0fd010d1c5e12987170e9e17a2953c633254b11d41bb8426a5431cbc3dd85b88f3b1eec3ce4a0da54204940958a0ca543276c0938b6a9023205c09588109117049c092888aa53f1f643d78560a53b123431952958b964a5294dc04b01114a661c492978a8e1582920c60d0c1e490294ac3870b4e1582949c54d0add4a463d687b90b714a361ca83a700691b3600d86cca517173410082cb04f14a1e02a80b2a50b18f492a5283a0b241942da906ea4f71534937c3d10b2949b61d1840891a3197c468524d8a324932935c62d0ae124ae2e7892a9fb33f640cf8f78a49b174c926526785e6499639d87e322c149862e38872a4bf143c284891ea4bb025c00c809b0056086c14b525b812e026c14a828f0bb2487a92cc7b30e6d495e6a48fd6a1ef43dc33752558e6a1cfa929c7d90e661cfa928d25103fe081c4245251905a080444f524d813a025c22a52478a8e158a7ebcfd7033e3f5c04b809b033a3dd2495c5c9125548ee24584a8911f027404c851324752066447881302562062447c127024a223a921c4110b7d490625482f3247b1cec3c7523b891e13fa91cc01900560852918c51f09c948be04b80991faa069c7c8522b9c760a5a913c72f0f6615827ebc097013602647c981a71fad48963dd85baa44715343195221852e487e00c802b043548664ac85baa42b19943a651f18cca47c2902c73b2409484601480190271483e16e912aa41b027404c920b892a13fa36cc03900e649ac36c5209825621f274ace950d59481e76d84a6a40b1f8c3285203857207b411851ff87ee090c2ae8a789a17342c95151fd8566477a8fdca9115060e1c53a51898cbe17242ef9188a3e3172412787e9245a0c828f6c1f303ea18ca8f4c63303ea44e28efc1e50461476e28a8e80a3ab091483651d182ce05128e4c1c70662064a8e2c6490d2d470e158827b03ce097a8e0c04d01091fde3fb87d6a213442432851bf879600d28d3c067234d46d62a38566a363467c0728099227146be21a84311ef938d671a83bea357) (q (ReplayFast.packedGroup 6 0x399c40d8e8f11fd399e12e81910a2a00d41d6845892d309740c8867f0a2a1084211824b013a103c4b48e66a68307e417b52998e9a1f6452849738cc218f484786ad1d7e32ac8ac8619269925a64b98897253225a2736ce6d26814d3609582f2a683027421090f7239249c47128d370562099c0f98312a2a3017c8a8518f8afe463a75fc6611d7d4cee1a287c8a6670b7475583269f6b19bc39787450f763ed2441c81b11054c7e322910aa58f4b1c2fd91c30ae14b1e33f85f5057a476414c52a982560bda94fd363053123e640d88f8a53b18e484752998c7a423a938c1ed0572099a8dac01d0036099c06f8192a1ef033c0668267005e064a13ec68d04fa1802816c111027140ae15886009cdb0b3427b85150842108c04e833f032209748118e67a4c236de01a863588b2016c16b8298859b13dc0c185150842199c125809d081e027c141827f08920a1405480a723920b3433c863524c238946ca85750c5e4cfc15c83129b2b36c431e8d951cda198473990270dda17149168e5f17a536c65bf8fa3236a2e0a31ac973112e24dc33090270b8a43dc4b442cd813a060c333824b081e09a434686350c8240ac930902d059a36565df8cab1b2a32ba166c1830c8240ac09582cc9b2b171473342cda39249c406f829b057a0ae409d8db71b1a362c6d88da91b3636542378061038603ec1665271a392099c072802f03da06bc09c8d8d1b1636c46d48d9b1b2a018415580f908c20b361ab82cc9cdb39b45eb502d96fe3e8c8168b82a4c3096c0c780e4a05725a44b98897126e171481551c9857647240e3802301c948ae5b58b6f1f4646d631c902ca1ef4c7c2ba508f8cc240b62e2902ca11b4c7c01a5089895240be30d82f29ccf1994733502d8a8e3afa736c12b05ba39b40d6502b8cc2409e31d812b21ed408e033806b09992a9e55386549f97099c15e85fa9f6b16fc30c8547064e2cca7d9cb351d8a2e5a7d7cb450b8a2d027d1c6650cc22cd22dec6610b793e860e284cc9f37197c3308b969f2703d49a64f918b364a7a737c6812455381e07a92c69bf7125475047eb83821faa1e4c2ab0791352e11d8d4a9bf317149aa4d7d812e35f2138c04104e1062e0de818a9bd7171494c4de98c864a726dcc6a10c0134de2e986008ff30a9c3fc47f381f21fca3f8c0f70fe114a60e185288fbb18dc3ee495988ba4d02468c1c92675221e0e4832890cf03fc99948658b8a46d209fc05f027d21860488667012a37ec8a28df9012637ac9388de91b72381c313886685030aec14048478b9e4982390c66511a11c6602492a889e7072427940af815e221c2878860816317542e9871901a202c238cc5d50ba6109c00f80b2815f02bc38c808f012a17542e888870e42085c7d347218ba2175439047198e3202bc0478093110e17542e882170e423e8a38ec01d003e098407184268e33221c2ea871f0e322184217884701c60af4213836f0e39211e38f8861085e0984019842708ea11c438ec6610b8602540498597100225642a585be815f221c0578865108e03f406785d510c210bc2e8871c9333185c274471d816a000404a8093250e02cc00e805304c2423c82390891e6e423438e83f11a6e1fca432c88710c210bc42380d1084e007c2ea80b2908f218421785d5016120a627d863122711c86414871d840a07fc435471990c21a1c2e18095011e024c9b585d11312081c13b87210ef211141bd838b1c02251a2c9c0910126397a146c0cf01a209840198426815f221c43086870b86024404a808f0126147c057936b0ba2262410382770e3a1c6439091590f321de4273844512ba0dec1c58947091e4da2057c8870a3e18f42e1808f012619844cc8593015e07e43378e6f10c902be04a8093011e3ecc2e888610baa10bc82380af051a42440248f37048620a22f9c47701c902be0498095208e023c7d985d110c21754217907b015e03f42f940af811e024c04a8fb3015e01242f9cf37047e20a22c9c999110e17442ea8095011e1c7c2c980cf04c200740f385f301fe3f247d78fa7046e20a22f9c5d1012a023c2f98faf1f223e9a2f9c861085e02ca2c9c8870baa1c7c4cc85d1108e164c10b8f928b27024404780951f36072438f8faf0be60ac47e48fcb04c215f401281f510021b1423b85929f27023c04a8fa71f5e17447c8cfb5046620a272cc47b057a0392423c861085e02c2414c847040e20a24ccc8870ba218f443085d50cc210bc2e180b5001a000405f8091012a023c0498473084e10a4019801f06d20ddc1b784f5043a26647c99023205640b4057828d01fa40bc8138f1107b608fc03a86b923ae0f042a58ebe93330244047871f04c2033c15e80af1f423e647c888678b021664400486590c21a1c2e18091012a023c2ea85d110d639643e187790f3e1114273837b0716219c4cc8864a6d7175443853698972048417b49598c7a2562430c5d110c2174c49148618ba617542e1808f01262184103892904ee3acc72c536785ce0c2a446c52b0a6d221e34385c30122025404785d30ba22294443889d1cb21f0c3bc879f26ce11141bd838b111a4da444884e9091212ca9b4c6870b8622942e8889d1cb21f0c3bc8095011e174c4439367088a0e2c446837b13314d9e2e9850f110d4d962479116a237167c10085cd22354d8e017801b043538fe00683be844f) (ReplayFast.packedGroup 6 0x7a419a82c30bf51d0e33085470b8a18d6896856288970b0c2fe44479ace00d40548294859b19842a385c5254109f66b3917f01c902d605a827d1f6a09f416680b50f62092c2078743088d09f622585150cce0b3405a86350c821a8413e4635913224e4048808f0c6a22fa3d8c091011e22944a388c90c6b39cc73585928897399c16680b5081e092c048808f1b29111e94e889c816b2f343d8867d27521ec4223844b0c6a02d421683770aea09ec9bf47b1816a18d43d8842d06ee0da49cd40b5900e18d48a282cd101202d400680bf0122023c217844b088e3e647ce8f9707b625a6240932d0efd202631a833f0cd20b34048808f0496103c76f880926ed201e31a88070c6a25a433e908d0062476e9d4842ca11b25a431a929f0666009c12e8669013a00d41bb8375088e112c9c149698c6a009c8a2825b013a1ec421680e506ea3e82404d37b12e9201e06693868c6b097419f8669013a108c28a91db032218d4320868d100e0a0c22480a9211a15d2403c96923b518d68ed81910a2a1084211825d067e0b34125809d081e201c01a9261015218d2403c807253a202273cc6691cf14ece2d685a115594ec60ea8a1aa75b18dc75f85430add483e28d920e81b7097404e80db004e4ebc87a80db04ba4eb29d7c51b075602a422c53ad804e146c04e84b3096a0eac1b480352757043c263539b8aea0a0c22c536b813a4dac2595387832a0344018842ca6db0da4259536b86d200d408884b4a53f006c00f922b832a03842164e538e82191472951b58c6e18e45c640db891e146c27d922b084243dc06d91b5005e063408882670d8a12e415e83a9089217f433f929ea36b146c3338643091e13ec915809d236a108c8f6936ca4571084211809d25ae4572907c3a90965244e40d891291ab206c46a51739036243a8aec19104ba146c9308035014e0eac22c4edd8cc218ec3568ebf22b21e2c2a1939a81bb071c1aa4027804e0372728c49700693346262862d0b1d2f8e2e28e508c0b0c5c70840dd81ba10b2166c2cd270e1d0c30246b58d6a35ca4ccc6650f3b18f490747438c7a092c2078fb51332423c3a18bcd19551d0e7da8999081e092c31e908f0f3a103c125863d211e1d0c5e68bd28f3b1e7493891450496103c6518bc919ae04ac27587370f76165c9b98cd0933326646578bcd8a321b424cccfb513321e74938824b179a2f8a60cc34514a245746b94be3881e04ac3a1848b0cc645145f58be917be30643ec8a510b36165c5f14c198c7a1ccc3c4874d26d64aa25e6c69d17991d0e0c48e4f0e86397a5e6c79d0bed26661258bcd194a337c0958998966b13ac8b98a5093330b741798731245a35cc1a28c188f3b11d415e8edc8c0b4e1c1668fb51669180e4cc86030c0a16fc3ce84e893331fa475f879913313ed65a0826701c63ece2168faf86ee0da42b74b4183ea079c2b84b358496103c915863b1f6a2cd48478b3316ee2e3c0c48e4f0f421d14192834516812cd659a8b79275606243d087451f663eba7dac63b1f461fa43cc93ab211e3ed4599818916ed4eae59a8b790312393a9d4c4750bed3b76133803308591ff676e87fca74f126401a53a582a6132a9d1c4cf18b14e661a192c28fff18b426247ab8c92177c9b987ab0f760d0c3ff47ab891619842a5864926e61efc3e187ab0f3e0b6c9cc8e4ea7430e7c949539f838a045c0ca539da2c242263ec87330f1242229cdc61905ea12ac0fc837b0ae94a6632f92989fff1d3435687d922b23ffc328539983064afa76dcedb09554e5e8f08404a72b152c75f5387859a4e1c23a87b1272319f42fb5389a5f61f629a6c4990c653f6e32c84cb098a18c438882ff257d1ec623a841f01c2037436885fb228a1ec41779391022e132a3d8c27f08b20dec1628669067e3b7c12e9145049602742078035032a0eb41d0804f0f623f6c9c48343269a165c2c7830926394d3631e908f19ce33a45518ce318aa177c2d687dc9fb7308c9c48343195e0d643a987330f123f6c30d934c9fb704ac25547b18cd20cfc76f824b1b622e0c9ca8fdb0f614e568478b50a72712640ab84cca7234e3c08a810f09994e3e0ab8499023d4e3602d821aa71717742fb538984ba096c9615387859a4514216938586ea1312106c0fb04194dde6d8824b26ed4e0e22c86830c6506862d481a0a703171460f537f88b219f43004edf8c7e3b7a329c1270ca54df600f821aa6f718f48478cab1ce61bb43cc93799c9e331a9bbcb83211e2dfa06dc02501b6099a9bace5f0d6a1cfa166c515059a3a023fbc7f722c14dce2a585df0b814dc61a28be0a6df079c2ba536d84ce036c01a536b8abe12aa9b4c39f0ae94d561d084588fff1ffc34b5333875a4b1e1098574a3930e7c20342cd9cce0b3276ec7db14a1399e3508e669cdb45641794db78196029c6db4e678a2a14f26d8c6370c762dc2166c1830842092c04e840f059a39b433f89691c4a43dc93891c91b62399c34e8edd177e32cc6038e5f068a1a643e4875303f20d6416282989dbb04ac999812b17b22f6c76e87d90e664b1a76ec64522c2133c5d491211db94b1e17982db0625399e207824b1b622cfc5c18b3104961a745c38b85068a1914192874510061a5c2ef8b810a9a4b1a6d8cdb10c7a4d548478bd31cce32aa9aaccaf17ae399e095933292d31454211809d12d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1724658941b8cbe505aa0cc65f15fe2c0c58285c5282f19148465273a4e61802940d2810c01387e28a86691c3d45de173830e90d319a43d8937f0a2a02749cd88691c3e19a48bb53f9a2da2e128e4d0fd098912a632f863b0cde1d9c39d878d095145de173864122ed387e1cf84590ade492c31791c900d6387a9f9c39f240f1164925840c8fa70b9c32086690fa545de24a84c5244643f23e9c54d26021f4c27b86329c3f19041cf84590ade15dc31680531c3d3ace31d92069bf7151c2e2886506f611642fb8601013e177416285b91d6609e25a4c0ff0bf521a69bf87b1169221a46fd851522ee4fcc10385cd27f214f409582f70a1a18ec39d866f0cbe33ca9fcc6a10d3a33c29f9cb250d3a14f4589517799fa1a7429e8ce49bf704ac28685151f42134c3688dfb143d21a63d8937f169221a4286863b081e505c84782cd049617742fb86610c7614342e286ad0f2614549fc93f30306081c8138865013e45daa0bc6610256143431d941715ba1724356915914d607fc17b541785ce103c8b786610c7614342e4866f0de61ab48ac812b05ee0bcc30c8ebf049609bc1358e732222060c1a1833c90d34dfc5a486610256143431d8869282b171435691590fb61e2c9f8c2f705e6186c30784ab0aba1942434c40f0f624dfc5a488690a2a2b6e29e941490d31a8433f86610256143431d82e7282a171484782cd0d5a024c12582a922b24fe419a93f103060d0c81380eb15b61434095863b0cc21714356915927e2074c58b886905ee44442f1820523455056095850d1f42134c6fd8a1a96932d2428a94150d422e0aa0ac53d17054d5620793e4a3630f442624b49a3624d525a1cb4316914fd62d38deaa6ab145420793f526a947e60ea89d895a347e456853f58a1a4fd2a09cb870bbe2e029aac53d16fd46c67cd869d0d42143431d851527361084211809d081e2dfc2e2908f059a1ab4125879327f213dc5c2867f05ce092c19a83511b2a171435086790cd22e1c44b85df23622e043198555006a029422c935528230dec5a785a7252d4a462ee9290a8030284a0053958c8e4e52a07c37b0c7a197c3a687d9211a100c52883f3188d50361bd86370e9a1f64846865107e6100c6214a3d8c8a19442d48a3ca81709e4a04c5dd280f0b142fd54058566040416c54038716171c31d87670d5a423c3bc8793088a09bc6fc54018c76081c1c58613088a0bd43bb86150e5d4ffe32f931ba63619ba57bd3dd025618ec57b8b1b164e0e2c32f87670f1a12ac24484c4a7fb198457c8c9f192e17249fdc72f0f764faa9fcc67d0cfe20a29fbc1f926014f5e06893d6a7eb18ec9f253f38d421a7458a53b7a76e409a9f7c63b0cde1cec29b93eea7e3081c17b53ef82560bdc1038c84a7b317149ec4db78066007c6db53ed81c6034498853eb8a96177c2dc53e98d422b1a9f3c5c90b8e2b029f2d38b05994f869e586610c761d9c16687790bba4f841c5844501422b3c9f1c69d0bed4f865b18e971dbd4f0631d8b6527820b342ee858ea7bf1b445bf53dda7ba17342e58af6a7bb2c6c2e78c90a7b317242e38af2a05740ac13053d78d3a038c988c2d927394a863688ce6a4c3441413b5141a78a25ca7cec63b159a2e2c5b085cf071602843b38779088936de1bb836926211ec68a0842108464a84281939b067e36dc414818f0da2143419f809d126e1ec213ec27d0bf536de9eb9141013a4a84281833f2736108c12e8db70da2096c210809d126e039493083531f394f5e28692a0a7a71434638c50f18e14506334833f2542140c76f840f27a614349ea93d927ae19a419f85031dbe19b42878c7118f24ed43128641066a31cc1a1854722821a843ec87e30f7a1d642dc885106b14f6e02980aca7a74a84207824b0cd20cfc2818edf0a1a4f549e993d98a1e31da9ebc50f17f54f562878c74a7a719a419f85031dbe143c6388c79276a19046398be30f7e1f6c8a0d14114a14f462e2866ea79f496417a53cd840a29c29e5c5c70b8a2d72254c4ad09520dec30d82f503f215da5a1c5df16854f263b3861305e61e349e3c61b09554f162e385c519094f0e2e385c519254f065ae8b5f277f177c16653bd813a4a342b7857706ee084c01a4fdf9fbe067c7c553bb8c7604ac75f86171db94ee62a685710ade084c1b4912f084d4ede0c18e80a76b1a842888e78a73b11d42fe539b893a064427d53958b361942309c7390e761e34337861309554e1e2e58f90a7072d745c5902317114dfe7da937b892a1312817d02f09554dde94e93770716172c095863d095a1e343b3865f1f4234229bbd17f19354a8624a80b5253f3ed4262517f82563e82846c63d1ca9408e2e393949f4349049ce45bd8b7a3e8484785dd0a86152c2c78b889f3319a417391808b7b3e642de4fb586de11c42134fa19f323afa7cec4fb0c624afa7ccc5c7253a2d7245fc5df23892296201804f0815201e23a85f0816b02d44039145067e22fc452427d813a11d4161827c9b8745149c948a5816a0cfc4528dc29f2f46f42bb4e6b832a370a47fc5c50e9922fe070842d06ea23fc45f4e678306139a6cac2e712730d4c19a48ff8396133245fcfa10671229640391452726065244ec1c70329202640d88fe900f02d428a833f105213dc811809d016a108428a833f1052063c0c884230f63359c13e84470522) (q (ReplayFast.packedGroup 6 0x12a428682e5016a02c40578bcd0a1a18ec20782f527ca456c67342f582561984286863b0cfe1a7467385c5211e1ab43f4824b22b21e6458a820705ea0b6c89c81831c9e3332254c50d05ca02d4058812b015e103c52484a90bba11d421683751b6e1eac4038bcd00621984286863b161e17244b887e904961ee44b993eb0d0a3e6467144a9815e451428680b102560b9405a8a490cc218ec2078a371b6e10b407180d101c24fb489f867d0cfe1a845648acb0b921fa425487b9099e4fac9f98c56959704ac58885df159609846e18e6a959700740178139015606547ef4ac98cc2143431d8b170b921fa49dd8799049639ac17791390306393c6674a498cc218eca0a4a37881e1eac2fb497385ce44e46ca8194915b172456e4807841233a23d5c6610a1a18ec33f86a105ce2c3c2e487e90f321eac125913903064de23d5c50d12e50b9605784290856038c019803105ca098407080d101c639ac2dec67f26210b9605780b1085211d4215803101c20cfc735836906ee0b9429ec6a10bed0b96207856f0a1a092c8a04187824e278a058c50d015e061c05880b505c90e0e939880685cb1984286863b081e28dc3f487b905ca292416685dd0bee1a8434e8b8485cb45142078db7085a11d49eb913f17324fac5c840b1885210ac018847501c2143431d91450cd2103c05882e50ab22b2c1258e6b0d160cfc9f042e5885210ac1c184750cc2451420787e905ca1ee43d543839b6e4f5c5c642e5885600c4019842908ea03848a2840f067e39ac12585bd20464f8c9dc8b908413146429e41878cc2143431d80af228a0c642078ac90b8a2bdc05a908f059a17740c3824d0a1a18ec3f487990bee19fc3508208849b18bc2c74209849644e40c18e4f16e9061e28685c50cc218ec3f487b9059a2b440c393eb17021a849c541878a1a18ec847824d0b8a19843f487990d5a1e4c049854716fa22b45c9848b1c9e191c2cd910d030e1d0c94b82e504120e0c00a4af7881e10a421580e108ea00c4565824b15b73a5c7354acb8a1a4a72564c6610a1a18ec0579145081e21a405a8a370fd21ee45248db7085a11d49f6913f0d422b249f58b80959336dc21693ed0d422e1a524cbcd16fd28de2e487d31b6e10b49f493ec90d310ac1ba87b1a28a13123d5cb6516ba4fac89f8b5e816318ec2e393cb27ce2d945ac913f067e2d7c3d5824b1cd502be05787b10d0e02c4414c6d1195d1c762ee85fa816302c4330863d0f6217542e980af0ba21a242e1840f105221a4103871d0ba62fec33085d31506081c31e85d30b860b2c74e866f1bf631c2434c63d0ba617442ea840f160e2bb428782cd1602177451b482995fe3024330863d18e6143c3f487b922e207fc548471d8a1e028439782cd0dba502a058c7b10baa174c0578fb50ba2170c2078f9b16de2dac058916d16e102c62a3863915862d5c050850f0d5a1cbc3c98777252a11145a6837b080502be3d885d31f6a103c05785d30ba2175434385c30a1a18ec05881b102561c74103882927fe3272414c12b0a1a500238ec50d15ed06c62868f9b1f3902c62868c9119fe2e2c58d80a10cbe4eda057cac910d229243d885d50ba602c405786890d0e170c050812b0a16198431d939b081e1cbc81386dd0eee060c22184fb105206c407c837504961c7c38e8427204609d413b813908b64b147b94ac990d229243d885d30ba21a1c33d85c30a1a19849f74a4994922b243d888690b8604ac1c5850b0cc218ec9e44ac98f6217542e986870cf614ec5784a498f62175443486870ba219ec56d916e90d3292443486610f62103c5658ac90ba63ed42e8840f0a1a4f049528a369597174434393de94932924434c8690f61292633087b10ba617442078b89081e1ec456586610ba617442e1854b0b721efc3dd87931c3e446c5648a489c3f18ec5ae850b0e5d2b2e2e985d1159537ee343867b0a6d2b2e3308acb0bbe2e265af8ac917112b2e3308b65171e2b26285940290d3174c2e885d50d0219a42078ac915820e2c1738869146e11d4952842706ea18ca51bc5d31f6a17542c7859706ee08bc21380d111f30b642fd48698baa174456485470ba62b042e18ad1159616e43df87932656167c51b47d38b8a172456447b1a6fe1454368916d1bf621a49038cb319621ec457e8caf013a1ec49bf85152736387c21185c90fa619fc47c893703f218041628e9d0fc6294462085ad151d3a76391873b277d24de2bb8571075a3a723e9c423126e1efc3ed8a5118821f4c2d08cac926f103c3208669013a4fac49b8cad0a9a4c042b7805b092a45aa8b8c63d0cde1d6439d82f10c320b6c75f85b90496177419a85fb068645c2903c86916d137ee9bf85150da221a49bf85150f6219a42078cb3240e37ec76f53bf84f24a460d382f69bf72da46fd941896032bfc9df8b009bf71a743368caf19562bf410385471bf64a4474b5419995e18f434e865f15fa172439787b31956505e1038dfaa40f1ec49bf886919662da4903866d195e32ac6588afd040e151c32294192215496692c82f6a40f32bc31e941715fa197c28a85c90e5e1ecca0e8cb9040e1d0c432837b07e6481c624541d8c7a197c2e486ad0fb619143289419995616a45475417a82e32ac6588afd040e19148b087d90e6606a417b54178cbe5064a0e8cb719821734a0b541da832) (ReplayFast.packedGroup 6 0x171c5ad40b1815e09f405885130f5a111c40486d1162a309410381a903560bdc39b86dd25162aa27ccc6d11d49202628992a0888f02bc13e851301621eb440485130da22c5410385c50c7a144c24786610d5a45643c98446901302bc28980b125411eb63688b84816302bc289939b04fa02c43d6848f10123b5425983ab1d4204c244bc1ff1545202628986d11011111e432844705ed20266fd850f15e2081c76a8f9d024249623d6c0af0a26202433693df015e123c289916309660eac368848f0a2612cc1bd854709f64e6c3218669013a103c44b8b4f26d6169c17692970f5a1ee42dc9345282520263688b6e816309f40578f991012123c8b180b095af169c1038ad6915b171445640b18c6e123c2898661081e3f6c3568793016212cc1bd929710ca169c103853915c902c628986d10c6e123c28984fb030602c433087670de21ab48ac81ad05ee0bcc587861904de3afa7edc5130b8a17243688b0e901309f47cc80af0a261b449ec8637015e198435687670f261bc43bc88091f3b4f64289848f09660dec94b88650b52081c51f4809891e144c27d8183081e32144048b0e9f3309f43e980af091e144c27d8f990c6e144c33086ad0f264f7c3688513091e12cc8b194109f331f4c31b81830cc2103c36887670de21de457fcac716b620260508445035a111e1bd8121097109f657f80af0a26123c27d939b0842108c2ea8643276a0cfc0c7848f013a20248ae8d67088e0bb413e83349013458c4044edd85ce0d4419a4ea58a1e322a403c80719e93a760908ed494e34f343a185a914e1387e2878a849bf7143c6424b8b8a1e32325b7c50f16b52c062878b5c95ff02bc434cfb5091e1312220c513091e02d602d8057097102c609084b4815f02c422080af016a2c0417286a1195d20a68ba81831d4902d643485d3016211040578ca51052142405a8afe905302c42208cb716022dbc66080af19862c0c2e68207194a198c8a28b8b0a0620a25c5c6450c7a1ab48ac879305e21864a078566960302c422080af194a14245808868959717446db444195962e2c2e98441015e2bfe9eb8aff0859370e2e482cb22212b2e5c585d308821a7431f8acb1cf130162e893e2971702bc220842b15ff0dd41bb8afe96d732a42838c78960f171c2e28c7295ff18fc33482e70c652b7656e826095a314246504ac9a80e4442359c6b30ca11106057844115a217443508ac895a302bc0588b6b08822bfc5838ad119612c1e2e891450a9a44fc2b78475073210b2568cb07016202bc8a2840f171619b465693eb0f7e1f6c52885a115a231025c5c5d10c7a1984058840f016a2bf42e487e90f724fac6564b07816232ca57fc5d11f5e10aa51ec5c716bd110605880af147a30142848b070d4202bc5b5844115fe174c31e935495ff1a8421480e301a211d42fb93390bf528f622080af160e1a840588b6b147a329c57f85190a12174c2e2863d0cc202c4207872f16021ecca0b8b0495ff3314653863d228a103c214842b18ee11d41bb8507059a177c2c78cbc947b2dac22080af160e1a8405882090d42103c2148475147a140c29b4441815e2c1c35080b116d6198465d8cb915fe08243228ca30c7a4514207842b18e60da42838403283650343b386ad18861de43ed844107f2294257fc0b10b8619b42e385c915fe31ca583c0b116d602bc5838b8b19613656173833c9717328420791451716142431e82cd0bba3342638c5c522124a5a583c0b119552bfe05a8afe947b171431e86610fd21ab43dc87db0bee3a5c8b885d5040e28f45834b8b995a1714323859b0ca21f643de93eb19652b2656482e496d72dac5e68869815e21a25c4d38508552dae0588b6896bf4fac8d6851c963717343a642e58ba20b92580c5d301692bde8969296816302bc05886890baa174c21480e301c210ac018803304c239aa56ec55126dd2b461cf840285eb1cec17a4acb8a0602d2564c6410d420cfc73c8519085210ac070939d00620ddc1b48e6b04f615d2524c5050a16320a51bc5a3153525c62e487668f570d0c892451d8bbe192434a44a98402442a17ac60f05e106c60948fa0816302bc05882f5036236dc215842d08ea4f8c9f6867d0d422e0c678812b0a1a3e849f993a2836302c405782f50362143409587770a3a1eac5e6865f0c7612a458947ab979a33923bbc669085210ac07180e1006600c41308e6b0d0a0b9c958451d8c76337c67f8b270cc612a610385cd263506c620781b1179a2e0a17ac0b10a1a02bc0138669067e02d4214842b01c200cc018837706d239ac17a93bd0aea09ec9ce86a10a3a2e0c9d1917e85eb02bc19f850d016a10ac018842901c6038473580b1032a00cc31d91450cd20bd4254851d0d424e741628fdb0cbe326c67e8c310b964e64888451d8a3a3b7c67844a9881e02bc058850d016a10a423a82f50cbe12a419f842b00620384735824b06d2451429e864b19ca4ddc20193a28953143431d8b7916c22e2c24585cb07161ab43f4872f0f161e643bb84ab1c9e068c22242f58a1a18ec66f8cff172e3274331848b0256172c1c58eda85cb36dc9f6842c8163143417280b50162198431d80af228a103c25482f51b6e10b4070847527ae4fb489f867f0d421eac58a85c90fd21ee4403d3eb19d91eae095850d19c22ca424585c91dba092c9c98e6a85eb))) (q (ReplayFast.packedGroup 6 0x2a9a5b0c5cf16c144be19b833901364492895c09901360ce2892c2ed05de00d2886c63d225539a63f18e68a2130ac4130473d866a1cf4319508f8fd21e6487f50238a96177c89e91c49fb73f6c2e385c915f13f6e59285cf19353e7696986969f3307fc1784f978aa2153495b4f9185ce44ea736c5d7274137c60f582149b6f197c3318cde99330d0c8884b898cd200d4176934495ff0da42154ad79932182430a926690d329443bbd10b0fb2186497446b38c1e4b622dec3430d65036e05780db091a1ec2249c1211d69036e05785130da245b406d44478baa39e206dc0af01b621a2195c5d10aed036e01380af091e144c27d939b15fe123c289916322e6174c6798cf119ca31642d384b30c8a19443ec87af0842108c24786430cd202741bd83ab089200d417680db034233aa06dc5451f2215942e681f916260cfc8ae8296804f009c05780db228a2e2432185d30a360cac216837526d9036e057848f01b64a7a195c69d1cf24f5a06dc0af004e123c28984fb0c861a7433485d30d1a0cac8b1939b10120eac06d42e5840e081451f40db891e190c04e92d7268a123c8e440b1856617e2013c0af1fb602c406d842905ca0cfc215803101c2009c20781a91cd6092c223929d19cd111e05880db085211d417280e1085600c419f8e6b0baa0da41bb8375015e15d413d85fd0cfa12ca172c0b10eee036e01380db170906862aa863281b702bc28d85d3004e02c40d08493067e036c22382e51f2d124e0d4863d0ba6103c166929d0bba092c2de8491092610b407180d101c239ac33f82d90bf925ce28d84b28b7b103c0d4929d049618f416685dd0b8a198435687930b7a0dec43287ad840e081452245bd8a36174c25c89730cfe11646f885fc834302c405785d31b6e0682172c3a91cd906a62848ccc834302bc01380b105ca339a013c0af1fb6068405880270b7a06a42a385c5067e10ac018842901c218dc2078e6715ad06a605780b10342009c214842b00620dd41b485bd0f5a0cfc0708e6b035217542158369006200cc7cc93b916fd3e661258637081e4e0c12585d5081e4eb23d6c503096516f60588777004f02c4013802f006610b407085bd067e097473545bd8162009c019842d08ea038401780af03421eb431b840f05ca399c3e98b7f0a8e3a5c56b4027815e02c42e985bd01b6174c28d809d004e4ebc87a8f991cda12ca7ccc5d30a36027401393af21ea0cfc1d48f97897225ce1738973022244e2538d139066e0aec13045bd881e02bc0d080b10f5a399c1728b7f253a092c31b82cd0ba6009c53884910926408c216897306a203442de4a7185ce177428d84b307564dac5384e678a122dd264cc6371931398634385f695930cfc735489d8b4e298a223c6310926408c44e833a834318dc058840f088e17142a381a1085210ac0708f9900622b2419f8ad79cd6092c75f4ac9816206843bb4a719d2e44e2403c6371cc1068605787ad015e111c058851b0a8e17142ac86370cc2103c7cb8ebf059a092c2ee88071cda17ec1628ac914e219140d08a6894e318dc5384ac98c6e12cc88883432045201e20786371f2e0b342ee86610b8a1ab43c985471f3a201c2468ac906f60e742b08ad70acd2b2628d85d308b212e40288b490155201e322840f0c6e0b342ee86610b8a1d9c3cf85471d7e092c8a2880715923a5c1a186931cce0ce2811c6310922124c915833c9f3b103c31b82cd0bba1714330872f0f76309c58b82071d2e45c27cbc5470b8a1424667864503422a6a403c51b0ba62c24103910b0b4e201c6264447816202bc223842908563e747cb4fdb8a2e1b427cec5d506d20dd423a939109653e6628185090a1e1b4463d4f978eee111e05785d3088e36de06d8db725fa39b619f85d306d21124216829701c24d8c7354db78ba6146c9d7833f004e02741d484591f2e0a4410890f50965201e1ce84592496101a223c0af0f5a111c8a2840f05ca33a440385c9161d201e31b86610e5e1eec9f588070b72150c56ec66905ce37a2403c5dd19a2338a3d6c51b0da1111e057851b0a120b943688cc685cb146c2e982e5075236dc33f8459085a038c06880e115ba02ac00d8e6a84fb01641da40b1815e144c9cd80b1088e1eb43688f99170a39b413e863d081e19844038c8a9cdb18f47da85d10cc2103c6db842708ea44fc9fe88078b8e1fa43dc88068f5b02bc57f80b0888f02c4057844715fe02bc289939b0da23ed42e8840f1cda36dc2138475171644fc3d64e6d881e09f45c587ad8cda144c247850f190e4fac3df87db0f5a294264cd08d0d5a183c7364447816202bc2238aff87522026247851309651eae2e89292888f02bc2478513273613ec05881830cc2111c3d586370ba2144c24786ad22b220246db842709663b541d78121225e0bdc2a881f90ae1202631b87670de21ab48ac85d10a26123c19f84b31daa0ebc1b48121084e0bdc0d6912f03f2027c12e82968f5717242e380af0a261b4457885c7015e144c9cd848f081e0cfc13e86dd191a321c3d586510f5b168425983a3186d1eae2ef87d90fae1ef487c9373238a092c3d546dd8c8a191c64c4447815e123c289939b09f61b4431b80b1030606a4223427d8ba209f2223c661081e1d9c3f486f10ef21ee457f85d1081e2e1c9f58b8104fb4c0410893b88357154410885708353) (q (ReplayFast.packedGroup 6 0xefaa44c4a50719463e8c78752a693144c9a440f381e601d29afc0f1027e00ec9af5309a6120c4a8b2d16509d54c261a187f6a31f1a644c0c2dd064525ee2c0918e92df0e8c97148e3827205ea45ec62f061d210e42188bd22da25ea45ed30912de01a40338981234e147c9878343117a238a984d4890b524c22a44c06b00d2165c2ee89810fba0d0c035806900ce16543178312a90f17441d19292a79716349944e0788be381a2dcc5c50b714cce28d93ca95a3143456852978bb64cca757c5c5252d35f62eb8eae84e3073c6be40ed81da09c2a2bc51128ad06ae2ec81aaa8a7197ca294beb8cbe2faa8dac63d2369521634f9384a60f45140a049f7855e27da3e8c6390fa1114e02f930688a3114c34384509c6b0fc401f80728f9f058c70383e522621f3c00880031c69471e04891c6a90701348b54b1b8c722c6aa40c5070d5951fe09584eaa74701641d95281a50217da7f0d3a3195d3ea67f081a71f5151f6027808888af025c04e8456a8f7026404e84fea8f3055c97f547782ae13247b384c6a8eb055c1875473a8264d32a38c1531d4218c4186546f87aa17b42c7546d8a9e0e6c2b74bf58aee15c42a783b292032fd42ef8bf6903b207426a8900a8d718bc1865469891612aa82ac3452221414e0e78354a0a341448299054a8c7518c14a5467a1ea506aa32d2710b22518e2f78266a8c315fc53d4fcba3863f2aa2fc55116c15176a0785fca8b72da42538b74a8b30a5c14c82d504cd09ce1278272a8af14ac7405345a09e3efc1379080a33312349a246fba3321beaa2ac2dd288d4c9e99384eaa83f07fca0f4beb8cca19845f554538cc619945e85451849635ca825c099013644e2823c34522813e9e7d3904b04da411a86bd0d72189513ea0785fa9fa302747e8544d8a6a2344a25c1cf066d512633f85f8a87f199ca1f5447868a0c8a829c69320a5511637d91990281510e0bb8316a1b3032406a82d8a1af435c34990d8a8830c2c8e28316a87f504ca1d543d8562098aa1dc4950c6550e61c884fca86f016c2b74c45988a133ca1acc570b4629daa19d1931bc550c6a078dcca6df18bc0f4936e9c9700bc7254fd186d200d2784cba9099e2efa77dcf091fa23beaa17d233285b00243474f0982ba05a4784542b8576099aa14d1f30281509e1ba84249b6318f46d8542582a645e41869423857e08c2a10c2c30be13d9e23b83d68f9b3d9c84e90210f9a41daa0fd1410eaa1cfaa0ed0b70d2642eaa0dd4130c654b3e2e782789e773cec78e92cf207d50660e784caa82f0bec264541385d2504aa0ac14b02f5503e06780d10be13ceea078f3aa8270bac01a54118be217ea994c2c1046145ee8bd8140a2c7458c62050fb8c8a43ea5a2c64526511cd639f85c70e6913462688cb096872d0c5a2540f847e08cc794540d9e96425c11c906ca8174a34a01c49905d618ca9feccf527fa32caa00d35d0a6a073418953ff829e05ea9fec4cf18b90c861a283209e77416c9678f3aa7ef044c08a8632a72711ec23c9392a7e70bac18553e9a7d2416c11e8f3a8d6b1cfc1a286b492df210c2d1896ea4a7494c52853ef8a5e4fb60ac84cca2bb1944528915ca7d308ec1228f288ffb1ff49774b6b8a5e14e2524ca4916d5107e8918e43083e44a2501d3e9099e134c50153e9988e135450853e787122bda9f2c48b0a0a4c42434c20710d14f8e50b850714114f8618b830e8b73151c2dc53df8cbe198466153cf87164f3a988d3110fd14f769c18278a7af147c36853cf871230f2432c207279e2192847c6610a0e423a359c6b30ac54f3631993438aa64d0a9e5c5d3073a113a9d0c5c50cc218e410386ad22b21e4c9d053c989a626f26afc05b1abd4f0630d84e4a77717349dd4e558c7239529dec48b10531f643eb879b21f220a427244a98a8e171425447f78c8a1fda9ddc639040e1ab49cdc79322b20bdc17881210c324e6c25c53b980b634f2254c5a909514ede1e88402a76b174c22c53af8b9a17145924e55840e39529d6c59b0b522a929d0c865094a0bda9cec7bd081e2f8a542ca850a0e2a6a9cdc37b0acd4e6693b86f512b13b7e2e98edea71718f44ef860f221947a633491e914e14e1618a865895ef198457b53838e461ed296cc2011361491e96c9246a44b1cbc2a39224852701ac149537f83fe2a1a896d3d927b91d0e31c87429bf3198431d912d1bf14de626384c908ee14d29bbc051026d4dbe2b7916180b6085239ec6690e7925c63308970a1f7458487d8696a6db11cc214536b892e18ca9aac18323594c463cc84e498ff198c3308c7ea5a707fc55052a1a51a15ba94fc3150cb5462e02d918b07651a563a687fb0d294a5632f86611a11499e2398426a4571534903471387a2102a354c1df0d521c4c6d7510983ce44220d8c4d303611a8e351875d071d488e2a68572a40f0f442c751c98ba24c025b0c5d10ae12c0e2e893f695db2bb42e785c716052bb663a85c915d92b369f38b61159947160a98312a35b122c87f51718cc619846654e698c82488a6dbc6611b6d3956734873b05e218543078e5495e345c42e385c915e145c664485cf1625311662285a10b4629d2268c4d1144145be267916389a627f2622cc450b5a2a4a268c4d118b545763238b92a2830b2c1ac513d970a2d3c2678b68a277449419a4b798cc619845bc4aa78c6e) (ReplayFast.packedGroup 6 0x545633e915a9e1b0064015821b013602641a288eb110220cc1028f0c834b06942784f198132026c6ca88cf1322006401588571156086c1028f1f1e1b3c3418e8f189eab026c04c833f06713c4e4a68991013a00b400c893107720e2c2088f549ddf02647898097033e3bbaa89c02d003224c41dc84112a23223c4b1550f892a140249bc5d7126d5436345867f0d120e7c22c8577237a34da9c4c5a9040a4e2452853258a360ea49928d7caa1719842e3850f0e9954262868bbea96b00c424d8e47296a13e2a83c66d28e716a4a3955058a1214345de54ff8a122f1a89dc33f225e097489d512f806a064489752c78bb20ebc9635383852e03fc056412385c2048c1794d259a8e349476652e9863604fc6ed45678b9a09e49c18566a09b0fdc1fe83eb1d3e53fc7564eb7898e11dc264461f8d06187c1c8809901c934961f28eb694234ba430c8564941b0f3426449fb8b961aca4eac4c30809225e22f83c49033292c5bf8201158d0b961728897161d128e30c82f086370c6c09084a30fa3054c0bd44a3863620ec34186790c46128c2528e891d4e05d42a087d1080213223e8c63f0c8604ac89e44a3a9ee128c41d8e270636056c41d87d107b23a240ba8ddf027e1b8c3cb84d88fa31904026821b03ce085c34286810e321c1c14a45378c46132218dc16b0635128e320864319562a3c1028b6886370c6c31f86430943284c09589e0863720ec32086250d0a190c4fd89d513b6276425284a10946133c4e989e30a6e191428f852b13ae20644ee8a51261e1f443ec88290f36273c18d84e493f720ec506812b0c8626e410286832a0a0dec5088a0f103227eca7b904c9423190c69285c5142154163218a150c8a31c45084a0d8c82190c50645378d0619e429b54278b9a509aa81c6230a6654060ac84c6a9ff016c54954fd82563102a7dc449077153e607a8e34a5b710bc3664d1581b613e257bc5c515ed32d60958cb0929319e434085f724e62524311912701ca11e42624a938c82190c68a4a4f93c2081c514496d89a628724a4c62325b524f623c840a907720ec49e8949099e20ec320896d0256293440c859b149d25b60958a46929324f441d863f0256294a49ec83b127a167c2d485ab129225b454988198c420f442c78623098a11ec26481cd0cf21a042f794fb10312a4e31f8a2d02522e424b6c83b0b3e16a42d589490c7e25b40958b9092db188c1e894e6929318fc0958b52927b20ec320863f127a133c4a4493d9076190431f893d129304ac5c6493d9076190432184d3127a43c42d1864107a253dc671493d8c82190c8788623098a24f4264481980ce190c0728153103124f60e680670d06190433c86810816150450d896d0102449a41dc6410c4219e431f86430d02188c41d8949128232e449e85a30b5a32d462194f929f9252631086790c7e190c34086230b3e16a42d58cbd12922534a7f8c489077190431086790c7e190c340862310762a4441e8a970b4e166c53a8a9329ff0f44a7ec4c90b1e13140e6847b0bde0394a7dc6010202102aa7cc6410c86310c1e88cb4a9ef1a0c33c8540a9eb0814929473d866613cc39e54f38222221aa78c50d221913c6332911086eb0dd4278842ca9df4d1c27c5427840e1aca826d04d099e509aa76c25d0675356e00e8d5a8167014405954dba9b63ad2a39c2050d65512e2ec8570a84f12cc505505da8e600d2826c4cf091a282a820c1c928953cfe24a94269e5f145427c4f219e5e3cfc7904f2f9e5e08e411a904c9e5f410411f905c85bf0b7c1794233848208cc79754eb83ca3902434c6450b9a21a2a74c48d29cf054c26454e58a220652a71c6870d160a52a70d42906d20502a6fc48d1d41537675c851729b7016425954d98bae15daa6bc111022a13ea7cac1a71f2908a61558228a063024c0489030a5c300fc1af843725c243b2a6ac26f086e2b8a876c0e900e91b5e0da80f90dad437615e8266a0eb41d48279097046641b283ad075048208dc82d5075a09208ec81f50738c7614343a65071a0e241cc86d858121d941c686e90710af641d286ec57f0afa4372a69c19d034e35627eacfd51ee5482690488b89fab067c7ea4f95833a3e52a68cab114a6081c52254cf83fe08045c654cd809a37c2a65c99110ee081c45554c9848a01e280bc03d00e53c06780816d02c6405aa63c1ef046153160178130a98700b41da54c1a3da097aa5fc47309ea4acaa5ec4dd032952ee15091caa9730d8423283c0a96f00e403954b1803652c2a5ac1c9032552ce39587f0a717197c9c554b180620ed2a57c04d04360854a56c5d90add52ae0259142a953012c09b54a7984e075451154a587c211fa3bbc15303011ace3bb860b0d651dde3bb86509a4b191c69254a3825614347d04ad38e7e2b4a571cae314752bd622e848095c745b457c85a30b5216b457a8af315c649261e8854d0f5647241d392490b291a7e34f915aa943154c1e9859486ef18b427d84ff06ee499aa4fc4730849527631884c6a937126426454998a121d323d8d1290f61525e02d8fd0a44b18e4912549580ce44bc08b8034a1d3119c230846f21d1524e2c0857d21594f0e9e18cfd0b96326a694cd290ff100561af80470029074602e81d0a923026c04b828f10554bd60e092f4a57b11ac95e548f88be4af2a46c09b05720392a45c46506c2)))) (q (q (ReplayFast.packedGroup 6 0x844478637003200ac8e481f9130e0854330891d1fae1abc4b185b3025649543e488b8930f25dc4c2c511128521f6322869706860d1419c887c9283261c3578fd7111e00842d985b5130a25042d4883c930b198404e809920e61fec24a94570a02147c97789848673027404d809906720cf4345863109fd264609594f088af175c22b49878042262c2d488528ee71dcc010491d8a1a143c48e924d12752496284925f249a254a357c09d012e02643578dd5124925c601480190261258e4928fd701ae035404b80990cc216d42d98fdf0d5a456417b81f9239217c2492c09d012e02643578fdc88af146c1d48456917722ec45a841111952486490850712a52456010882b0b52168c43691c910dd242601089250b5220e2450c021121216a441b4821842a47223bcc92b108e2b8a3b9c8eb0b5220ca3b2c3a31c011d5e04e8097073e114235ac5d30bed00868b6802112fd13b633380d701a6027404c943888870a9c8cd40218d3e493449880210a16141c27640218eae1ad443b924d12622694010809907a2515c48a89630822171c455863d014225c43bc844307de111235ad24d1262269404c9457135a23cc2e380d30052026c4b185070d6a2b2446746b5868a1ad2166c63905991d5e06b899b10ae167c35089910ba24a0239ac345230d17fe12785fe8e4300e42d790ed0f521b0a35ac8ab0cca18f404b809b09e2495416281f9051d00868b6802089af08f412282432079008601088570486091411e80d50192006404d802b0132135c4678d950f920b6410a903d05fa412226bc8570042090c12288f311561cfc399875309ae1ad499d89ac8d6b0c741ac44d78d6a26b2123d2132915008606a802b0042091c26b82310ba2187c390916d1336215c46785a5122a36e43b2875720ea07e44d285d1012e006404d802b1156085431e82952a1a3a9439a89308ecb008412384d722da266c42b85d10c3e00ac06a82310ee608cc450465985ce412a30fc0d7013602646ca82e72842512489c44d7848e135c30f869d0cb20c543b288ed03aa20823b2c019005204c401580d504621d923e4c09b01321f2226bc0d50192026c04c82d909ae233c3e4c2e70675135e3e48857058a091c47980d51156135c4cd802b046202644c39063206608dc18e8d6b0e7d261e06b80d50af615fc2f8906e8f93215c123802101aa266c2d28915005608c401480190eae1f249368138911707e492a47c9848e266c3b2c09701323ba477a87c88eaf032404b80991a921f242bf922f033a3f5226bc247133600ac06a82310192026c445925720b215fc83e4247804247240fc854d0b2a135c1628221013602643b28857115623cc123870b0e1a1ccc3ab873f06b2233c1a18d948ecb44fc2fa915a89af135c8e481f924721d948b688a181aa034c1aa8097119e26b445588f3068a4cec0cf8eec89af135c00c8097013600ac2e891c91dc619fc14a821489af187c4d280c90032021c73689310b8e1eac1d189ad129a18ec28584d7058a026c04c8d95119e2694330905511e5222e79a857f1e491f269798ef88ecb025c04d85d90ec91dce79e857f1e4d1d9619f8294834b3dc42ae8f7c804300840d2861f8192006494f91e08bff177c84344edaa2225320d2c9910c7226942e281a509af23cc1a18857135a197c06a80d30192026c04c835505ce412c19d86890cfe0b6443b8db91a6e0b2c7529110834b269442b89ad1322025c04d80991b2a233c4798345243e06941478877059608041279044834b23cc42b82c5119e26942e28639012e22ac1028fa5034a1f22010c02101aa034c26b84ed133e231c1aa88ed068a035400c802b0462213410d8f2b046e3c7a276c4d700423bbc2bf84ed0b3e0354069802b06aa08c442d882f1e1a3caa276c0d501a600ac4ca88c506aa23ac1a282311e55135e0108eef01aa006404d802b01320b9c19d821d09ae15fc276886d24a208c478b44ed9dde15fc00c802b043a00842cf80d5005608c4416882b040e3c5a26bc0190056026c04c82e70676087406a80c9130e228443782070462213416c841d91163c5a010c0210bfe107409e931d0b2a3c6417e865b1322215c2d5840b1229008604e80992a1e3c6426b866701ae035406980210192027404c83910c3e1a2c27680d501a61d94317904b06a91d962ca83030c65135e04e80990a2213fc316859505fa102c35086591322215c2d58914883b15e4777841d09ae17fc44784dd013a3c1c1b08465012e3b9c0168019013212541e38e470eca0ee437a930d1e0517fe26b80d701a614d4a8b92d5249a3bf226bcf191dde035c0698097005a006404c84bf0bfe14d4a8b89630ee6493477e849f09660ed417f83d909ae3c5477844d7813a135c3c891d729163d1277ec94d13223bbc0168019077224c4204838b122a0f9c7ac47738a32145c78989a48bff027404c920b28ae19f48ad897e883b3c6404e809b013210747888f371dfe3ce42708772883b107478c85ff013a0bfc7a245ff9e323bbc2ff8773813a026417f83090b2a18b4280865b12c517fe1b084650af202641e3876b23660c242ff8f0f09c23cb220eceef1e160274783836101323bf423584e1012e3b9c2bc8773083a105c217843722da544c781477388d64c143b94f19a2da3c62a8dd2130781546693e86d6aa2f035c069869f0a69) (q (ReplayFast.packedGroup 6 0xf40a5817f1bb602dc91991310d7e20e403b82431dad02de06080b7037e37dc74982fd1c7921f60a4806d004600a4311831b10a64ffc0a68eb71acd214e31f83171b2d20be4d8812b13711bfe07a8ddc87930c6c6cb414985ae006c37f808710fa008c01486210cf20b542ea85f7079217b4072926f0cf217dc0a486230b1a13221e4c2d505ae006c43e86ff005e189411883c902960c3c6e9882e87930b5401782310cf2175416b801b10fa17dc3209363004600a4312862311020f24704857f1c2a11e40728151098e073c8e243c985aa00bc11888810baa0b5c00d887d0dfe0f243128885061e374c429857f1c7a222618d8d8c90a73ac418d8da0879300bc11886790bee056c01180290c4611e40728151098e073c42981c91a9237247188e711bde077411b83c891030b5433c85d505ae006c43e86ff0bee021c3209363004600a4311888908f2100407294f702a2131c4298d491c2239d42ae888091130b5c00d887d0dfe14dc442c25102ea045c6f7819d1b2d22063208ce28dff1bfc69d485b9a7e0c6c68b46ff8dfe0b5c00d887d02b6041442d810f0222346468d81b924661b8c3c2888101f2121a440c03100361904321888090b70b5c2ea885310b5220621783b91a6610ec0568d1290b7345c00d887d02b6350c3f9877f2402216a43ed1e11099216e082819d10b637bc08b8f051b91216e31f831702964ba2429c0230052189433c8623224e07340e4811e90730b5c1ec86ff10a620e47668e9f1d5a0fac26f8d3a9077480c8fe82969073216c010883b10a61bfc1ec86830c821a1433c864305ae0b542ea85f71a763a7c82683b110660a5c41c845490db0c5c186485b8dfe3b32429c85307ea0fdc76b48538dfe20ec69d484d8c7e0c5c69648498066007c737483d8c7e056c18b8e8290770f6416b80870096013c417883d1b3e20ec751483d87b20b5c043804b105e0fcc043804b0e3220de6ba81a71b5920be6da831b1dad1bfe37f83ef07da3b5a37fc3d90dfe1c6441788331d4e0ff4699483380aa2a4a417cd2507c60ff469a46ff8cf217542fb83d90d06190431286850c860b5c16a8833076220bc22a82970dfe0da423a86c5076e007441b826690731884312868500d611e41b38a9301ca4ad400e9465106f410406d48339d4e0fe4751482f8d06190432183b100b611541b483b6905b056c09a831702d2365a415c0f5202e38d47094821a336114c00883be8fcf1de4827906d046a3d2a3bcc779047a08dc78e4779a07e090c794433b8676071c19a4757a7d25032277c1c909de46a20c3c12b030d1ade9b782168d5f08dc11e8f228c3f26f40ea8a6889af14d427680e4883b3c8430f84d70839187e7908241048608dc79344f18202137e0278086843304ac9e3910c8043032406a82190ba21adc415826905b2008426f861f118d137e415821904d209ce00c802b10410086415826904321adc00c802b00422084476402181920354415826905b2008410c86b70d5e18dc26f85ad059621b413989110eae1de44d4834509e109ce331809d01361724127866f20f61c8c20882731606222a26fc31901aa034c04e809b0132214c2e4824f10b60d541a290832052137c27087e69057086435b86af106e21344158833239207e442d882d0f9220e441748378042086435b86af0b5a20dc41e88490f92232a424c7c910da198c31b88b3118e224c3d588b506f60e8c2e387670f1a21f241ec0190056085448a4837804216b435b82190d5e20dc41e85c71102222c42488890eae2212445c90d0eae249a424c2dd239207e439f8731245a0624a23891b0eae24ca41ec8f1132e472445381f9135220e60c4933a906f0864357802110da1adc3318637106e265c8e4888b114d20de18c86af004221b435b82190cc618dc06a80d306aa20dc4cf91c903f2495445748378d5e00842d6886d0cc618dc3f4922d0f321d343fd86b7043219140c48837107223b446b948711bd20e604e8099068a3b1434b85b5206d20de8d68e4f11020d1476285b50d2d1dce2e3908e8d6f00842d1821910a61abc2d088370eae20e420885c710da198c31b87e90f724fac42d421980421adc2d4882d00421adc2d4809b10a6032406a877305b200ac00c82191056169c45086af10da212404e80971caa081c9d08fa7107a1044999890890db137449248498b8a1734439483f8cfa11523b9c7730042175413486b70b521abc26e8637012e006404d802b0436524414b82c5124a0cfc429882f0b8a20fa35bc09b1316008442486af0cc6137431b809911d61adc46287c91b2a21b449283431b851ade44f8849003200ac10d86af012e026c35b941f10da0a3c1628189231e0d62449c8b31cda231a440c8db11da39b446b487d91724824a34483f89e21ade010834510b616a44ca46af8052006435781390042223c41f888f0d5e0484449887d123e2494010863712be19842e386b703f24c6a35bc5d1111e00848e4857712b60e8c35b487d8042027422b933312ae169c47d46af8d5e008443e883f92ae16a441f487d8d5e224c43e8eb912a521f6010863712be24944b189348d6f168447d46af8042223c48e8941128a229c7eb86af0b6616d44578661110218dc35b887c92c704ac4b14945930e008404c888f123a18dc4a2812b12c6515c4bb4945804220f42d18944930f) (ReplayFast.packedGroup 6 0x3db2444cf6d235646e23b1c0fb0af60f8c22f8763078922163bf84849103484c1e2483b9d56260241cd1410eaa3e6241bc8371eb20f94869483787b60f7c7b044d189a2458c8b784d5141520ce7ca8fd8905b4dc461647f9897a07ba37ec495098d0cee19f833a8db7118437f46d9804a38aa310cc0f02562d1a29bc18714290f26a09830c863746bc7fa41df83be400c21b8f8283bf10ec2188f80829303e40b283f9090a1dfc900874a816f14cc88a40afa40204fa012c0b7015e00940a48643295214da0a4c0af004a0b5c0a4825102e70f247414149815e009405b864302fa012c09c4025804a21343108180815f02bc05b86850cf218fc31185d5062e0c040a4817b02e620ec1168885099105ce32188a08293374c057863f0602077c6c181b305fa366c18b815b00d202dc31182d70baa131c264814508ee1b6c0a4921d0392361c0cf8d4f04fe01240b98d9103b634a20efcdd30c7e0c5c0ad80af05fa0c0403482690636376c41b8e930366041c09f827f05121c6436d86e31cae38841ec921d0f0a077c3fc8dff1d9203e43f98443118a3b4a240c6410d6102be01280af1a4638f47188dd3111102be05784810c4300940a9884c890302bc16b82510a6e05d46cb80af05ae094429b8175090114de31f83170db102be0578536841f117c1f08484815f02bc01286250c7e190c16b85d500d6083c18b83130dfa344c0d38d17242219e431186210bed1bf6312863f015e083c18983171ba61bf2415c01f07ad1bf641b831b0cf201ac31182d70baa17dc6da80210c4336ec750420f8c4a0c3a057c6250a6e0c3c3128621051209fc0fb86790baa0c4c2fb85d5004a0a24057863f062e056c035827f016e11e40a481c702e634646938d471a3608dc68e417380d6025c34180490e32100401a836f089e38ba057cd1f1ba6388418d8d8a804b03c4107863f02e60bfc17e831702b602bc13f8025016e20e480b86b923ea478c37e8df7018208d420d81451b891bf63218dc1027e22846c641738c7e083c18b80af04fe009403680b70c861bf40b988a102f505ce0ad8173060236446cd8d8d01e20a9c6fb46fd8c7e083c18b806d02421f42221c0930885083e05780b70c86083c9bb86d990a6120618d8e82841f009410782431d11083e0ad80f1004a02bc13f8e4903be00f416b826900e21aec36186fd0f0a083c415842f0db239d44408e7b1cfe117424083d907ca20cc73b482b9c8a39d436cc55d1d1102be012803d107220b407a882b00e61ae48fa80af1aca1b646a7831b1ae91b664498173118e3552057c82d01ea20e4012803d105601cc35d86c7016e09a436c8043085e10d445c882b107209a444f882d01ea009401e80730d761b1c02186b923ea02dc32181a7015e04e40b980591b9e231e0d98144815f20ac41c8269105a03d436c8435085e009401e80730d761b1c02180b70d06190c3118d9f015e369245cc6830c86188c73a8e7b015f0da4057489f8c8604d40d38852905b18fc321882d107202dc3218269117204e400f80591ae203a436c842f0d06190c31180af113d22e66d481a71ae122ce02d83b8913f3a7c21b8ebc912718fc18b8d64815f109c933842b01c202bc0c984fa8c0b18fc302488180aa190432188b2909310c445785b50e1f1df437a8418804b03c441c8893016e190432182d504d2009470e8e9f0e1e09ec02d88811ae2212497286d8804b224c05b8643113e22e40128d69034e4d646cf40258c82016c10d80250c8609ec42483b9085e02dc134888126b21b646a7803b00e61b0c3c288c7033a3562463c7f3090235dc462c45b0392052245cc6431c2635740d38d8b116b016409c489f9126190432182891c26015444f88b386d253ea44fc8930512384c02a889f016e190c70c88b300e600ec09c8d8a9167117436187851f263882449c03f11260a2470e83f1113e01cc91a86c30efe22cc4578e1891670a2470e80b70c861e143f98e2308e622cc21480a90272221c6c5819d1bc922ce27a88b31bc9227e31f889e9167190c0ce8d8b1143014409c4893807e0dec05b86830c86175422c88931ae235741f8827b1102212403986c30f0a1fcc6bb88a108f622bc6b6842509ea35640ce93591a9d22be2188af4914335fc2319267090210c46b64893816e09a441c803f0c7e224c70e80430d9248d4039889f82b61812449c03f0c86220403986bb034e1b1c9ac80431b512206321815b02d24694429487d886e0b1a41ec693187d20ae0b6883c8293190434282d70baa359c3628097244102de320863f26c6052405b810f022221f418b815b110238846de8de50e961b8c89887850d7e387407886410c860fec41592db090d22060a480f10c86190444086cd003600c41db80b70c7e21f418b83d9085e056c0878149020a405c35c86c323ea1e140a184871bad22060a4803d0c7e21f405b831702b6044408780f1112622041218ea6912718fc43e831702b602dc0878149020a1a0c320889307ea405c35c91f51286050c6ef82430aba2a8a449c63f10fa0c5c0ad80b70222043c0a48dff1072376c6879016910337d46888dce90fb02dc321887d02b604d243ec149016e043c32093631c2204446f780f11b9204146978880816f18fc05b831710fa3a0a442d3cb0bed220641c9016816f056c43e814900da19049b181051c42))) (q (ReplayFast.packedGroup 6 0x3e2a0a8c34d02a10b4e1ed8daa82a33e0c1698f6d039a3e1429c833d07c205444fe434d9f060b4c7b681c51ede02440d780b91ee6018407c81cb1ef60aac0e68f8707b2261a19ec2d31eda07347c381cb06f23dea169cf851f0603e456481f182ca231a06cc4611f0502e6476833d01723dfc2b980d8817302e41f380e101be07c411881490b163ddc7bc8f8b05460f9c0d78d531a9e0bf417c8f7b0c660d5c3f887250e8e0d3434984bd1f0d036605c8f8b1eda0b4c0a48f7701ee0364360c8db1ef50b4e066801d05a50cf67b683e7035e3b940cb80f11f0a474489886bf00f20ffc7c440b9867a02e42b9cf6d08fb05947c2433d819a007419e82d385a6478219ecee51eda058c36a42d382b63db41f381af01c205f417e8f7b067a07c405c8f8b02920abc7bb80f706ae0b4c6e88728867b05f426582f905fa0f9c06f81c9067a07b4961433d83923dbc7bd8f75067a0c742978a5687cf247c23e8ee5032e0f9a23ec573019a08b409e8f8902923ddc1208f71009a11f48f0821b02b615347c294af08021b022b9c0cd01be477c1188f71003a47840ad8f8904823ddc16c8f850ae61b067bf8ae31f050f9e7c48f7906020bf442c40b981be08c47c493cb1efe15e40d78f8507ce02e40a78f6d028a1b8c93e83c506bb117c7c140b9a7963dfc06f82311f123e141f38579019a20143608f87039a3db405c88c723c21b8c027927d06ba3df2360d3cb1efe11ac36081591ed920160e594188dab3b940d781e51ee200f440286d51ef6072c0e38f6d233a03c468646d583da3dd415383431dca079440280931ee200f402e81af01e247bc36a8f871f12073442cc0b91ed91b5623586d51efd20167b882431f111b060d780df04624f2c2bc8f7f1f1205141f383c78dc649f41e243799f0a05947b68f7906f20c047b94379832e3b940ad80cd1f0a05947b681c51ede0aac030809101160f640d78f8301f2261a0cbc16d1f0903660d782af08da114c8a88093001a3dd41e38579240502e677280f101723e2c06c819704863dc48fe8d170af23dfc1f58d111f0e07247b78a9d0dc644c493e86bf00e6001c3e58f82832f3b9407881af032e3dc401e898b00e1065e05c8f8b1dca03c468b8f7f07d6344403c8f870d7207248fa8a9d1edd036677280f11ef606bc7bb82a106ae09146a286c081733b940788f7b035e02e40cb8f6f03923e1c34980d906f23dda06ccee501e2065c7b781c91f0e11bc05c81af01b2034c02e8d531a9e20141218f711ef2079468891fd05f23dfc2c58633023a24947be92a31a1650b435c48059ef63e1c349846f01e206bc36087a713ee15e48fe8859100a3dc21bcc0f106ae09141bc834c9a2f037c2c691de9a2303c423587cf1f05065e05c8ee50502042404881af032d02e677280b905520abc1518f751ef63ddc0e581c71eda3dbc0b18d171ee200f41218d109a2f0d4c8e14d1387fa3e0a5e5c45b1f060ff407a8484960701b4031845f01ea2f2c35c923523ae478c6898d171eda089c7b982fd24063dec5818f74844f0fac11e857f044d345e0368bcb0d72475c68983eb077a0c047b9840b047a51825e5c3e501ea056ca648079202e3ddc11e8f711ee607941808bcb1ed9344e22f8ee50af2383a5e5c0f505660f8c010806902b6117c17e82f904623dec2bc81bf1c6e3df45e58f71202e1ae48eb91f50f96343e0089232979706fc6a98d4f124a016c10a810504f6110c7ba4b03837e249a0a4cf6d056608c40a48101010e47840ad82b304623e147c18ae307a23dfa571c0f9118e2b2610787850dc505267b6810105663e240108069009a013c0d292231efa3de417e82f91ef63e0c1f7814900fe0b6499c8bf318ca31541a285390d422eac893833f2081052608082b301163e0c7c4802100d23e1420181650b1a0f3c50d8f8b01ca14e423181c902923dba51fc361078126a66bc8144933f0f641fb83d706ce3df2007c1bf00be002c90b86ab246e003c115400b8012002c5e54997836606d44cacf6d06123dea167c26b059d262e8db928e8a4f11840db8526930f118493a494580d625124bbc1011eee258c7c4823b11b63dca4b1c10101023e140b289bd12bf1a844adc60112af1a1c4a1494588ee073c8cf833121ed25063bf877b240250ba49ac06502020392499c1b505421a3a493c093054e485a492c36d2321247e7bc83011ed924561e089118afe3e22147cf8308be018c0f681e5051e00ac0808f83003a021c1ec82b31eea024c0349339052e19fc19f91271f0e0d543f98f7b0f0a0a9c36b457383da0794147810105664ce436a8e97052d07c601581e51ee224340f6801d010e3e240f884010ae60694488913516d62a8a488cf751ee23ddc147826b122124360f681f902023ddc147890c92230904520490d83da3dd41358d531a9e1fe429c8f89048228fa484c0f500e923ee07d848491e30f847c248ed86023de2475c46d07891c5e154871686eb11cc1ba48db85fa3de246bc36106be3dfc7be840109bd232e0499314918b1d8c7c4488191021dfa1b2c0f706c9224e0108f888e2b06cc4494365836e098a140c4631f05098e2be823b0502024c048800b1eea3dbc6a58331057609a41314281853e01841b292c52346076c0f08f7104d23dd4140914b0e2a0cbc53848b99eda130c7c3489f812a11746c048938986) (q (ReplayFast.packedGroup 6 0x69422891af24462a1a063cf890042019400280c702a23ddc11d82411ee63dc402681e5006a0d9c1b994ae82a33e24010815100ca003c08086c5126a44d47ba82b51ee6024c0f08f7b00c206d47c1822b01f248dc36a40c79f12008400780c71ee650247bb81012269031e7c4802102a2031c7c381b704ae3dec1318f7701ee06143f84263818e3e1c12b8f7b0d2611bc7c4802102a2019400781010d8a3dd490d87090e9e17aa12bc46f1f12008400783651eee0ad449a40c78e2a3e240108151018e3ddc07b81850fe23dec1408262830b01847c4802100ca00143948725246e393411292bb1f02076c7b8836f009a00d2063cf8900420544032800f02021b1449a8f75056a3dec90d870525121c0437a8101000a003c0638257030a0f9c1a74257a4361c0490e81e1068a095c2f1898b1195031e002800f018e0d2c1f3cf6f0632460c26e84f51f0211a446b87ee817f1fc45648f7a817b0a7c22f83e30afe23ec3bf9213246e361205cc0bd03660a7c0308f8901ee008403283f9130e3e1c05c8963017e118c22e8f8b1f0236ec1f38f7b29661e0a05fc29f00c249d205ec1b3053e018407b8f89017e3e141fc8165128223ea006c45f036605941f080bd001a208205ec16507c202f242cc475056e24d205ec1b301791fe622f83db1a551c9e22f88f111f51ba67bf8f73053e018c07c845b118a3e2c23a847b1f023e1c04a836111e206dc8e946e19eee03dc23c84711f163e0411881e503da3dc47ba82410e4d11f60e081c3132905161bc8f8507f6354c6a78f7709861fe47b691ab08fa1ae48fa8231057e05140df8f7a8a53058c48f43799f060ac67bc830105fa3db442c8f7a81e70a7c91a923701e5051e7b681bf1111050e0368d0a8177001400784c31f0e1a4c7318529030a0c6426e91831edd00160ab80052935002e7c184611f0d00160ab8f6d0dd20414002845b08ee11c47c38f811f06070404a80f90d5500167c1803101760f5c2bc81571eda1ba407c800b1f0e3e1405c8ee5028e050c8d583fb1eee1b8489882b123661afc7b98073000a08aa05cc1650171051e7c28157028644c48d583fb0d7e11f2005c0f9006202ec1eb85790932055c7b686e9020a354c6a781c108c21aac048800b1ede3dcc08d89148177055c1ec814722621afc1bc8ee501763dcc1588f77235611f2402cd0d1ef911f607b94c91f110ac601782b10566345a05dc3791dca051c89886bf0dc246cc1ec86e901e620147bb80bb05610de60a386e30f0a0f642008f831efa3e1423e8378900b0f64374834d100a01d2079c23901e620160028222828f055c7b681b3028d050e0ab8f6d020a46ac0a1414782ae3db408281468563055c7b6805f0dd2041440282b505623dec7ba81bf012629bc4c59216900b055c7b686e9020a008c014800f01ca24d40738f831dca058c0d99233233644c400086bf1009345e1408f8b0b1a08c2688cf8902c627dc8dc4d0d9c723e22685c0f11dc92f2e7b98af593ee3e22564c2ff1ef127de007823b047a3ddc49a8ee4935310b4213851509f5262e07c8f8292bf099c95f8260922b162c319418b83160c6413346e98dd224547c582af0d8125160a3913329151fae3f58f6c922b1ba414d802f122a099c7ba82a70d812456014829b00461ba4018801b005e354c6a79125093208c4463c5890c651ba614d8023005200bc0078f73053e0a947bb8f750dd2359c13046e99ee60aac7bd829b001e0d541568f8b08ea3e0423c8f7f06c211ec7c38f83054a3dd41558f7b018a041418c83311ede062c374921311e22452387c46101f237622dac4631f02077c1bc85b506be1c3a449c1b7130d05262be82ad047a08943848785179500460df923500be03e44938f750d72475c09e800900221a3c15582a11ee63ddc0a48ee5240615e42c687cb1efd05260f6814890b306fc0b18747131603e4402c0b700e51d1e0df805f01f200040038003007a48cc7b886e3240247f493e85790f963dfc2c68f8b0dab118c157921681e708e407943c1878215ce90985258efe1fca23ed27d1efa0f9ca478f7e88a711fc217823722290f9e1ec80f9090e10bc7da437981f23e040ef8af4867b11e400782b7112624d211bc4dd0a490716078816d00e506be2bc83c4817b114c1df40b99f1202e41b78f8106ce3df41ad8f8308a2077c22e8f8307de03e461b847f0efe1d8499e8f710e0e257a05cc4771ece130c7c28f6d01723dcc2c68f8b1f1200840a88f8308c602f20a8c00f05360a8c0d740bd8366017c07c83f91282121205ccf8902a23e0c23b800f004202e405e829b053e06be49a8f76817b3d9c2bc84c31eda06cc05e8f7b01f2232c8e38f75128a3dba0a8c4c31eda06cc7b38579018a3e2405c89a8817b46ec11440b9846e08ec7b887071eed003e05c8ee5001e0f647c180cd1f0a137c1f68f7c8173003c7c180b787fa3e22007cf851f06003c2308f87039e3dec0e68f6d039246740a88f7f08ba3e0407c81651c361b8c3c28487085e02da007cf83035e003c7bd81cb038e073c7b6919d1f0e11f491986e30f0a1fca007cf8301f20cf405e80b91ee601840d782ab001e3db40e689871f0d003e05c8f731f0603e4155800e817b3e0c07c80b91ee6024405e8f6f038a071c7b6800f1ef50d3611e8f88867b15e405c8f7301c2037c7c4857d0be2) (ReplayFast.packedGroup 6 0x2dc03a4149828e002400080bf1eda06fc00580e701723b947c183f102c639920a3c0bf1eda06fc00580e701723b9402e868f0d723e0c0798147100a3dda0a3c0bf1eda06fc05c8ee50016039c06580c9000a354c6a780f31eee3de417c81431ee200f411f80b703a1050e0f2892481e702e41588ee4801f002c05f8f6d04423dec0738005001e1fb41898f6f01b30b9c0c940bf81723b940cb88ed1ee602e4772834d11da3dcc0a980d923c6002c7c180e701723b9402e80bf101a48d45648f7b036a08a436a8579281e3e2a06cc0b91dca02ec0e186b901723b941a680bf80163e0c07380b91dca3e141fd816d00f102ee00580b90205002e7c1800b017e3dcc05d80b91dca3e141fd80f30efe23ea063c03f07e22422005cf8301b23e1c05d80bf1ee60a7c07b80b91dca08e400581471ef6031c7bf806b08c611747c58f81013a36ea005c0c71efe130c00540c79f0602ec05f8f73053e02e4772823901ee0f9422f89110d4902fe05f82c1280e02ea05fcf8300d202ec16280b91dca003c7c48021048a0ff407280bf0dc23dfc3b18f8b08f611d47c38f8108fa247c4a2948b000649f436180bc817f3e2405d82c5017e3dfc2c685fa817f15e405c8ee507fa02ec3b18f8b08f611d47c38f810ae6363a05dcf7701763e2205ec3e5121102ee05c8ee5038602ec010800f0afa15fc7c58f7f056e0a4a05dc0b91dca02ec0348f73047a212c05c8ee5017601a47b9823d017a019c7b680b91dca058c40540bd80d601a49b08067061e3dfc05c8ee516063e0a05dc02101723b94002800f1aa6353c05e80bb047a090c05f8f731ee23de489a81e505fa116c17c8143124a3df41fb80c71efe14a471b40c79efa3dec7c5847708e20f3c7c3845103be20f205dc0bd1f16008405c8ee5001e031c0d28f730b2e052436280e51eea342c15a921b1ef61c148f192890f2a1ae405d80b91a263b920d2c0c7017a0084007913507aa3dfc1268f8301723b941f58021000a354c6a780f9034a3dc40f289251efa1fe401f927d0d862422063c0b91dca031c0e1c3791ee5069605c8ee507d600f422d86bc818f02f47c5802101723b9400782ad02921b140728f751a160ad490d8f7b0e0a478c94487950d7206947bf846d018d069605c8ee5133e02e477280bb80f202ec8d54149855a02e4772845b1316031c7bf847708e23e0c7c38f8107fa227c0a481bd038607847b78f7b1eea0cc48e181dd1ee1031e1f586a4817b008400782b7017a039205fc0b91dca08f41218f7323fa3dc205ec0211f0602e477284751f0211e47bf8d8f24fa1b0c3b591b308f63e1c22d83fd01f202f47b980bf11da46ac03940bf81723b940028d531a9e000c01f803d1efa3dc40f28925060e1faa05ec0b9044e3b9205cc00f00ca3e2401080c71f1602f405f80b91eee0adc2f680e481733e0c05f80bd0af202e47bf80c71f163e240108065001e117c1f181a50582039423a87271f021dfc1b0951a817f02f47c481011eee3e0c05c8f7f07c6117c2bc888111f502f605c8f7f1f12008405f8f73044a033c068810113ee3ddc05e8f82844b02e47bf8f89017e3dcc2bf80c71f160084032800f034a3ddc15b88591f0603947c0845f07c611ec1b083c11f0d06967b980b91f120084032800f034a03943748f82834b3e2411d80b91efe15fc0638f8b057a0b0c7ba8f7b034a486a0c2c04f23c102fe05c8f7f018e3e2c7c4802100ca003c16092032652477c4cb8f75003a3dc405f80e5010e0f6414780c71f163e0c23d8f8701f2024c05c8f7f00c6261c14e8e9b1eed02fe04980b91efe018c7c480e702023ddc7c1829d04d6090422f91a28173031c7c58185017202fc7b882251ee6243499442259f12031c7c5833d1eee02fc7b88241044a1dfc91b829f03ba088a05fc0b91f12031c7c5833d1eee06147c180cf01ee01348ef8f7300c20a7c11d82250f061cac3f880bf1ef63db40d9897721fa02247c0815b08ba2502112c0b91f12031c7c5833d1eee06147c180f708f208ac1eb83d912c61fcc45c40b99f12031c7c5833d1eee3e0c07b802100ca00142bc858d1ee60a7c11d80b90e521cb491b8785044a076c0ee8f71009a00d4115c36706de3df47c083ef115d02e60638f8b067a3ddc7c4858d1ee608ec7c180bf1eda02e47c24185818e3e2c23c8f8900420194007818501c9069691b87290fe106160638f8b05863dec15e8f75067a3ddc7c482c11ee608ec3f88729246e106a063cf890042019400280c70af215f42bd8f731efe480c7ba8f8301f2118c0d28f71009a07948ef8035019e0d6c1b3836f030a3df47c083d9109106967c480c70af63dfc2be8f730af20694067890d046106967c480c70af215ec7bf8f8308c603e42be8f7324063dd41548021001e06141ec84011efa12142da878308e21cac89a8f7704820b3a0c2c08722a620aa063c0c71f0505461519216818f3e140638f7f1f120f8c07c846d1102083a063cf89018e03442388f831f0250247bb8151079e1c1c26f8f7d08a246bc91181a507de30e20a8c5dd018e3e0ca048f7702a211dc7c384711f0235346a88185045617542e885d31622338c6438ceb0402151c0ef8566845717742fb867d08aa30846778c870d26143c219911082a311dc0a88aa5030b1b443508e6082a311c47c08f8301a23e241e7870709be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaac153905892af0c5c2da49459846075450f4941892a247e7408e25098d24468b292ec921b171c36a44d79086135a484c3450fed23c6312862b0c624cfa1cec39d09fd23b608d819891b704b4097803491af145c29d46af8c921aba006c0f90019232e0d9928e841f03e410748c5884652d211fc5a929e908ce11f8232917314347394239847247521fec46525d5090e1fe824285a7117c16948af82e252aa453c5d31c09228e07494b6913f00e4876416182c24bd2444c0692919220624694dc90cb189c90348598c864662425c065290520f60f38fca8c07198c301483788e65132415c5d528b120862e29246901b11eca00480b8b9637e2309c63b0c25201628690268ff3199ca1d47f18a3215023f7c54f1f2d068617481a08fdb169c9d947eb842e086c0f394e28f9f015c8b54795826204d402c88088ed708c414d919a8ec701541b484490769090e01e824312111d3e0e3919e8e8f13d489442bd857a396a0a8c151106e0fa41f083dd1ead05460a8874707ea0fb47ad4747a19e0fec7a9415182a2434239bd2e721551cb628c85d7073e113a36ac6d517051ca611891fd0aa215c2393c12f074a12da392d203066907de11681f68e2b14240c493108e0b18dc94c47018bb639e2374c64125b91b8632386508dab1b5429c42578c86095a36ac9570d4217dc4a1847b0bba140c28c851116f21a7c5ca863712ae147c35088a3114e14bc5cb92ef0ff618046b38acd0e991b461d487aa82a3054486f46c1888234f235ec5c50b9a2b7a357c54b0bbe161213cc0a10a1e441413c46a58aaa099a308c39f25c517ae7259358841b118c10645b5861a0c3c15f94c682c740440b18f288477151411d457d8c763a522bdc6371b3915ce31e872f0cde1ecc39d85678946158a294c37b02422192256c0750b2111f6247939a88db3f8c0d38faa87830fbc1e0445b9036244c3ee89168867117c3e743f78c5e0bac174928d25c50fc60e1855722ae4aba1f5c5c527cd0f9e1cf94d887cb131c2628157237d0f8e8ba87fb0d321e6c9e0832283bb11cc0ee439d832606640e484f886cb0d941ce8a86878310ec2ae8c38873b47ec1b2838514f10de602c8d9286cb4d3c8fd436386c6049c09589dc86c7283c0928b6c86bb116428a842d08a10d3e0c1851f09c214044eb434d8d5a18442b0434b822a394219ec5e128420cd218ec5cb0b8e33fa181d4ef24150b3e02880ac85632a04156c5a918c90a4ea148632851f173c2e58b0a85030134044426ba7ba158a131c5d30d42440a12bc6a1223109362e29224848b18f48884235848a41e482b82351ed509163578f310486410a11dc38b265508a6308910a844b19f422c420984121914307860b199e089466b8b7d154216a410282f10e6e1ecc2b185cb0d421ad464142278aa60f4c2c7422584521914113864719b61534550864112ce25942c783d507a2314c2d68225217209043d542258c8a191c66d83d118a60f541e9896712ca133c1128ca900b6090424694131d162452114c6450c8e472466d42278c8a191c66d854d0b2108962678225091a32a2112c4cf044d08263228ccf0c8a2df42ee864719b617bc2f68cdf045247243d5805b03f2153432086a112ce2594307860b1542089411d8c530b5a0bc439b87bb04824b24a509413048a00d41088b0d0b9216ec1278bd10cd22b745c48e03097a0822122c157269a0c4c8ca86de84830be411682fd29c2090211dc5d107a236e49648713060224d429784ca844b1914550864719b6337c11491c90f56016c2a6864112ce2594112864d0b5a314c1e8839525923a1ca0d9413045a126449242258c8a191c66d8cdf045247243d5805b0a9a19044b389651d160894116858d047609069a68924847718c417382eb06064fbc5e890dd032608ae84f9081063a40d2112c64512ce191c66d896525925284a098224845319145be8cd70c8a2a842e2860f0b5208149234227a22e32a2112c6450c8e336c1e88c5322f2286426a90b883c3116422a81dd86d210b20e8c609154d070e0189336837f25b465641a5a1e6432c34990ee832f3d947b486931ea1054641b83f11eb905260348142828f0a944654145891a483a079c50d025648f425640cb8b9e0284287926081870e7499140bf8bb215d205dd40706b102e62868cb0816f198c31d93e480eb18bc185407182220652008c0f702a1003e07c8df2801707948fe821722c21eaa004c4510bb6451428a8458800b02ec0078f730d82002c7c1800f1ee6002405f8f6d01723b940b18005018a030407382af0e8e3e2c03886b900223072007c0bf1eda02e477281630016039c0078f7123ca1b0c3c280051f0603141b18f88801f00141558f7b053e3ddc1528f7500163e0c00480bf1eda02e4772816301ce470c1988f6f1f120ff403c91b71539002600580d1019e03245e5800501723b9446d8f7b05420de47bb4005800a030c05f8f6d0016039c06880cf019202e477280091a223dca004cf8306ba3dfc05c8ee508c2118c7c38f8b0b1a0512002c0091ee6236c0024009817e02e477291ab001202fc7b6800b01ce02e477281b32371002600580d1019e032457a40059ef6003c7b9814702923df47c1800501263dd40f680951f02002c06594971ee2002400080bf1eda03cc7bb80750d7247d4956407581723b9411f800b01ce) (ReplayFast.packedGroup 6 0x47448f916d0e72139419f8bd90d161a1433b867f0d1210fc658897f03aa094c510443f999a0624a3f8731245a10fa129c48d1d6a094c2594739823a2a7433f915b18491bc63318665165d13968b684e48b670d9ca0b453f8c722bda272c11d09c90786345868903c1139654e8b84887f515467a423f891a10fa08ec5b30a7e139411f811d153a1bc42d68a688de32cd4613443f896653a421f94de8b6708fc27282dd0cca047454e891f09d61cc43cc922d0de22cd498c860d041214240c4910d1cbe13a42d98cf28de3247c08e823f09ca14fc2758731245a164c399875321f209a454e85ad0de21934555891128aa0d146c48697036e075c0c48d73053a11bc4a891a28de3247c08e823f09ca13ac398922d0f320b743328a9d24ca183410485090312443472f84e90b662162129c843091a3a84129935d0bed14fe54e853f0de22fc454e84e511ce210c11f811d12da308432382dd2632168c53446f18a7e2a74421823f09ca047448f84eb0e761f8c3788189189a254c4b68cc913ee2a6a378c6f1047e047427282dd0a7e2a74421891f189a254c104931912da28dc66446f1847e047427284eb0e6248b416e94550e721bc43cc853f0cca2a743458509221a06b404f8c5d0eca226421c8e4f1965226611f811d09ca13ac398922d28aa2a74646868b0d123a3a29fc23f09ca047454e891f0a7e307c663818909d61cc4916945519d114fe11f811d153a14fc5349389184d14fe11f811d09ca13ac398922d0a7e171454e891f10b206246654859a8aa33ca29fc23f09ca0b74332811d153a247c29f899926321424104453f8b524434568853f0a12313229fcdb31509139611f811d0c6e2a7448f833f0d1619dc34494ff11822f1c42186630a7e1234272910d0d5a225416d91591d6a12cc6f482f706f601640fc8899175236cc3b28bb517a64e1c5ea83d128f2216244cc5a10b4e2f549808bd289cb0cfc54e84e517a617145eb44e58a7e123419f8a9d241e139244ac6371ffd14fe54e833f023a08fc48f94ff177e3e847848bc70cc61a2429f889517a65434272c4e51769225619f878f94ae4e245ed453f8c6e1d3435687d922b21e2c17b821927e207e41bd857717a513962e38bd6887f0d9c7b343e3891a3ad4a7488db06ce12ca11fca9d067e2cc454e891f1cce047431b868b0d1219945ba818907c62da4245878f047e1bb43c387e9035a12ac04f843f08b22d6a11fc6890d16247c54e811d047e0f8c3c78b7516d2122c0c48e670c6e1e6472784e5081e147c44a87d90dde48540d6809f087214fc5ad4895913222549d248998c9644f47488b86912b0f445c089f714951e3e5ba8b69091606243328e670c6e0dec25587870f1e1e343cc86f30ece393c0d6840f0872027c22a8b5a87c72a7448f8b750312226c421823f1cce1a2c3428677091a3ad409684b3025e0f8c44a87d91606226c4218e8d26862dfc9ca8b80912b1a643cd83230c3648c475043e39136210c1a18253825e1234a748b0306ce18bc53788da847f2a744ec8a9d024f075459f411d972a2a7411f8127067e247c129811d153a192c5ca823f227a04840a9817b0e323e7a08ec199023a00c44764253953a08fc5ca8253024f2da409389d884a72e5454e891f047e2e5c1348b7516d22cfc44c8a4b112a2e1c0c4834507c6147c2918521274a0f445c085a30fba29442f387d903ae48fc12948ed91da46a49cf80e103924fb40e3896707ad275e31b85a715ed1d0600c94c2847f04843458eb5153a08fc0958c06847f2a740908b970d163ad4095874119562a3c11f8cb28e832a7434581211d6a2e5c3a081f90e7e1cc491689d693ef191c2d1865093af04ac4fb47418d121d04095868b02423ad454e891f13ae054c2b885770c5a4bfc9bc840127fd25b634286770d1206ac949854d28151d0634581211d6a2e5c54e891f0e8204ac0c48ca08e8304ac5cb8a9d0d16048475a874112da32ca3a0c68b02423ad45cb864b153a247ca7e84cf194206245e889810e821f6c54785ad14a24ff25e8c68b02423ad454e8b970c960d149fe4b9782421a2c75a8b96979704944f54b97867e2a74598812b067e2a745df4b958d16124a5c4c52f2a012e0e11785ef0b212de654c8abf099e2a025b6c1651de5112e1aa82b508952b7e1aa94708a6f2b7c2b74187830e14dc0928b72965b00c400f813892c7005c011806512c52c0ea018de902622c0ca09489d913a16a42d68bf2913b22745354b1184124c62585cf6725fd2c0e1b394e895eb4fdc3e74adf9d1a084c2bb4ac983564a8246ac06b081623521f1c1890a120f8a54ec68b0cfe1502234c0d5282611a24b1c13902fd1aae04884e108ce1b4a234d1e707910c9623486aa85c70b8c4b189ce85c704940938b2c84a70d1432f869920e6511c19282e304a512862508127024a2dc2537c1ef2389287e916860f288d28668398b68930f19fc3448986941f29941028c0893ef32cc0ce945493af0494505499f932a0d14a8449978c5e16d2410c2dd040a20823cec50d02561e724cac50d180d094e2d88252923f247c2958533092a1a2c33f88430a6251ec3448d670c01262e65585c5195d261e6b385f8923f1254345833f123d25de5fd94a3167125b6729945492cf1a1433b8915062525969c08c2292c704ac09289e685571b540958bc0854f)) (q (ReplayFast.packedGroup 6 0xae623a82fd00f6006c00c871902ee002c06280650d021a14312868305720e7414b8335228a066422c94d308850e7638c871f0d0a1a04005802505310ae634186250d0a19e434084810572126c1ce84f9208217ca24dc4712a062222240c58d066a0e7423889410a6644d42fc44758b1a021c08085fa888736446da8da5000a367ca6a8d8a818b002c027840106ce0314043808901a205dc22183d6818b0d9c200804f00ca031423a822d010e0224064814b006911d6200804f06ce0f5c06881530109110e08c8eb525f21a1c98083b482330edc1d985d7260103160278401010e0d9c200804f1526019406480d128260f5c186822d0b16110a005c065009a0794240800b010e0a0406480cf01a2477c062858b02320d9ca098035029609040f891dd07910316032804d03ca120400580870192033c8ef80c50b121c1c922821b0232126c2b682150e32154c70182e708e9154e032804d03ca120400580870192033c8ef80c50b121c1c922821b02320e6482e449d9f9a069c805449b8736519a051c0a3090511d639c9462818b01340058087019e03148ef4443a3ba07c21e3c33f06690f1626492ff0c5218c40f840a3a4c6028a1e1c5d51b710afe28b84ba83e34dac82e400b8016079420193cb0bf604648fe41af91b612da0d1c6670c6604fe24e813e8287095424b93a6827f126c01a4119809a086c2a694ae801b176c88e400b801a01348f080cf23be079409f804d001a002c03281e50042046432b92450902500c0a1413f8a9a086a08cc2eb17e100360f2800d266a045699485fa801b01340f28065001600840068401018a1ac494685890902500c31484c8818b079489f821a801b002c01081e5009a019410d814b2519002e006800b203e0c0485a400b809a079410d80c5001a002c04c8097022a3f4c80781a31f19045602680c902a64782005c395027e0794994858900160454006804d0902019494681af061204640a0941a835f4a3499485891bc2500a09fc04d0902079403282bf0462508c06a80e329c2086c2b5940a822b04541b481e5009a0afc11880e304360e7c213411586d2013403281e51fa20274240924528262aac1cf86b08017031402681e50cae086c1cf8395001647f415f857905121004006811508be17b4213813f041e054c810413f87b21dfc9098a3f200a069c7e44115a03a0c04856410788c61212006c0c508020f640d7800d240615e4083813f0dc649f408a81a71f8e0a0c92541158af2225a083d00b2002117c1e381f0801b0f6420081af027a03140f2804d001a477c2bc82bf022a195c0ad821b02fa0e541cf82fd0bda109c083900b15c64002083c0f90366041c1e24115822a0f0a1e2c13f2266110a08ac3d9080206bc00691df057e15e407c81b3027a031402680650d620e542b6839f078a47840ad817d05fa2f44083813f0dc649f4221811508ea199c2124443912e422c86490db08ba110a1e2c0fd01020a5433f915b062e0b067df81a71fd90afe0628401009a44fc5e3858f0d221a1c2ed862d0aa612d41dc400d880206bc07c81b3018a013403280cf01c60a6c16082bf05664784a708c1d17a2056c08a800d020e43ac8719093219a1194221400d81f206cc02f800d21164324872809306ae118c8e692d0835f0f6420090e1018a402409f86e324fa522c8738ecf009a019408ac1e51fa20bac240821b0ad60e7c319849d15fd031661080c5005200c408a83c5035e1dac0bb90b48ed73b3c08a82eb03ca01348f080cf1846477a1e2c04d09020794032815b02ca478476c80cf1c821f1c8ef85d915e906be0628111184210041ec81e5009a06bc81c819f1f8e03f4167839f043506be08281b324661b8c93e80f90222079422f81af240640c43b540c580ca0794a4b8c2108020f640268c2723c2056c5f8809901aa477c2bc80c521c2439c23283c4818b03140468099009a47840ad8d491842100407c8c4d2159031606a91df0af2025c04c804d23c2056c610840107b2031464383c5878a1da489881f10e9640ea643cfc7033e40e2626c1b308be00348cd81092075307660e9098984f01340f280651899308602681e500ca30846138251021e31360648bf0984f40546e99018984739a410d4c219842308c80d82fd2031308e026848100ca0c24128810f060e3a64064814298430134240806506863084128810f060e032406894e1028530861ab82a1036a03dc200804d090207940328de1203e407422f8063203230847208d4923be0be42a680c927ee050a610c04d019e0ae48f082512026056c04991ca983b426c006909c97e34a3410d4bc7978e1ac25e8cff1201640248008fe705420032358c04d0d612f1e89f840125252bd6980854d15e92e5e08a9358889b11347224b9580a6086a5bac65f0cca2fb2585c1671a812c0e31e850d02564c6a555c47526524acc24e88c6950b11d42134a6fa2421642534c09b1cb128de3218dc692db2c2c890496780ca01ec11780e492a7533c52f418d831a14cc7404951809e0ee248fd1330e952446049829d242d1db61fe876d291523b635085190c02115407f88988a6f176429b81ab2519239e317859091331154998844e90b3216464985cf163921662e685cb15f1210e9d78b1d0b9233f239cc67f0d124724143860089cb07e439f443fa41e18b46be4253953a) (q (ReplayFast.packedGroup 6 0x1a84a4e91c50a760d0c28190fb07622f4235ac6a10d69065e86b819723fe41421d8d17f15ed0d961d8864b062e429c1b285a90b5a27fc61c8c43186a2d423bcc59d0b8e30e2156c64b00420ab44858643091a1de406285ef188252845bc94e90b0e3134927880d05d21f1c0d78889009e4ffa626c6431daa04bc4084b798c861234620831716f131062c685890992056418387f9249d2de62468c41039e4d741aa85131daa45dca6d9142818b008411380c502a653a45bc822d00f622240bd4b7982a612340108b790b22073c2aa83e30a264de2062c227091a008418b8a91140613242c580c50c8612d4a6d929b043e206a501c22d044e12340108157140600d2548c59711ce4d423bcc2ad12161234321864b0042537ca8084c7098a0c5c0ab83d507a6313454885ef0b0e039456e83552852206ca6d86870cfa180416b8101042e1de430f4c4d860e0c242c5829295231234010859110be280e06294da92172a4462a85a914ed0ab60108963055a145c75c888126160ed46ad83e303850ab64b186a10c6e008454882ad0aa6280c0a986fd0a72147c296852f187617742f792ef01ca1fec87c890b0a82180428182d7225a1d32501ca910aa60ab44b186a10c6e008461d85dd0bda17bc50185390a3e14bc29592ef01ca1fec87c890b0c02150416b850327b21d32485c5530b86242c3f4495b8d420d64162895a98830c2c18884c326c12de647391c4855b2a4432582ad16f102ee3ac80ba952316b42d384cf152130ee35085f70d0e150261bc6870cfa17e261ac50b0361309e44083b52615308e28f84c32611308631684c10b292cce70684c496572cac2d38b32983b17b41e7859697e32d3c2d38b7e97a32d542d38b8e978f33a42d38c5c95ef312c2d38cba8d83123c3604af582ae0f12574c52b26f52b8e0a9802104aa0f4431693a50b2a14bc296822f01ca020438942798b9e09e2256c2b5056e12b23aac73f0eaa3622564c22d0b291b0632186670d812aae742908c9527197c8c34a7b8cbe198467f4a69821e0c3a51fc3d129d1261e24b88348267044409948d78a3e235a4b9c37b2615259e2868c408dfb14ac37e49638d421fc24afc29503d62e524a0d39f062524de31c9226924b0dec090899c922f168c62f491386f6048425d490f891a20d23cad4d70f29242e284850f186924162878c3691f323e4482843508623eda482d0a308763eea47ccfbd216210dc85248db83d64e321cec4951a29005e00b839c91ab005c53443c5802e0f120d1c017034504fe00b813e83e3005c0f841af802e06ba0a1c01702850f8e00b83e28f9f005c3e74897802e261a444c01711b514de00b853688d3005c2344883802e2b223a7c0170e9d0fde00b83f68483005c120434b802e0d2a42fc017268520d600b93cc87cb005c1f24825802e2492411c017292d0f2600b83c8903f005c89d481b802e506a40cc017225d205e00b8e8c9023005ca1f47c7802e504a3b5c01722491d0e00b89368e23005c94646c5802e1b12358c017233d1a4600b8d668c9b005c6dd4613802e449a072c01701c900d600b80348be7005c87a45bd8b9a081c581459d8b96171461d45858b9a171457445818b52166c53d431f8a8e1044245838b0a163acc57b8773253a193418f455d831202847c745538cbe198463544f998924f3c63144e383220dda24ec5d32239120633184e288b70e5c4b94233866246a20a3c22d0b2101a60db814680cf174c51b40238a263b1a00bc017004637f2032c45f077d008e0118017062a206c48988351106116c40d8205120a07fc42f85d903f21204034806700ca08cca2593010c5e242c18985a30c8e16f222dc01711060c54489881b106a127448585a313ee191c3ec87df0e661edc178861905b6245c27c858308b6161227cc5df121d116e40d890b00d2160422d83432389127640d92cb120a45cc2d495070e8505fe331948080d70dec404402380d601942054017893a005c01192d7102d008e03280670301005e0338065002e04840bf849f1021005e32d849d093e019c00b89631045005e8d3851f00d6019c97f849f12c601ac0348023002e04dc4128fe91fca4c8440f85810afe1ff224ec06700ca3c0224dc6a10bf9120603288d488eb145c4a1446d891e1c42221c633066653021f7c3ef088633e42d58c66888716942cf8c6287df29fc558859d156d0f0630982f30c2a186c76d439d8c864fdc25787ce857315440f2857080f701ec15c42e58096021a15cc58d0bf60404043804b02a605f20d2c2e51031028e34086790bed01ee15c863108ea007417e807b0e321634005822f01463a5c19a882b11f1028e15c8475003a00dc2c680a3018b1a1c9c840a3862a08bc17e817709021c7c33d8719018a12ec318858d0016488c13486a108b2126c4af84f3014612747d4839d1f82157467490f107de06921cec005200e0f047fb40a3a27a4ff422190e9073a11b427c800520123fec07c843b014513e627c8365094a081465544f9834e3f121cec4f9073a53f41fc90d50d26430a27cc4f91fde1a4c7fe44f987e6154a221c44309f20fcc1ce855383be30da27ccfcf034e403224dc4711e7d12069388623088e1c7a221cfc3034e3fe215cc475003205d415c8471228a131c299896685730ae417e814105f224521cec3f306ca129462185a91891) (ReplayFast.packedGroup 6 0x1354a1a4803821e04c402b88028bff01a42e8824128da020c010883f075e1f1c2ff42418106311412089170b46315a48bca47294629d2485d26701b524269ed829491cf1f1c6f4489d891a0c723e9c5d10c5e1f4a41fd46d004215bc3168551035d078631781e0900700842bb8571075e205a3fbcf4902d23faa3f6c28128fa15da2d0c5a10b4616b450045a1936a16844e047d38aa20c4c3bcd32923fa17e23b9c39925c51cd618b81351fd60d8c2d1861e86bb0d749d4845083c30c3c0f0830c8e4b154444447038a9e25b22ffd425057245e2212c2b3298d09062d685a11549078615c94228107192c03487ab2392016c2a685d10c820084a3781e1048217fca36848d15ba2044212881b0ce253848c98601010a473c04185f7039e4fb411693ca848301a42a6946f0f56472402d85d10c8200840a9870328da1234a6f88110f8e4de40e782408e07054c325806903c21eac8e4805b0ba20ecc75d83d3099107862a6946f0f56472402d802107520e643e381e109a21a2433494e10e06464c8e046898a9a19040108e692806052461093e083c300843d591c900b60e643e386410a9a20441d4946f0ba2054c120844b1cd2500c0f88b97168208440bd8087249603348c981e11cd5112e2e886690ce219d48f9844b1dc611541448e2a8483054c7548241062517fe32083b31d76528411383d3188213122c4c5c708224fea2c0c00b081115f6095857c84eb455ca01406980d2162413a868903aa1de213ac0690b0209d42ff855a8b170b9c2c545ff92c6008454e86a105ce11d44a185390d0e4104309808102a610340bd86cd116916a6288868c8b1301a42c485ff0b3616a453681d5138117fe2cd80690b5229b432f858104ea0b9c31b8a9d12c61dcc544850f0e9a1d4c4ad83430b171c948e242758b0201a44b182750bba1624322858b0e6a168c61485ff17b91cd6034858112c609d42ee85890b16191452c8a6b0bff0d1434b88030eb2256a2c5c6450cbe18dc2cd85a90ee6296c5368a890a1e1cd221ec6910c0109d603485810d6a14f42fd85c30baa50f416286370b122faca19843d0b1617fc2d18c2917ba33dc13a8b188bff29645358aad155e29041a285fe887b18dc2cd85a91512296c5368ab5148609d61a28d892222093c3a990850e3610f413a458180d24eb42c047799852168c53547738b3616a42e58a888b1b143c63945898b1216322c0c58115451a264df85a3144917ce24684cc8b3b4d2423984ba8b1b2acc2d18cfa8b17323c2d18a868b13166c2d48ab88b03168c671455b8fda16043f6891714f112ee2478513060512d624a853327d90c7632186330cea12d205dc6430cce123c3194069817601a4325831c895b020c37d446f83121dca1e7d4db00690ec632185f310350c7651f848d062e46c418e85ef08ea2de218ec48d23620f442648a03152102ee03480c501750c1e185817506250aee18e8c948117512404540c580420f440a98ae3274a095497f8499092a0a4c2ca924f045a050c03f93ff116a102205dc069017617b41e78c1d0762163a05dc46f00d20f4405d8631060e132205dc06907a211bc06280bb095a163c15d864b062e0c349ae849509910aee117802102b212fc07282bb02021c4a256c46f076201a2237c0690c960f442ca936127c20f440108157114a217a1d8c58b0b12102c45291470bf50de63449448855b0d441a980e4832f0c2c18783511bcd031603483d1018a065c31883070999065e062822d00d2065c2c482ac86cb094c14b42bba48a231c158c6810cf21802156c3d1004246c43118629114a07c20cbc06907a23342062c06907a21ffc2ca40bb80d200841e8840b080653dc452896312a21b348f080332942125c08083c5248a0c1c41a40a58a36029425a84b3072e2222052c51b092217cc44483ab0975028e3bc859d18c1022e1488b95052901a603480a30bba0ab40458b450a3e537c29c80ba814701a432582270146029406294de814b01a411380bb0147220498586b5076901a6034851f055a028c2ee8b450115028e045819700d2147c1d882ad113a191474887f712121f6439980a305b60b9c17c8b2b133e2f4c0528aaa81470ab4034851f0fee0d0c14982b102a6028c0cb42938c5a12f42c740a3844e13241ea858b01460a4a158c3b10175065e03482ad0b2e239c611808a8177187c2d485ad18a901a604583b1055a01a405d85dd05ce065a045c08b0561065e44e90fb068a295c2d48bd2817701a41d882ad017616342628495178e3a443ec8db70c6e2b443a6898b22fe2fc2045c5ad011502ee03485dd07620ab432580bb06260d0c87d8bc68177054c61083171d0e3a0c59940a58ab60bc2045c5a7156501ee3e986d480d301a403d8307293901ee034808b02a6132c03d80a505fa1dda052c08b1d42188c034862902a6132c03d83b1055a05ec1bc94eb032e2f1a045c3b1055a22743258317178e3a44a0e80bb0fc501a611382ad0c9600842cb8a6f0b22239c1ea815302ae05642aa831706ca00d485d90b70616174c237806901ca0d5405280db107e17da034d0690af2033c25682bb01164fa484a907f01ee01a21d8c963187617bc2f685dd055a0d940a9890b099616341d8490b82a6258c35080210a3e14bc2a086870a0618043488935225a05ec0908b4515ae2f421d8c1530bba)))) (q (q (ReplayFast.packedGroup 6 0x4c946be812d025e205a555c1211d812a962868cae869b19443ec87db0f5e0d3254ec0db092a3cba548c09b012e0a5a544c7191e5129e62ea925c94df171c5ff46a98b8e2eda2dcced10b722f8c15486a89243223c49042ed867e0bb247fc6610c6e23fa176c2ed04ba44e419d807094db147c29c4a6b8a3e2f3252dc50d1415281e2e285c7140d29662e387049487190c2234a4186f64c8a517c54d1bd128963ec87af12e63aba50ed12901b5285600490b891e3175406782d711e20a42062c0c5170d1c0e5b7874c8ab7153438143ef8c7a542a083c55b07dd03ee07d8106845318241144a0381f2280a219c0f108651d0e3b98742828f15540a34233838e08ca462c51511891dce2a787728b6f19dc33982990b6e0a5a10cc50d04311cf6198873c8e2b199438a49338cc248621a6c6390699212622e884884d71734135434f881e0d3a106c2a304191ca61598728849b198412642298cd608a240cc0f71265003e0db800e86730ce440c4a0388be529200ac095002928068959494903f1994942480b8a16202a2a4cf55103d0dfe1bf85490ac125964a285c527622592223c6a1088d27062848b588b3b175412b44598152016422c413b8976109c070813b0b3926d602c83b8895f18cc1b684af274525b626784d514291ad6333920d0d69256e0a0914503ba13324abc3a32615245e33d867f05211bee28786fa921f04ac6cc89909213142463748ed8a1a32b2456c50d0a1e2d5a44bc50d27a9220e28987648483197c12044ff87460caa27ed3c519c9063e0c784ff09fa18c482044ff831e13fa42fc69104f60cea2c6c50d0b19212e38892e2907f1a8477185d1286214f2401ccbf09a628ba3fbc66119e517fe02985fe8fdb14342878c788d7b1af44568c2a8fa7015c01a45ef8b9233fa2cbc5ef0b2d0c1e28683068fa31434655474f8a1a2a3a3a4c4bb1da91ce62c28ae70b923182144c2890bf51cd6321890e8df7142463e46978c8a1a5a2bec50d0af91ad624a88348d131beca7045eb92120a422c8c6a11a6d160642f85908163480c05844e38b024b22225c50d16d10f1624c947680d30e6c03443b185ce408a1c1ce171f6a2ba2183c50f1505020e01980828607176444142d98ad607c215cc1570e2109063308abc810700c400f918d0bb2020a058c23105660a42034c54d075e0ec2004c069001202c401082410a6e0ae403485d101624a4c8e486110e250ae635085d10932055c263852d2501090603485d1001202c429e86a124e636e416c9249281d02c600486a1016206fe28b8540829751dc098411d891a2e22058c06900121a842e8811d02923aec0df85f70482047403485d100121a8415c82130bee192c0a481bf035602c4010856f02964e4c40b42b980121a8403485d10bee04740a481bf1d7615dc120cd31250211ec262414b8ba200842b7881728424fcc3e9814b062d06fe03485d11d761a842a682411dc601a43d58367227e17b401093ef0d21052635085d10c821ad469b81490706448c8bd828b04c5052635a86410f5647242f687390732098c2259428823b01a400485d112c604740198148823b01a42e88009023a258c75d86a10bee4ad4940852d0989052600f821517e904768e4918d239217443508601237a1eac02d854d28de190401082411022390c47640c596620d1459f408380421c4440b856e8013031404180690ba2192c004811d12de18b4313814910063b020a4c02107ee19044ab40b184624ca4058411d818a002408e864b0e6904760df85a327921d22004c08300d2174400483a3107d0026062808300d217440a98009141a0f149354009818a01a4041800900420fdc2e8864102a60c0c08e83a7072a15ac40881490a6e06ac3f6849907ca47140e793788293052415c411d80d2020c00480c50606174401083f702a619042b7862d0c4e153c2a89121084e17ac29b811d0426138c18391c5022250840e783910d2230da2f5c5eb299a1f42181c15300420fdc2e885770ae2517c89092810d1219fc3a785d10aee052418143c581c2038c01083f70ba219040a983cd141a477c45293a5078a126424a91c508f6414c5a08ada8fdb477c901932923fa033c1bc89088e9f20ac14c829720820b5c36246899c8a03fca2744e3a98e138c06780ac89c70084a639203265247f406f889705290c1e750814b0042047c3e881c9010238bc00583070d221d3c14a41498fda19a401083f70c82054c2718e4b0bd605248e282ad010205ea271c3a70ba200842b8862d102e4a04344867d09c64de23f6c66900421744320856f065618b43f642b9874e00841fb85d10606085415c91c5286650842fd430382a60e541d385d1004215c4316881725fe109c9408689080219f49bc830328291fb62a78e4b0bd6212c3e84749995a168c547414f829e0d4c188468981be38aca0840c5818a01a404185d125264724308802107ee192c18b821f0d1103160418069290e0312308c40100164b222ffc0ab237a513a004c5ff0c22189c316839f07ce190420684030e920024a6645ff8c22189c316839f07ce39b401083f70c821034201800b060e533400482890bf611e4a1045a183aa2872120c5d125c6369c2b840838106192c03485d1048251b42d08317091a3a847b394e68b4301a42e88241010617fc2d087ed1e02245c40187f6922f) (q (ReplayFast.packedGroup 6 0x1ccc34c89210e0a04ec03594270fda145c52147ed80121c14a838a3a80d7002432289c10daa01ac638413b8e0a29443ec86990e6614243f68945156604ec5d9494582762702490c5c5225a1b54600844715662ee23f6cad716722e6c74e8b34860f0c1c3f686e5060e2d94004855f28e612440958a828abf171464e43078dca00242af866d060e22b22afca510fb21e2439987050b8a1b5463a827782560bdc2af902e8403080413b490d81424a2a480c00912011b96372850f0b9651cc004834d09220dec090899d0b9600241a6838b0e0a2a62372c0090b961b942878705069a0dec9858b8692030d3449284908dcb172c45687050dca0d3631b834d0c16182491348f785ce02ea44bc90d16b9225623b935a91271c140c38490911b17342e58ac090931bec248483f8256124644a86090c2a4c621e2c031078907de2aa81f688b7124422d473d8cce45140a08669056a414a18fc663063d1aae28293bc8b1319842c4432d865a1cf2221d185088506f60de86aa903b03e444947f786be21223cac5130f2a3b523f0c42506251f362678ca28f8329ec6508cba83631f0458381b1140d1f0651381b1196d0c1ea3983070e091b961c58b728b4308a45e8857a889b0e2c1c38c4a87b754641df42b98102040a0f0c511111907461ed88f680d31904333888f091e20240d0806880eb472403a416f82ae12649bc40bf82ae16d2058c05118bd01d60588075017e13fc675814b103a19d4679832a816302fc27f81d080eb02fc27f81d119d6529c05f84ff19d62d842a885d10012190415c8253016229443f086e503a2192c0f08317027a01d41a187c102de25142ef85a082df24045a189f5024a05bc037861e8573002452887d916c202fc27f81d10c6e11343e68809057106be24681ae889b248422647cd8c4e33ca15cc2b9089a19b463f444d8cbe313215cc65f0a1e31320f0c317132d074628b823f1991072e1bd832a817f07443fb945f03961764325844d062e134405f832b0f920ae40f0444da8be094c2ec8153197e336c5b0832b074e18b43179121125628340e7809b18de50aa0e8d45f0fee094c2ec80b103960024325883f062e02fc9b382e70f920d0c18781570a6e25b4536930e839707440e5945f0fee094c2ec80b10c960c5c09a8009017e4d9c1a194a71fd61f041b185df1289072e32087f704a61764502945f03a202c432583170012225c3368977017e0b9c3e4844d061e0ae419540bf84a61764320882b012e38bc10f81cb017e2ad45c941cb84a602c44cb8075039650ac8e78290889b190412985d9140a1a8400482e70f92111c4a08343262e0b1414c8b950bfa38bc22682ad0bba11e479d83db0fba2a020e8c83f27a600240e887f704a620fc004945f197e0d0c9e985d90162054c4bb9317058a0a6471787cc997f094c2ec80b1238a162c31788f11056391405f4b938c8202fc02a81f0956b23c4722497792ee171c36a8ca3181920fe0a987f70bb21a845b0853d25fe11e494047f7907e4f4c00487f6912f36dc44b86450c8e1fb45c98ca1197d225e31b8651112e15ea3fbcab515e21fda403c991197d1fde3fb857a83a307444038f9b19464f7a4cbc62d0c4e265a679c48d073651dc3a4c3af0736239a09dc7491daa20241b4813a99d71234a6f94e902a63d9c2ad839b1681336e2ad8b6083ef0ba40fb4cd1891a054c9bc414b891a3ad4a6d814a99933ae4440848d0297070c0a541e183c215c2655c1530ab516ce1b585b2994704ac92090890c9d3286095889494c319945304c7f98fe2d9c3a64c878c661324640c2ff028131be19e86910bf5317e49582cf019e099a4a0c941257d281635085a892db25b462584d31409129e26784a698af143c5da4b139626171458743778cfa0dda626caf1154d10465dd8411179d31162ee824c8c6b143c31a4c41805600b42ab4c3b8ba236e261bca170822282261ac93502f530a66498cd5082233f2611c33b032930866018c310822306a60ec1eb1c152ff62ea82d50bf92fd6287850919012fc61008634951b14242868a8c9097205c42548638192021227cc86309f12f8e31c8d2092131044301434b806a0d2c9d54897912e143448487d8817b00f405e4bdd813a032444c44fb81ba414c27d4bd18c1618d25e3c50d19652b6e2868ada972f172c3374b95a81e126a49cc28f18f9098606f826112710f7e5cb8b9507bd2e5e8608f4d07d243125cac3f507ba3d3a5c4ccc1197a177c66246958cbe1a52495d3830521218e5c48b951971211e495884710c52e561c2838919252e261c3838918ed26a643b824f119d140627d85010d0e4ea44d44b7983aa30922d4c6670b512d9e2848c7a8c6b18e431a43df9ea20f7c86347f78cbe1fda511c4d314452d5e1b884c8968b130418748f7813a025c47c88f6930f0284967431ba69a261c01a41df83be0c6c7f943b780620eda5a0c4b30d0e15d2599c17d25712cae02d83b482cf41a40b39010963301641db473781d6472a13dc27b2211076607881d887b71cdc1ed92f71e8d2bde5458411153d0f6e85083db1e810fae31c83ea95d342bc837857f217d2b8ea11830e8dfb054c37e48e7902e239a484d50b12112b6e2848ca89383143c4e04ad78a1e14245fe4abd8a1a14245b34ab98a1a14246514ab58c8e19146774ab3a8aa06742754aad88ae) (ReplayFast.packedGroup 6 0xb9c9608d03066a060c1258385192e142c2e3824d0fd233e43cc8641235a16a466c438584c6009415841e3829230bc5f283451a0d05261c28cbd029232140f14149829214e41efc47b28410f0631d83c083c72e440f18be4870b052435085d50c86145c73c85f9058614ea0a4c6a10baa17e40a48cbd0c86145c73c8b9117ca17741c28731264d0e1687c922d1302060c0c48cd92692147c34d8d068293052463385f9093e2e4409581e317ca0e143208e711b362cb409a817716324ad41ef4385867e19a4095850d0d4217542d4826319b2325c1c294690f0e4b043cc93551a05078ea3f8731245a26040c1818928ae33620a4c475197a14340a48cf90c7230bc35085d51b720b1401282530b52336433191110b8a340a0a4c25312ae32f4286863b18760b1432086a10baa16a466c86630292146464b8c2f190644420a4c5d50d4219042d48cd904d230bc73c8d0702922f940f18c968bf3175435085f9190a2f940128c2f1a0e0b146c487530c0e336434c818928aa2e42303c6a10baa094c2d441e39b121d4487c87530f361a641a281891d8a511c303861b0c1e078ca858f9d22021c5a642c6a10baa19a419f8257197a18ec2fe82c5004a098c34685a9192e140c66c848b0cc6320c61787670f3e326468190ff03064b02641c5c71a0514a675c8529261525360ff8ab68aeb19042ba86730c65077e00c8029126222ac4a681390256077a63fc03b0dfd317e27a949e823f18b4317811e989b0074a624b1fa9a22344a6787ad159d234655894cf163917be2f78b1e8af73bdc891913685eb19bc17a857a84ef1e2439990730a1a09da434c2e7078d218e00488688fc30024382450180124c7a27bc01910c510ae39d874515650dde2e88faf085617447d78377150a17ea266c213042200d21bbc50106ee13dc62688d10ba23ebc3f082130a9238947da84cc8fc314041bb87e11c56392c0c947e186ee313446880da8a030ddc27b86670ba202743208b610aee47243f083af102e045c28047e18ba22d849528faf084e038474b85510aee0ddc62688d10fc2453c06d81928fc303442bb83a706723914a2c8e9a8a0318bc3f043778ba20ddc2b88c5f06ef17447d7862d24ce0ddc2804c738802132a62fc5d11f5e4b8c02d8641013a2042626c5d10d4217dc95292e306d22a123e7c0f100f1101e7da84068cf7043c1b687ce844b19ec11246a58cd219643524b5f8bda166257bcabb156e2bdc5af45a180121682600c0090c8a15ea5ffd2b50bed08661c582188b13141c2c445d78bae4da25f8c2071b952a3e31e931a8dd726f42698a8e8317117421887f4802b0054375818a96db3bec0b5816d16d90ede00d83b697a314344dc426184c206545384a6980ba018c7a141c3838604c43e38a689773481417b4a4f949e2732235d06308d641aa5dbc0090fb926a64d489a4973747ac8e7829492f70b2c13c4395874e0e544bd8710972b02a49da4b938bb251625b9d20328460cd20f8c7c7006a07c40cd8b6496cf190431686270a9e02fa3a1c1ab006a084c3a140bf8f8e02fc01a497b82ae288c234823086c753a41e58888830f04d480590e320ee061c4bd836288db11b4038935296cb0bac9c74b438746445a59cc51707c525be27f8ec11c9649a2392c5d112de3b04a3687249613177c2e4869480d3199c404806919e52c0655680748883123c3338643088237c2579c56f0ae2016c0f84adf95be2e3a1ccc399075a1f1a56fc12b19752b5e1bd8be28ef307943bc4ab582563302541c12b152d29b60958b0494d7521406b80d501a6027404c93850ce219f433f83910cb22b7a38ac51f0e2929862868afc948712340d083e29477197c5304945928a26bc10289c8944f06245bd4a2385d651d2503d2b1085505660ac83c893eb47b449549bb8a36113a4cbc50f16cd25de28489ba928b081c96c46a585ce20d22cac6a524e21652490c1530eee0b940be43a19b66146c11f400d81520e84006453ba0a614ea489c63103e124065118cb2917f1f3c424c03326f920fe2e68bf08acb0dec2b248298c72173410391068fdb177453587fc8f2b1d6c6df44a78a122c221c4c389094d06c603581f913f501ae03a806b0276321403a806b0362261437d41b1827601d40358b5d192a01d4035813b17fe01d40048a510b1a2edc33487d721f21f643c487330e0a170c3ca82f726fe2bcc1298c9104ae06c4639902f0f9a0dec05193b70b16323c1a188be8f2b04840958eb918e516363ec87330d322aca09dc58d0f2a04ec3f68075001201ac6fd870519d11fb6004806b00ea3ae44c28121109104ee3ca858d00d601d42e38ce50012190c75c851719fe048409d8b3517bd1e56004806b00ea2c0444b8705171d1b9637e852b0f291636372800900d601d42c687ed0f832dfc38287c08fdb01ac03a84fc8dcb01ac03a858d0fda002437247ed80d601d42c688970b8e44b465b838304a6334c67f848b0256171c004864514a22cd498c8bdf05b629b441446e58e0a32ec41f8b8e8b73094c1a0455f881e16e2058c0b128b10c1e1c584aa80d70c1c035855f0dca51cc70f89008dcb157c372806b00122dbc3828b648abf01ac37285c5191104ee223912c80d701ac18386e50abe2d9428b8009027614244c28c8282770d34489849080d70c1c28b86430dca002403a8a510fb2))) (q (ReplayFast.packedGroup 6 0x629d906701ce03f407f8f2920b60d5c0da9069001e0004121400f82da1bdc0e24003a0ce003c05e8fad00e641840018e311c66118c22f845d20de418c83284bd08924a9a001d06900fa3ca40b690670dfe01cc830807d1e52003c83380c91c6238cc001803b007a3f9481f826b20c610cc80884bf0cf509ae05e8fad01fe01f47949069001e14ec07384c320221d5c0d98b0a8487017440c826a80e741a403e8f29017a3eb40b6800f26a201ca11cc45d20c902f603e8f29007241a4007853b20ce07143618785033e409411c9061048610bc21a80bc848714ec83380e7019a069c23f8fe508ba13ca11cc07d1e5241a401c853b038a1b0c3c29067001e03340c581a70a3908de1948fe480fb003c29d906701ce033407e8fad00fa418421d81a7033e3f94812832900e208ce83284dd08ba1e544ac40ed8986404203ec07d20c604040078e311c660d9c2008f67097a38342fd407d81fa3eb4834800f20ce03b4830807d085e10d4832836918be105203ed06720d2003c501877d0dea03f47d681a71fca033403e819f09ba0706038902481db03f47d6932f20cd0306833845f087614ec073847f0efe484c16940bda97e419203ec0cd034e0ff428e407381fa3ca4831853b01ce00fc03986b920ce475c169400fa0d601f4831800f1f5a023c03190670a76207405e906708c214ec0608f290202416c150829d20be41640e0877f0efa484c36380ed29164192076d067046603b481f81e721ba0cc420a4233885e10ec542836920c103060db906708c214ec07380d101821dfc3d2847f085e10d421d906520c208dc95940c1807214ec91a8238817b41bc031853b20ce02f43f9877f0ef603043d185e70a4d030629d921311d502f604790670a762072007c07d20c641ac007906b20ca0d840db80ff20b6018c83384610a76039c05e9059265a244205ed06501fe03f483380cf018202f4063c2831cb502f67948f3b017a40fa060c36120ce118429d92de801f03fc82d906708c214ec073800f0d721b0c8eb8785018211fc07d835b085e2a14837400fa0ce118429d80e7001e1212060c53b20ce11841df400f80c6419c230853b0efe1dec90980c11c7e003a060c0ff20b603f4794906701a20a8c14e906f20b20304213828d00660d6c14290dd0f9615e419e40c181fe416c14e9059054641bc07e8f29018e419a03ed06720d6118403e823320ca0dbc0608fad01fa03fc794905b05460a740e0906f20b21dfc5429235018f029c22482bd20c23cec06340c1a0d6419c23080c10d961e140e040c1a0d601f4119906506de03240608f290202416c151829d20de4164542842f228a03b40d38515207e3f94a6b81e70fa5030611990650182419c230853b01ce090c35c86c30f461e142294243807214ec11c4233a0ce118429d85a50efe1df491a86f50d8e08cc82d80ff02023eb479480390473071483442338a76419c7188e3305420a8c14e905f20de41641218fad086a03b481f81e70466418402d82391e52161c1c2423392b2137427082332049161e06880c906ce100401a83d70b0e4fda11cc239113d090e82c906701fa3ca48368243207e0a0c8a445a58a76419c073847f086a3eb407f88fb20b501f6833906b08c201f47d680fd03823ca4833853b01ce112c278c05d0efe1dec91a800f000201ca0e0c53b20ce039c242407da0ce41ac230853b01ce023c03e901100be0704278407da0d606dc047906708c214ec073807d09e31a3c369877b09ba11fc217843509e101f629d80c91c6238cc02e8f2902021694200807d0a72210483a93b7079613040f580be8b4b14e447e453ba0ce41a41fcc3f920d914767f284f386524192278d11520c90ffe1ff906c8653067c8128111065112b60cf88872049112e0b69068882b067c8124385834e3f92135c77b1f2504fe004942681730024987406f978e2b4433393d30a0601bc76f80b90012294432287d721f209ac28f9167133e2b4433393d30a0601bc76f80b9001204fc53083850fa2509c225438584d60b9c568866727a6140c0378edf017219140048a510fae43e428f916706860cdc2798e69154a1474476426b95a2140c552826b004e38a2135cad10cce4f4c281806f1dbe02e40048a510fc61d6409f8a612a122654823874e827f4f4c568813f0fa2199c281806f1dbe02e4135844a827f2b4433393d3123a1904552838511da1eac2a6877303560eb409f881a870b2b4433393d30a0601bc76f80b900122f1c52887d90f7a19b42a585df176e16ec1a18f91133d09aea83874e80df112c20a8995070a23b43a782cb03fe01bc3e885450b3e446c13587b50e764a42037c38511da26543a781ff05964f4ca8689670b4a12b438587d9049227dc03780b90cb60c5452d44ad8e9e26540ff82cb0cda1c6c39993be870b26541c2841584a629821c2c74f0cfe0e14134834105ce1a14568854d0ff10e16225866d0fa251cc05c938503aa296a0acc0d302b109e631392970bb21dcca25856f073e09e48de8ee284f319dc13c808709e2033c20a829484f3199c8ed81e3828212b417e821e829333b40a48b2103c632f45c882791a0617244a68b0284f3197c68341e3956e341c6178b21059607545168b9103fe18f432f82790742325a0a4c5d50d4205241a185f90bba078c334833f04ae32f431d8d070cbe) (q (ReplayFast.packedGroup 6 0xc00790632616130c0879359179a01aa01ec03d000e419c07c906102b6012c08881632049012e003906120d20fcc836403d827a001c0018071204a00f4794804b261604e201ec06d030200f203cc04301b101c60388539000501c604c805f001e418c0039061000211dc0e4888700e2039483284dd053602540d9906708ba03e49cc403f807e0712007c003001e001c985400f801e3eb403c80ef202101e609e83bd000e41840018043099614ac2978071204a0574833400f801e000c003809f0939003e834804300020b3c7d6800f20ca01e4808934b017901e6007906508ca00041678fad000e418421b906907ba010c6d5807d0eda1da479484dd2262305c3a59025022201c40a78198801f00041678fad077a003c808807908d6067ca799024801f41a4003906107ba010c9a58f2911461ae48eb92bd20d607340074079a0d2001c83083dd008636ac3b491310ee21d2c26d902500d604449ac4007a0ce01e483190690086000422f83e101ce1dfc3bd92350182419407a8fad11463ca412890110366001a07ac449059d039e03c9063041e41a2060d06907c2091a03cc05920d2000c0218001020a01e47948401010a22d40b8849f2022419c29c80e709b21e445b5852b23ea01c40604079a0ce01e47d68039020a41a4001804301ea10bc21a9065222a1bfc230852b20d503d6021906907f6228c361878501d211fc230845d20d612b48324079a0d2010c83381331e5203d41fd81650efe48d480b8079207e46f43ab413380b200042008086820b010c0008105021e04448089025037204cc7d682cf20ce03f491986e30f0a059426f8f2882cb419c00082cf20d203d41fd811a81fb010c1ec84011e5241b407a811b0efe48d403c80fd27d104ce0888414823710bc224823908fd03be08788a0819b10bc21b8e2f1f59000e0b2906120d2419c07783d900860004001840104a2418c808845f0366001c3bd820e800f475c8fa8d0f077d000e83380f9019a41ac0b2906100b241a407783d900863ca40038fad02d2228c0c086c3039a1e14194906508ba000a003c0f90086000404b91f7059e10bc2249065012a117423f877f0efa48d437a81c5202e001c81f8419237a0a0c941905b0c9a090c82f40cda0ce147c0b2906100b203bc1ec80cd008603e40b3901102d604cc26590250802046c3a5416b8a3e31cc0c04169819a04cc20a4167a0ce03bc1ec800104a23ca43f981b701f2010c3bf878109e248d437c88a300f2405c0ec8fad059240fc8de905a82cb419c07783d9008600040b2906b08c2059c80882511e5253e4361878502b61fd20b3c1b701f21184021815b08fe37443bf416586f603bc0008165202209444ea4165a0ce03e407783d902b6059481281110392221c119819482cb419c0ad80ef01f20f640b1c0430e961b8c3c2848682bb247c169415b800210bc21d82cf1f59046e794804322621afc45180791f5a1d5c07ed1bd0fcd03be066865b20d21344000892081b3228c4508fac819b010c8339069019a036407380ef030227f2077c0cd00020b92073c00107da0fec8308f2900b2021a06cd06920ce0fe4834906701b2418c24f8043098641ac26c876f0a49036606c848d077a132206cd06920ce0f84066849f008627f426c81710ee2381c79440cd87b241a424f8043000241b46d9865b059e3eb406c80e70ee21afc4518f290802202406640e78086136206cd067000236cc1678fad01de0f64834849f0086418c22f84d90ede2212066ce2f222a23e40048c8a81831d2c81240bd9e520fa403ec36108ca4b7c4514073a43e22fa021c15b0002112c79480432022057460b8fe48087112c794800120d205ac1288fe4807b04c40288072800710d423f4001819200f47d680fd1e5200040ad81691fca01440e14001807a3eb407e8f2901fe416c000906b20ce14ec021905900060a0c79d870f0f9d010e02e8093053a2072001c03d1f5a03f4794805d01fe416c000906b036e419c23080030c5e18c407380cf1c6207cc12f8443065e409482f809106ae52ea01ec1a71fca00f4066819f038100f601e9025008601ce0cf8fac80870004001803d269240940ce8fe50226228201ec003019a046c06c400f834e08da000c00320ce003c8308001007a3ca4a7c86b90d86475c8fa878505a6418c26190110e96409408d818b110e419201ec001001e418429d9067020203f401e905b1f5a418c047843b098641a4808805f0366069c1068fe520de012c02186c924021dbc3a584d9204a127c8164043a0ce38c4021819f04d209b48129059065a4d1a000c001007a418c261906902ca404201ec00f20c203f40608fac8003003c830800320ce3ca401e906308be058c8348305265e417c0008fac807b130c0b3400fa0ce003c22f906309860c44833800f08be418c261901120d241b429d80731e52059c46586e30f2e002426d400fa0d2003c01e8073800618c4064804f00e613241b387c680e70c14001403d801e000c794803d060a404201ed06711961b8c3c28f92801f417c0078f29009e41a40078f290202416c1ab82a1036a00047d6808f000614ec83380c9007a059480884c320c61f1c031835b07b500f6047873711a60ae440a400f836a00047d6808f000614ec073805d007241a40e286b923ea1a3c153819f23a2409480883331c49) (ReplayFast.packedGroup 6 0x130c0de90bc80bb035c06a804324f617c2025c09d004242cc04b8fbf111610d485a4043801e0f64021857907a229a402580990136025c04e80211f7e3d2c84090b3215a40d407494b908ca1da4909913114664064184909f0376249a025c6410086153401d81e5001e087ca0187110f55010e01d91df01aa07941ca92e30076477c06a81e5232e47f4317946b16ce055c029805701be4ca41bc8b73032620ca01dc03b16c215448e4800f0086045420e4043809600ec8b683e700ea47240a48b610c4e18b40078641084a010c06a80d7134a17c42ef8234808747245b0862d0c4e1904212916d07ce01d40a4804b001e0cac2e883a7008600ec317881702ae0c4c02e9421046a177c678405d96c218b40ab8a0c80970cac8e483e700ea45b427f8cc5001e1744021806f06f6327c68485c71732012609583c080770f9c03a916d157e45b41f38075001e0cac8e485d1074e00ec5228b6110ae205c1298a8b1576171c42b840b079a4a0433e80490bf61a440aa818d2242147c57b40498bea178414840438d42010a01dc3e700ea45b454584ff152e142c31d832b074e2d8442b8817157647240a4854300762afa021c53d127a4a0201dc5df0c922a2c2e3858923121a544998a9f0686147c12783772a1e064452f400f80760cac5b08401074e003ca3c8816801f00ec1958b6108024bfc2e883e700ea45b404d8029012e00841b2800f10ee05d49a2403b801649ec021803b008b035406b85f08077010c005927b281e00ec026881725c6100442581e900660c0c021800b0c8247846e68c3b102220349d240438076002c0268043102e0c0c42581e90bf6040432b8de32389010e2e8853d009a026404e80c901a6035c8f0804308024b8c2fb862d0c4e19f41c88ea08087174429e85f701ae034c04e80990ce219f41c893a4807f00a40178af4807b524c574403b801649ec026803b23c2195ca27403b8076100424c94e68077002c5118499006200a4017800b24f601348b68403079a055c3e383e50626073c1ef83170102039415a85fa801f15dc2b883a7030a032440b400781a6072408f803480070cc4a154001800201c47d6800720c2000c2178e44800701c47d6803d0006017454440038076419c07c800f20ca119c0db809500063f9401f921724ee48740ce90250096001c830906701f2003c832803b08ce06dc04a80031fca010c1b380451e364042022c00100e23eb4003906100aa02ac1348097022e4e7c71280350a920c6419881db1b5e416201fc0711f5a001c83080970076147c000829b007e4044022804b009241bc15182a920b6219c82c404ba0ce418c02583e120d1012e007906506c2484c0329066809311e407284c12a01011683380f9001e41943bf911e807f000c7f2803b20ce03e4007906508ce120c057877e800f00f40388fad20ce003c8328043000e2a2201ec03b20ce03e4007906508ce000c7f283d9007a4184022835f086211fc3bf8761291241a201ec03d20c601c47d69067000203f4722403d87b201c47d6906701f2003c832800106c200fc8308065242600f201fc00f20ca0d8401d906701f2119c2188968807b1dfc066403b801e419401d845d20cd00ee834803b07fe3ca407780bc807700fc83780d920be06d4834906b001e419404a80031fca000401e8f29007603c403c82a70096235201ec03f20de036482f906b00063f9400080c100be0124153803d11a9017e835806320c6017c0764049a0d600fc837847b01b2417c0da800f20ca02540018fe50002213c39580711f5a025c024819d0156409413481c901ca0adc82d835705a101e602e807c807f02f4834906b007e0ffc794807920cd00fe06c905f055e06d4834800f20ca02540018fe5007e3ca402e803b01e201f68d081c4807f00fc83080d920be0abc835800300fa418c0319067001e419404a800101f21b5c3c280cd8236391203ec40109862cca01fc0d920be0abc0da9069001e419404a80031fca129401f8f2900fa017c80881a71f5a03bc073800f20ca0d7c0018fe5008a0e343ae875b082e13740ce939f204901f60079065012a41a406c905f036a0abc01f8f2900063f94066807d01df0f6438c40cda0d2036482f80c1001e419404a81b5055e00fc794835f00063f942528045242e1d84066838c807f01741fa80f1234200fa073c42f1c5d036683480031fca010c83380d918fe3ca206cd06920ce000483580711f5a025c326906f00f203e406c9063001e41941b0906d22aa484c3bf820e81b3000404b864d20de073c007906508ee036407286b105360ad482c905b01f61e0c3fb87a720c217a41b384011b4501e6834800307b20f8495c807920c50366007800104e2073c3589282817b01c47d6400f80063f9400780bd20d6221c0188746817b01c47d69067017a01248348461013a000c7f280011c5e10bc2249061008a12941f680c108fe1dfc90992010ec24af40b0838d20c640441ad84711c4a1f1c0cb40c181f2419a05ed06900063f94794803b00861b6c833407d834e3eb203cc4c302f901c6001838480db3b8c3838b608097000c7f2803d8392003e0ce9024800f53e46f6818a8007001c001800f261600f4808810f000e4184834934b1e520fd403c400f807a4044003906120d2000c02186bf0ee24c2c9a58f2907ea136c003803d2022))))) (q (q (q (ReplayFast.packedGroup 6 0x21c2e886a1014e4db494087ab0a9a472429780a70ba21a8430986010202017c389918b1d7251b400b40878a5a14bc2e886a10879020e05780a726da147c2e8802b003200a401680970192008434f80d9010e020c12981e304ae0ecc3d581df256e1ff40a8891a8107029c34f925f003236dc015809904e6085403a899b135a24c44d288ab11e618f404140d98ba214f40078713008903362e3881e815f17742e8853c81571b542ef8b98814f2f3428c85d10c821a8406691c9014e281434686290c4e18ac13c857503ba02ba053cbcd019a4724350851904a602bc2e880d9014e11cc055801f03c210b206cc6a1179a17440f0841e819b2f3428c85d10d42038c06c841f007a1644066834081b3174435080d881c72f342e886410d42281420f80d9a37a1802066c28704f21ba2060c41117d101865b18b9900c22dea041c5df0a9619242e38589230e24cc1a18345049636545e7407d8a1e01e62e786ac80e307e4035403d80e200f433f8079003a0b9c538807d0a2a020c2e9844e817b19245844083953a01e402a82e7092a01c401e867f0cf2174c8f484f51ded01e61738515007a1a8427685d300e219fc54e84950cf201e472381910d6a4aac19e808301561152041c5d3169215ea03cc49508461d1c3b591e8807b14541ce851500ee01c42e98217007a3b8c8de8454807b199c03b80710ba610841ba82170d6e39a49404001807a000203bc6670ba601e403b842301b61d1c1ba8083017a0b9c6ca8351298e231c2fb40bd8ba6199c03c807701b6108c3a3808306ea108403880bd05ce365415686010bee4a040808e0d0fe2030417f84c8818345e43f3861e817b174c28a8bdc806f251401b40af8ba6115444c80a781fe5172045c45b079d020e3428625227102062868ca280fb13d406d407980e201dc2e9842301b640ac0fa871f08421804940926f03ea07cc00e85150cce14cc36280ff1bd204649da40778ba63bdc03885150ba639f444c40718ba61454333833f153a01c40c780770d1a009403c82990522029c46a85fc80f301c42e98515067e199c03b868d07762a7403c82831ded01e60128625067e29e42e98295078e029c32685fc80ef145419f86a100f201c403b80a7031e2a7403e8edd09ad01f628a80711c5901e603885150d4213b403b833f031e029c12d8e2d01c901c654e833f0ba6145433384f5084201e4038807d0d1901c619f8625004a410495f91390d62029c038407d88422a7404e807d0a661a4203ec07908462a7427a809d0a2a0cfc2e9807d229a00d44118b9480fb0cfc14c89170152097401a4079953a108c21084f5013a199c28a833f1dbe174c017801b05de0ce482091390d621a44053829902ae2d940819443001645da03bc5d31ded01c619f85d3052a0a649da825d104501b607080d101c6035c99c861280cb07e42d040618b121b52013c40f06f6229a00ac6d5095226c2001c0090daa192c4e8831700c2472482789db128a17142a385d513c629443ec87d70fc61ef487c875900c617740a38003139e0d146c4909f058a50ac045400393a21b5403091c913b600243258317209e25142e2854713c629443ec87bd0fae43e403185dd028e191463889b103fa198431b880f00ca0d0c1a8930f0a3e009c8599357000640d41a780150912042c30e4065867e0b9c2ee814713c6427c1868693044e42f450084c3215a42e41ee88a513a5018e34b80430b760d0c4e7824b10d1018636a81f900c2276c2e285470a02278a030c64b00120c5c7448e8b13a2204c2a687ab00b6278c52887d721f201842ee869700860d0c4e7936705ce079418d40618f56016c2a681470b1e08541b3881b0932133202fc7ab239215340f1861100d90176316856b0971014e1b884c4809700e434e915b007332cc0258bbf05ce00e457e833f195e32c4004806f14a21c143ef85c313161edc0298cad0bbe1abc5db82210686162c18b830a80a71904173803915fa19a449d91c90a9a0844579404b96d2301c6578cb1001201bc6598705183216c4021c345176d00e66038caf0072075450540398cc2172494f806f1962300465940379396276c0ff89be802714640354005808649ec01d800f22da19041ec8a23043e000402580390026002404181490afe017c0308a5300ba3ec47758fb90836014c8f180350d7200dc02b80771d8200140948a9680c3004c021800122da49ec00481490afe012c007821f0076190411e8f4300a60e54206405f8086288c01d804b0026020c26681e704ca45249b3405d8086003c0098009000215641ec805d1e66106c38487a90b5d017600980090ab20f64390405383d22d140f540138072010c000800f07b23d2c02e80131f7e017c8404039801e087c021803b0096288c3208053102e0c0c8c682150f8e07ac18784c10815004e02e800f1e96010c93d803b009600042ac83d903ce49e41ca8fbf215200e444f827b25c21ae435d90972166478c3af829f0446004c1c7842f080d017602e81530086003c3ab803b0096288c29b896f234a46f4160405d8086012c1fb830e8097010c000800f0132026c0468097013a00847df8f4b210242cc81a80e9054a012c02e9019217e06e4084832480bf34e444f404b87b2003c021927b0096000404d802121020a947a580971f7e03a404c9035013a42cc030805d007a) (q (ReplayFast.packedGroup 6 0xd20afc15f13da005c06141618a161d320afc9f313e2002452887d90cbe000c13b89e702c2057c2e289ee82bf27c40af86e5018505860d889e482bf000c4f485090922048497c82e282bb183c0adc0090ca1055631e8245103e19bc16281f90e8a514414841518cce0bf4983414f8b8a300209ec43f00e904ee3d78205142101968b689c500ca04ec4df89c30012271c3228c7106f62f44032880912ed01968b689c5027626fc09e89b70b960194035413d82a2053c33e8493027626fc8b689c50006002409e849082a3053c33f86790ce245b44e28009000626e404082630dd5053e8b689c5027626fc0018009284e26bc2ed814f136619a419f8a37137220bc09a808110a60054375414fa2da271409d89bf0012000c33282dd029e0d34886837b02424c8c417414f827626fc09ec5c5138504ee00b89bc82534964094406380c6242a099c15f26bd00fe00d803e825317345f8411f862a29aa08ec50b060d046e0899358822f155456441118a0a51a2087c3a319e5042e31c831e82130b0c5fe4105892e2d5a081c4e3244503fe334854d0c8217640d5808305ce0c6a07ed16d01eb154c53f80f514e629f400485c700d6143c0fc8a4701f318dc17a40f594fe29dc54080f514fe002407c40fb802e010207cca4714fe2a0452887d90bb6298c53b85530b1a2954334833f002e010413b825714e903d651c80170082218c52340ed8ce209e206cc58d17dd019e0048a5080832fcc02080ed18c5010606c8bab0012019c01e8c4f18ca010428487390e09019e6328a510fb618dc0208ae70aa601f461c404197e645b463180410d423152020c0d917563184033866d00823152033c0d91756319432280090ca21f6431b833f0cd2542c3828c39007a019c55c40d996a203645f980ed83aa4a7c4ff40d998ca318c0049253166a07e4090806b25f243c2020cc6500121c142e180d90cd2095c63280090c8a19443ec87330082313c01e90f100d64d045a840d9867e1ce2020c00918ca142438282e701b2010419b40d98b86002432286510fc61d641a187dd06b21774162849a8083002463285090e0a137432286510fb21e6c3c487330dde240c483818301b2310c7278b5121e2048c45c82f705be40bc21c804106be1a8a06cc11d08d9031603787cd009502e636a80b916b6171c8b68b850cc203b45c340b9a2da2e1400480d90daa198407a8b81167e226c07c86430da22dfc2e280b9154e399c333803d118a123c0d08ed5111247e205cc643169e03d45c080ef09aa4be44ec8253091a04bca6f812d0a3e1a945c380c5017103e65c28b4f01de226c037804b227a0fac32a8b7f0fb219042a687ab23921e2494b837b073208440d1945a81b31b5407c8b7f0b8a151c5c3866122da2e140048a510a021f640fc80d916b636cc50c40f981ea2e04077889b0a6e055c24c825481eb03d49fc85a3149503d62bc916d170a45743ef87b7170e2cfc07780f50daa177c35785c700861f741108b5b01860d0c01e805e81eb03bc2bc916d170a45743ec87bd170e2cfc36a854b0bbe16ec02187dd0496030c1a1886881e3171c92140efa7f22e1c32f8ac70daa03bc2e480f1180103be0048ac70daa030c1278b8701de19140378e6701ea2dfc76a865109764e743ec40f5958e03bc0378e67091e483c5b740f196de00f473340ef8daa17243f08b8681db2dbc60040e980b20caa071c7730e85030e07780c300962cc40718bd301e21f645ed865f04ed038e0718009018601bc0348e6d01f1038e0048bd50c8e19443ec87af0186012c598806901c607e407483e701da2f4a074cbb500ea03a2071c0090ca21f6439980c300964aa459840c3966245b45ec80c301c61e3c5e940f1801229445ed40e380d245b45ec80091662521c27f8bd503f2191c5dc40c3966201a446080c317a61c945e540c3a2da2f640048121166201a406181b11769015602a882a80d303bc034806f00963c240048ca3166101a6078916d17b201a40fc8075155a03d44f54069966245b45ec8ba914ae16b403480e317aa191c32787d90e660bdc09080f1166245b45ec8ba914ae16b403480e317aa191c32787d917ae4bc41f78bb481c745b45ec8ba914ae16b403486550fb21ccc598916d17b203c42a680e303f22ea452b85ad05e20b6c05d94ff0da203e65ed8bb514b22f5a034c0ef175213544f580f1028a01d40fc848d0c822304004815329d2156c03486751bd207aca018b3105b61d2417881af0e760f4c3f186e117a901a603494df091a0f8ca6d823f005e0ba40f2880d0b0103c646080f122da2f6407a89eb01f23c2405286430a36007401782e9047e054ca7494df0d6a08b444a831281f32f4c8b68bd91752169c32a87d901f62f4c07c8b3081f72cc4078812102564be402540f981da4bea07ac1d5174103c65d48bd31662295c5da85cb070e2f6c2d582050ad21ecc32f863918ae1cba077d16d17b103b61028a5681d308ec5e940e7862e2b8a071cd7d00e90366217813a80c700f450e4003a2da278400189db002e2762001c64b0005005628c87008007278400a800313b9005636a85470b8a27844e893950fb21f5c3de90f913c600542ef8062802b27244f08645002902be19f83b0802f261400b40a7a85617aa00bc0170a71021e61b8a30810750dc2b8405f85ce250200bc52d0106) (ReplayFast.packedGroup 6 0x144321848d00aa02140278053023e01cc08382810dbd01ce4248c1c80a7123402a864300a64604027808500e6146c5958085009e01443ea899c80e7014c321804f091a07ac04280b50435014e028804f010a1234313867500a601cc5af80b129d612e2039c04f00a2123433a80850502087c03994eb05fa538425c4073809e0144246867500a601540428073050200cc33386270ce619a412985991ac2437472082951d7212e43b1880d01da17ca039c48d0cea02d4313864300e602c4a1491f3190e0542058c6670c4e03448e0821f16be0bf4180895a80e719d4313848d261612e403994eb16bd01ce333942923e64d6c2f9828101d9014e33a848d07a60f54259805100a6008427b86de80a750a4333805326b61234313805100aa060418e4053891a013c33a80b500a2035475c4051809e021402a94e929be11dc028805307a601cc338866728524d6c3f88c2680e753a41e9848d0c8607ac90f9363104a06ba029d4df29d211dc321823f07ae19d41b84051a9be53a423b8153009e021402a848d0c8609541e58c1d0ce2199c33a818f2851013e042805504a61234321805102a602c4064804f04aa02fc393805306c6175449581ed23da01cc8bc40c9816201440a9805504a61234321899d096604bc3438675152224ac08291ed1111013e058805129d2054c0428d5b29621d041b38889006a013c0bd40b180a2054c2468db30bb64bf46b783ab0319014e0158097188216dc319405180a202fc24680530966536c06a407384a619a43398667016224ac57f82590282414c8be405380a202fc6d9808500aa094c24686430d0e19d428b8513096237a403982ed0192155c00f837300a644dc9cb40c9891a09541e888af080902fe6d9808500aa094c24686431d6a058c4ce889d0d0e19d41d2802915221cd4064405180a212346b780511d72047c05f40518baa021408f805504a6123432180e9032e007400f805128b216dc56e8557033e24540d0419f81d24b520cbc0e9010a01542468643032e37a40cf81a703de155c48a84c8834f01540cb8de901d2047c0d0c3171179067e02a819701d2190c082419781d206342468675096506361298a91010a015424684c9098e0d9c23b8f67076a0634338866728521fc49ad418d891a190c044883481d303a402cc05901a901ce03980b081db320410f40e9a616047c8a180bf0a361162042c055010a37a40768cab01d2047c18b40ed81d201540428de90aa2123408f8ec10746445c44180ed174e4de40698363031903b676080e900aa02146f485510bb2047c1298a9106c60c5a074c00500aa02146f4854f0aa21234734811f04a6190c2da942502ae03a428b851b01da133405f40ed8bb2006427b8a910fde15ac0e840e98c86015424680851cd216d40ab8de90bb2094c07484b900ba2a443a440e9810a190c02a848d1cd216d40ab8de90aa25094098805701d1021633a87650c4e4b1c07686670ce20154246864309660e6c57f8141010a054464382ff07aa131c0c7c54126b505468ca821e810b050433a848d0c8608fc0a8821f23ba02120a8c1410c4e321c17f87e4823f015424686432a2a05440a99385023e0c54187867103de0f8a0a8d5151d6a1234a6d815101ab022409840c98aae3074039c01d13e901563178055295a01ca045cc03186230cc6108a3c80e7015417582e905ce18ac129848d0c864bf44ce84b300e61a1c058405580aa0ba4175808b012e00d4315874910920e5c173825311e202b2045c05505d60ba4315825301163ae40988b390192035492d933904ad022e17382e905d6022c31585d5032e45b43a480d3111e33440c7419785d20b9c129882b00aa086a045c253091a146c2ed808b08ae487ca2c418f85d60b9c31582530e92034c18b8b9b031d015617482e704a6016c02a4163872626720a8d5151c0102fe035814a8053055c0a8849901120954014863f02f6039a014c15701120544a0a802900362d940cd84990062055c12a802f1bfa02fa0a8c401293504660448031003600a401786410ad607c2073c15705d600bc073886c8113022408c8157005e126412a82eb02a245b4073415182ae0bac6fe830c82972de45104089823200c40a88b192962055c321949b0a36052c00d80891bfa12641758a23043e24520a8c6410232006c044815705d600c4014802f026a0ea4a4d834b0ab63ed4257873d288904660188029005e22240a8914f076e046400d8029005e064c0768e4a82a312640ab82eb003600a401784c7141a065c0a88a23238a4d8c71d856d0ad6058c3fc911326b505460cb8157293610040cf86410ad6500c0a8821e833f00bc00d821b032f055ca4d929f0932131c014802f0036050c018888900761b340cb803b05d651040e78157293611dc4b1935b0cce00f48e782b104e9065e11893cb056617ea08cc031003604641e241938c820e6416c416782ce02e20c7c021013a026c04c822b117642ca0c6c54d0aa2084c18b8b66820719041e8810324f61534915803f022e001438882f90602034c3fc924f0995062e2a2859f107d06160f481e7184645320c0cc4d00b20d2a026c299009a1faa052c0a5296105d627e93c50b9632220b8c4eb018505ae3378be302d31cec25141678e7e030a0b2c6d500124c0a052c02f005202941db41638ade1904a018af30b66))) (q (ReplayFast.packedGroup 6 0x1cc0048a5100f2005c32a83830126035452480ef187e028c6358c4b02162ec2077c4cf18f2330c22689d681ab005c027930b1abe01aa039c079002e002432a8a510082133c26a8cbb14563ae498594e912c601ca02bc079002e00240ad860d14a218dc4c28963012614e428f8057192a443c67f405781de01e4004815b0c12182c52884750a7214b49db852f07a203541aa94e10b2a1c4c4b18985002e254408b802d092e170c89694f7126a16e402b411786f6292449b40ef80f2005c350815b0c8e182430580090caa294467d8d0517ce171407789850126200c98587f106f61b74283893681df056c323800914a201e400b8cfb0c1a182431b86fd012602fc38a8bcc81db013c59140798012056c3048a510c6e045c0278135028a04f40fc80ef162e32345c580ed00f104d608b804f0012294467480b5162d045e004865502b6191c528864b27fa2404677815307a2095408b93a5092a0a4c92780d3114a050a083c01704aa258c9db836b116601aa07cc64303d64ee48af84b681db45643ed815d05e1019e07c86090c2a48a2008c067002103a603386a681bb019c8d140d5845e165a064c4951cd102ee2e68572809b1c6402640a182562c4204ac21700d5024e049916d19c1024e5be8093161a025409f8cd6812b025462980a10012031c6548aab0142002405d40a181264b4c58640938126028466b40c7825602ee17b82092409024e049804f1951025604a8aa122da33842d686550fb21ebc0508cd716fa08149818cde812b2a848b68ce1099e16b46548ccf1d724c2c5be812106f60254989804f1619028600b8cce812b005c66b4093a2da127c6548b7d02562b6c670800904121244328866b012309dc3ec408f9506294a043c5d700e901f600b93c2800727e4518808f14521714043807d142e198c001863d0a121ab43c58091012a2822048c9630295021e518807d142e198c001863d139a17240488a0927c6021c3378723011e27345148a4f059a50244c34091812228c44e685c900fa285c33180030a8e081c28485bd151e2f8c5098121148101f651a808f0126057c01e8a090cbe000c31e8a290b9601f44e6850f0d5a1e2c04ac219009e284a03eca290126057c01e8a090cbe000c103809505ee000c10385cb0c7a128403e851308f9025601e8a09000618f48ac807c81272714001834505ba20e44e68317009e000c509814b026a243c00b8a310b8a28a2048ca29011f005c0a5408d8cbe25ea038cb6301422b3a033c08d00ce01c449480910fb21dd40478151128d024603880c70191023e046806700e224a42e580c90012024404a808f01261ebc34c877501760dec2b084450a861864283832712ba23dc46440bb8f36035488b80ba81ab019c038892901220254244848f12ba141c27440bb92ea01c6033808d0192002403880e880cf023406480090122025405d8ed10f7e1f0c3ed87930f3e019c0ad86551d5e0dec97e80d5129e393c26982090dfa209a06ac095012601bc94e40bb92ea032405d87d9018f019c4d340bb8f361a6428c808d0192002404880950daa03b4a13803d10e225742238e4f0c86251a046c08d1312005c4ba408d8192002405d87bf0fb6019c0ad86551326191c400808d019239b40a28919099e253a05dc0c901aa05c440086610c6e024404a8093020e02344c9892300ce171c3ec85bf0d321e6c2a186171d8a43fc461895505ce02ec0b0893e811b03240048095011e024c320854d23922e0c06e866905ce02345039091018e3f2206ec0c90012025404991d9212240c406e8376811b199c2e8854d01061eac8e4864101920024046809501260b9c1b681a31216079c8484107819205c44008091012a024c08385430c16185c30c815b0fb21ccc34c879b028e1b4400b91c900de07e4274832705e2224401e887a828f035404880950126264c19088c3007a25547278add127d041e06481711002025404985bf0b8217242ee8147132621ac08387d900cd041e08385d301aa024404a80930d321e6c76288c3067e00f44aa8e4f127e095c4b541478ba602342a691c90f56041c0418147032505c604a809326e6264c00b898282c707e45804151812a023c2e58eca823f2b2c03140ed8daa164c46440e9a6063d7c76840d591de035442e80e9012621fc04880ed26ea22c401e88e10a12198c06480090b9203e206ac0e910fe024c04880ed26ea22c401e88e101aa013c46e40ed90fe239400b88e9040a20c2074c0c911ca005c474800911b2172c287870511e90356048809501a9034631c8b968193032434e915b019325f400b898f01d2258428880c91296190c4d180ed1da221d43e284470e8a0342064c0e912c226ac32f80c9115103a63508091011e047c3d086f3037e03a44a5411f8a12024404a8e4f09ce235c4a5410783362182076ced10f8a1c8c2e28855011e024c10040e9917222a206ace4f0f421bcc04788b881a323342c988a88193024404788b9100a1bb49168593119a00f449785c7134502fe03581f90c161b742e58634816b0024a1380b88163174c2fe408582e202e2039c36704f9015e4af829080ab289c59b4053a4fe0a62028c0350ed653b2027c48d00aa0214027805100a6189c3ea831c80a7013c3218055010a01440298057091a236a02bce01133a19d402b8de907e212348a1825480a7) (q (ReplayFast.packedGroup 6 0x85c01bc605109a0c5c01b816d1d0500ce01286250066471415a94f70c82085c0a986830cf2190c34086230bee3a84a7380cf26ba2cb427d807717fe26d42064033804a50148fe82b3004a1904321862304620074017803300820c0426384c91ece0f64034813716da216c01b8dbd0266362a034c64300820c0447140418c8605cc3bb8136804f45b40138069008203ec06b86370aa6156401f87d90fc61d342e1858501461714350851918d609dc62386431cf22fdc2158bac81af154c36a80fb029e2d52020c02700d200242a9866d01ae010401f87d901b21b5406d90731699036e512803e81b3009c06b80db0081035e00b806980d201bc02780df008201a40378027007e1f643998b4f120a2b94978812101ae0bda034c02700d218dc2a9803f0fb21d3462c85c915c901a601380df008218dc2a98001007e1f64399874d01c2171c0348075174a13945a54069828a2d3c013803f0fb21ccc62e806928fe0362070c0010daa2eb4275873f024207e49668075264a0dec6238fe101e5037e01386370aa600fc3ec87db01be1ab42c285c50daa09dc0278c4681bf009c5a780dbaa0e03d206bc1ff01e903562868048804f2d4c31e80d718a2154c62d80170082009c57585cd040e14242de866f151e312439d812105e2186456b82be804f035c6288c5b01aa0cfc334859d1892141400b804116a6009c28f8c690b8a01245e684f8804f316c06a833f0cd216746248c6901ae3144282848b18b6005c0208b530c7a171488780490902009c61e40d581aa31b40208baf16a618f406b8c510aa62fe4634842b0a124f4206bcb5317f2035c57580fd03fe31b431e82cb011a1d5461e803d175d035e5a980d501b6035c61e850f175e154c0208c6d01a210ac5fc40db98d2000402080d7187a171c31e85530a1e1ab43c58219009e312206bc0d516a631a402085c5009e312401e8baf05ba154c4c840d5802e316a067ce2b1d36436461a40cd809651fc06140c9818a02e2060c03f0fb201bc05fc6370e9a19ac33080670da902ee33286150cc23e8c15582f2814f29bc615409d957a1bc43a6408b8cc65262030c1a502cd014e39986650e7e1c0a005c00b001f005c00080828017005c0078b85009e002a007c0170002013c5c280610185002e00b806f000203540078053001647240fc80cc80a72fa42e38bba80170524324834500160b146c48f9d0ea62e24399947e8017094c2ec800b00a617ea030c00116ea005c03785d900c2003a041c03f00ea1f640fc873302cd01864cc8621005b0d141298154801f2fac5f680bf0f3a3312005c1ab0bb2033c16b82671aae036a002c1ab0bb2001400580d301be03840e785331f6605048b6864115e651042a682308017001400b800b0a9a51bc29a86670191002e8b681ab0bb2002c3948114801700140009441239e0f7c2fd400584a617643178083295a15c4318801700160264016809d01a6035c29a804f1c8e0ecc08d916d000a003c18b82fb02f5002e2ec862f0ae207e404194ad05b6147c000801722da002c1fb804f0f8e0e6417c8db11ac63ebc41e92c901da17ac16282d501161a442f884b500c1022e6d8851f0a6211ec030c0bb0292022c67a907100c21d54060400b81de17643178083295a15c43158001035603fc07187490272054c0058311039e473c053400b801605e207fc14d022605f2077d16d062e001400b8317009e052c2688a1480030b9c19f80ef0cb203fc820810b08f63014077847b08ee06ac19f80170cb203fc5b981070a3e0c5c00081490012013c00284d1030d042e19f8c6e820f041c19f8659067e06ac07f92031dba08c2083c0ef0cd206ac2ec86410f920b9c8e28af301fe0f7c0a9862d0ab6283401d885f0bf503be33481ab0bb219043e482e715e618b42a780ef099a055c26340ef835619042ec82e70cd21f24579854d0a9e18b42bb80ef075a01d43ff803b002e2ffc34e8ea1029503be2ec803b0f9219040d582e70cd22bcc2a683c5102d03b616b940f05120a5206dd44f0bd503360618cf1019a322a06acc030b8e30c205fcc9f0b8e3422053d193014d02ee01f87d90e660bc405c40ad807a20dc06d40958a96160a029c5eb21ba0074056805280cf00240334079840e02ea039c04b14ca005c6048073040a2cea039c69f181e00fc3ec87af002e30240398c0b0b360252039d16d181e01cc00b8c0916763034004803f0fb21ebc03c9302812b4c0c6064073981a01cc608865f00de025456c85c922da3004607409598222cec04a80bf1812151c8b680790a02303a05fc8df01fd025646f85c501fe3022039cb3b00de237c5ce807315b2025440f85c70b8a2fec60480e30f5604648e44095967607e48e48a0e80f3081453240738b92207c0fc82072392302202bc03d0129013601f87d9001218dc3a687050cc6024a01fc07900ae013401f815300e628fc0834073809a01e402b803f002e056c323860f0c1200245288cfb1a0a457405f85c50742201a01fc079002e002432a815b0c8e183c528803f19f634148ae88030a5203b201fc2e70cd2005c9db896307a2229403983b90c86123475c803f12e220d2039d4f706d9013602b807912c601e429c80090caa294403c80d512da054c29682e7002e1a842a086870d16004c825821726c6217c9ac804d02f5015e03c896300ae) (ReplayFast.packedGroup 6 0x8c334833f0072031c01e800c8047015c0278023012200fc3ec87bd014219b402b809d00121acc3d78eaf06f6001c01393f504160dfc399826900de22dc091808c8047024401f87d90142027400487af1d5e0dec003802727ea541c028873309d6048401180730b1a2a62050c0a10123027401f87d90e661f8c02b804f017609dc0488cc2814300fc47f87d881232f04215807280a300e401f87d90e660274028873f040a1e24003802700660e2454c803f0fb20274028873301221cfc1029453029e03ca048c09d007e1f6439980510e7e081401c8a8c80a3015c027803f0fb21e24003802700660e24a298bc1178a1714a828c008073013c02b400d80660e2401c4007807e1f6404e80070242028497d40078142015c04880a9012e00346d9809d007e1f6439987af00124c0c39f92fb055619a419f82e7007a031c0a980d9000e00d4028819504ba0cea050cdb3013a00fc3ec87af0fb6002402b85db0c6e081412080f30b8a3abc356837b00de2a3405080da812336cc04e803f0fb21ebc00480fb276a02d41bd865d1d5e04ec04840fb8a3214540198db30c9600e4331803f0fb209dc04e40b59b66027401f87d90f5e002402b93b506f63abc09d80b5067e28ec079c277152902d6004803f0fb202749da837b02761ebc7578db3018e01bc1a6866b0123024454a400d9b66027401f87d90f5e002402b864b016a146400680d7062e03cc757859106f6451c050821f018d03ce399916925f613ac1028a5c816b36cc037809d0012224c2ac8964808700fc3f187591b122144021409d817202d436a85c500ae176c28c80db01ae027205ac25300ad028624e828b0b21027601f87d90c6e013c04e408d8abe229a045c009068a023202bc0570ab200fc3f180a1011601ec2e285cd0ab21af4593842b15a9022e05a8057068200fc3ec80f30c6e022a079c667018d022e0458032816b00fc3ec87330f5e1f6c004806b03f208a407985cb0ac615a430c838b05e202d44568b1b158502d62e58637016903ce004806b03f208a401f87d90e661ebc02b855901e6158c30c82f115822c6c4e086c1115903ce2e68ad3111902862ac8057014200fa05ac37b02fe4d940194057807e1f6439987af0012156402b806b225a07e42b3816480af015c4b180330cc600fc3ec85590c6e02d42538b130e99015e2ac805681df22b43a6408d8e0a4c3c28193d6810f30b46738087011a3402043cce701e600cc68080ef010e324a079cd0101e6339a07ac63d0fd103be26e80ef17c20cfc33480c6810f13740778be1067e19a45588b8d236a263421780f50ea603ec1ac81d303ae0b242ce8cb900fa04ac284865f16062644024938b03f6080c1708381010d03ee26e80ef17c20cfc284834305ce4b0419a8cfd185201f40c1824b0c0503d6a858cfc811b2ac48da8b1d11a202344b18c9281e72ac48da851101e6035c01e8b1d11a2023464940f3971a2f84416941f163a17542dc80da81df00cc61683450312013c65c8b8d01db04ac41d40e3803a02a45c940e1840e04a2012c0250d49037e0128a4281b7009450240d9804a041206bc025088d033e0128274818f009413140af804a07ba051c0250c6502863ec873300c100be012862d1225001e012802f280605bc00391208127145401940878a4203a2040c63716ba225c0bf407787360ebc3e340378b96197c5f1816901a100ce0518017006600dc8b68cd4806f028c01b803300ee52145bd4077806601dc8b68a9e80ef00cc040820500ee028c04989630cbe33745fa8b030a8e329c4b98be2810300dca4280a280ef00cc8b680d719aa171466e40378066033c051869f000500ce06c8033012600fc04080d70b1a021c55c8cd3009a172403b8036810f0364040803f0066024c2c687d90cbe028c13b8ca5029e140c012803f0fb2024c32f886304ee02ba040c025007e1f64399800901b200cc049865f014601cc13b808128fe031c0508c15099e2e7c0fc82db004e19a403580870e5a4ac431687b081b3028c06c8033157a2cf404980a3007e01343eb85cd0b9643e45628b590d42146400a8b2f27ae4bb2019c0a3006600fc00487d900ee01ac0fc80db13822d642e585a081b71ccc3d792fb05e2048430c8565057d01de4b180a28067028c06c80a3002e028c28b8963004a00fc3ec8733014601ac37d81f900ce1cfc019844700ed036600b8b76819f075404980cf167a049406b8c152712299a067d16d019d035e00b80a2819f075460d40af977a111c57d40a3a2da304c05c8ccd22e2332c004803f0fb20fbc63d80930b1a030c051806f009603140a780c7004e331c0fc83e68147332c05c803f0fb20fbc63d809b198e1714a398a9a8137000408f85d1075226ea03bc01717910056012801480d317441f38e6d073e1dcc2ff822506b901162e280ae8083009433485d504c636e429e806b0bda217a01bc0090e0a171c5778bb3000231f2019c939051e1734577402585621b64312863f004a0ad41599440804b19040128e9b042e436449a94f70066069468f4033804a436474d8935006e054c311803304aa009c3208217008238741fd8e20808353dc32081a4806f190410b863f006d00ce32080250066026c04b8021243e389c72e8d7b04de0114439887910de177c77040338db200cc0808948806700cc31f80250c82)))) (q (q (ReplayFast.packedGroup 6 0x2084007404982662f8a01cc0210086003c0438039019d00d60c1950e8027013c19f85d50026016c14882c5006a01241a1800f00020454029405b809207e401a800f0002021c04e880b009500d6033833f000229e401e93631092061403180350152016c2284067801e000404385c5067e00f401986630092004c2ea86cf052e0b1404f8db100de0d0c17391390cde44440c186f3020206b2009c0670baa0cfc009827f00920cbc05684550cfa003c0008087007a03cc1258c450bed019e000811500260b1400780490686014e33091b501de027404386ad22221e2c04a8219009e01ca009c00f049601240008087236a17142a38053007a03cc0094053801e000404385470b8a46d4125804901de004c0074049878601240e7853880930b5c35081090f920394350806d0a7100e6410807a80271c7449940118022003c043851b1c0200f40798db3004e0dec29f85ab024900460a2800a801f003c0278010801f003c4b18082801f019c05380830a1e022c07e8017010e0344391890d001d004604580110066020c0ea86fd0005004604180110026005c08640138daa00440338017010e081c009401181da014c19f86690022031c03e40118daa03b4029833f04d20214282808b01fa03d43cc90f905ce122c01c80810026046c4c880490c1e011c008834306920d1c19b81831c9e201488080eb10f900464c8860f0c761414337873b05be048c024848b0afa44449c58a9301ee0a8c0e981d50a420044074876f06fa0312076c0850072022c1a2818901da1b52003c0071969021e00380868273001c4a9407d800e01f2038c00700e1023e003808e8007001c0014055800e015209bc007029502ae00380aa826b001c0a44133800e2c7a094c007135104960038aa8823f001c536411b800e2ad208cc0070f59045e0038b84822b001c9e1410f800e2f62086c0071085042e0038b74820f001c42c4105800e1282080c0070c4103fe00394ca81fb001c94a40fb800e3f6a079c007035103be0038ea481b3001c49840cf800e22aa066c00712f10326003897e818b001c26d40c1800e2e8a05fc007184902ee0038c76816b001c57c40b1800e2d8a053c007193502860038c02813b001c645409b800e24b204ac007168d02460038b36811b001c5b8408b800e30c2042c0071981020e0038cf08103001c4d0407b800e215a03ac007160901ae0038b1480d3001c5704067800e2c92032c00716510186003887680bf001c64f405d800e33d202bc0071989014e0038be880a3001c5dd404d800e2f0a021c007119d01060038b98807f001c52f403b800e2b3a01cc0071a11008e0038a52802b001c54b4013800e330494a8b02801f001c55d400d8cd20b9c051400986860f22003c00d0172001c006800f010605140078009001a030a004c007001a003c041803f0fb21ccc004873f03f20f9c0628026801f003c00680070002004c5788001007e1f643c48069007a009c01984cf247604ac05c4013800e0034009809b0095004e1738007000219a4007803f0fb21ccc03a8acd15da07e417b81211bd2392c2a8805d08821a2c130400f807e1f6400680070c6e003c009807503f248e472580c100a6005462b89970cd21d244044015807e02fc3ec4013807e1f6431b8013009a1d3401e8bea8027001c006803f0fb21ccc03792f101360484042400f807e1f6431b8001001e2fac3a6814500dd003600b80078026001c00680228027001c009800d00121c14896851b09260034896807b001229443ec873305ee258c0d24007800e14240198039002a26146fd4015801229443ec8733001a261400a4039930a33a2011c03f0fb6001c53d86370bde1ab200ac03d00c1004e00a800d0046085c0094023801201bc00387c0802b003400a8007161e1724672401592c644b2006c00d009e005401f87d90e66001c5c78adf05ee07e40094015800e33a2006c00d000e33940208007001a11d465b800914a21f643998bdf28fe1b52006c2530baa00ec06d8015001a004e0098942801b001c004802303f2010c37d8705001a00e2021c6a114a21f7c38680c7021a092416287ed0161005601d86a10baa002452887d90e661f6c0038669067e035c00a859d01b6140c009803303f2020403382f702562c1a020c2e70f92035c00985d5067e036c33486a100821de4067805f06860d4c5db94e50bba3d8c24d403b80760cfc0038009008601446fd81750e0901461738a510fbe1edc3228007007a36cc019804b0d56194c28f8a1b02a6132c1de83d119c6177c04a4043804e013c064403b800e002452887d90d321ccc06180b91566307a006c0070576003405340398d522f7a011c039004600fc3ec87330076010c05c80850186049439f816300c9010e00b8022807700e4011803f0fb21ccc00b80cd017100e6011803f0fb21ccc0048017017200e4062804b004e04ac17b81f9007500e61738669004628bc0118017017200fc3ec8733007201ac0fc82f702422114334810f133900e604d8023800e2a8c4b18007149a00fc3ec8a8707de2aba006c6a10086170c04540078072008c004803f0fb21ebc00681f92606001c63a8009045200fc3ec80070c6e172c4fd80ee804700fc3ec800d03f200243d793030daa002401f87d903f208a413b400d80d6001e02b864b007e1f643c48007004e) (q (ReplayFast.packedGroup 5 0xb9c09b94df00124104a5e4009801200c40d780290149006e03d84ef0102020ca6f801b0062071c18b81588057000c28d804f00564a1c059899c8057013c09980030a36013c083808700f6198c28b85030d1600ac01d8a8f124a027a015d1b50cc600ac01b82e72272092c065809c806f198c028803f12f60302015c10703123e3c40f80708013000c28d807b0d16013c04c802b0032025c32c821d0012018402180d901fe1572004d51500073ad40018e01253e0162001c03d006e021c75a804f091a042c02480031c02537c0a994e9025e0dec28f8367007211a40049053277601841e44039806e3ad4027821702ee04cc373803900d9000e75a80592616000c01b810b007a013c043848d00d64eec0934009821646d406780410012029a024c0370216021c75a8e0100b228fc09a854506f6013c6d98107007a012201bc0871d6a013c246800d0a8600f401b930b06f60164a6f80330cc6258c0838048806f013c01e91b5010e3ad409080ab1b6638041bd8059147e537c09a851f015a038403280b5023200da056c04f007a00ec02080bd001d02ae33480ab019e01b409380028157013c8da806b007a021c24685cd040e4e6c05540a780e600ec4ef860f014e003a026c12b009901fe03f8408815703f435640a9807a2662042c12b008101d62398084802b023403a81ff0029029e04385470b8a46d45f191f10271027e31c816a8123021c10280350265008e01a8091016202e401d803d002e0104043865f01a21c8c486802281232f3405c40278b56009a045c4dd0a69021626e8428810713748d4408189ba0662019c52b006501f60c8803280f7144c019406f8a2200ca033c49500650156333803280a7084c071402f8c5200ba01ac067012200d42ea800f015604d401e80550066014c05c405580e6010432f806f236a1cbc3d980b904a600d42ee806f236a021c027808d09160154063846f0161015643280271bd616ac0114035812a01bc8da8041006a019c04883450cbe01cc01e87e91526015450f4035801e025403791b5010e010432f807300ce02441a2803d0e9a1fa41668a930ff648b4207869b0c1e147c01a832280e7003c2e2808700df005c08b406d81be08fa033c00f0cc20cfc3348001010e46d42e28547007a1cbc3dd806d0496019c01980f10162031c05c40678baa0cfc033406d802621a2033c0db0171018e28389088017002c08a405b802e027201ec03d130a1424019405384a6036a01ec05301e603bc037800f091e3b0c090805d0cda00f4368810f097604d420793eb0f7e4564275811680a703bc079803d010e03bc037810f024a045c6d980270b56) (ReplayFast.packedGroup 4 0x7600785c900d5005631e80030ece4434547878d0c3607e400a81cb0955006e01e813301fa04345474007801200f4001811f020a0404047815303fe0b2c006865f000e021c10b818b0b9a01e44148135013e0084013824b03ee050c1e8837b00fd001e0048003002e001a00cc12b0175003604280568013000c6d8809500e600f4020865f0d5a1e2c00180230a3e023403980b9002e00cc0438963016e122c058819d0239000e8b680030012007400c801f075e22040d781368013003475c8009026d0036001804f091a003408980890036153472585748037003400480e6801b04c4004c009025a006a004c48d0012000c0a9855b001a013c4ce889d00ee04a47eb401b891a002400181530ab60034a7494df08ee051400d867500aa1cf403a84b302821a248c984de8037000c07e81210012054c2ad803d028a013c24680a305b60ba4014801b167100a6004800302a6156c24680a305b603f4090803d028a013c00d8749168207e407d8a8f022d006e423910d019d0026001848d16863b043b2867500f60024a6f94e9025a11dc1e5808b01a6239a004c48d00062d0c0818ec101ce04c2001c0030cfa456c001807b0a2e19d4246800905d202bc09b94df29d2471423b81cf01150026001804f0cea123407c800300f6145c345802b0036))) (q (ReplayFast.packedGroup 3 0xc00a8013067e012c96080450432035403e8135013a0dec012809317290056004805d002301bc06b4009867e19a400a80c70022002402e40118cd20cfc00a80c70021002600a8669067e031c05f804b002a004c17383c7049600f40008087001e171400481830cd20cfc063824d0bca18e42a38ebf082603f413480b70a461a4c066911101ee03740488b030069005600982e7078e092c00481830002021c00785c501fa18e401e8269002a017c050866f0d5a0934379878b0bc6179401a804f013600f400c80bb022206b4547804703a6075c16340158b8a018a004c0132581001e0048007003600f400b80fd002a) (q (ReplayFast.packedGroup 2 0xf4000804d01861ab400b9159010e0bdc102803e8003001400585cf0002041c00b806a80170004002805b020d001600580018002021c2e2800e8003004400b8001026e00140d5825300a63a84064802e8023005c00e40098012019c0008087001e171431c80fd007a002400886ad0f161fa43dc90f9006a) (ReplayFast.packedGroup 1 0x22da000c00280950002001c034800901820404054400784d2001a002c0070012042c6d880350baa00f40008005015200b400640058216)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38814 : (runProg 6 (evenMask 217) (s38814,get4 s38814 0) p38814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h48 h64 h78 h84 h90 h91 h96 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s38814 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R Z7156 u116 116),(R u1 Z4 1)⟩,⟨Z877,Z4844,Z877,Z877⟩,⟨Z1848,(R (R Z5604 u96 96) u117 117),Z1848,Z1848⟩,⟨(R u120 (R (R Z2930 u104 104) u116 116) 120),(R Z6280 u108 108),(R u120 (R (R Z2930 u104 104) u116 116) 120),(R u120 (R (R Z2930 u104 104) u116 116) 120)⟩⟩,⟨⟨Z185,(R (R Z4264 u90 90) u96 96),(R (R Z7650 u28 28) u116 116),Z185⟩,⟨Z1107,(R (R Z5137 u84 84) u127 127),Z1107,Z1107⟩,⟨(R Z2053 u56 56),Z5730,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3204 126),(R (R Z6552 u28 28) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4488 u48 48),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1375 91),Z5272,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2347,(R Z5862 u127 127),Z2347,Z2347⟩,⟨Z3500,(R Z6754 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z4670 u48 48) u127 127),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1717,(R (R Z5398 u48 48) u90 90),Z1717,Z1717⟩,⟨Z2632,Z6100,Z2632,Z2632⟩,⟨Z3692,Z6895,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4032,(R (R Z7288 u108 108) u116 116),(R u65 Z24 65)⟩,⟨Z917,(R Z4887 u48 48),Z917,Z917⟩,⟨Z1899,(R (R Z5633 u48 48) u96 96),Z1899,Z1899⟩,⟨(R u121 Z2951 121),(R Z6386 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4296 u90 90),(R Z7741 u28 28),(R u14 Z267 14)⟩,⟨(R u7 Z1137 7),(R (R Z5171 u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2140,(R Z5761 u48 48),Z2140,Z2140⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6612 u104 104),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z440,(R Z4528 u48 48),Z440,Z440⟩,⟨(R Z1469 u30 30),Z5305,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2415,Z5976,Z2415,Z2415⟩,⟨Z3533,(R Z6804 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R Z4713 u117 117),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1751,(R (R Z5514 u48 48) u96 96),Z1751,Z1751⟩,⟨Z2674,Z6142,Z2674,Z2674⟩,⟨Z3741,Z6931,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4161 u48 48) u84 84),(R Z7499 u116 116),(R u1 Z41 1)⟩,⟨Z983,(R Z5067 u84 84),Z983,Z983⟩,⟨Z1945,(R Z5665 u48 48),Z1945,Z1945⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6440,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4396 u48 48),Z7769,(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R Z5197 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2230 107),(R Z5784 u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3357,(R Z6660 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z515 u43 43),Z4568,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5346 u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u108 108),(R Z6016 u108 108),(R (R (R Z2506 u80 80) u104 104) u108 108),(R (R (R Z2506 u80 80) u104 104) u108 108)⟩,⟨Z3593,(R Z6840 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z723 7),(R Z4763 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,(R Z5547 u117 117),Z1788,Z1788⟩,⟨Z2745,Z6182,Z2745,Z2745⟩,⟨Z3806,(R Z7012 u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4211,(R Z7589 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5114 u84 84) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),(R Z5694 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6492,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4439 u96 96),(R (R Z7825 u104 104) u116 116),(R u71 Z331 71)⟩,⟨(R u57 Z1245 57),(R Z5245 u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,(R Z5837 u127 127),Z2310,Z2310⟩,⟨Z3428,(R Z6710 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z550,Z4643,Z550,Z550⟩,⟨(R u1 Z1672 1),(R (R Z5369 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,Z6056,Z2581,Z2581⟩,⟨Z3635,(R (R Z6874 u104 104) u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z823 1),(R Z4797 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,Z5575,Z1823,Z1823⟩,⟨Z2837,(R Z6228 u116 116),Z2837,Z2837⟩,⟨Z3863,(R Z7091 u108 108),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3959 u117 117),(R (R Z7165 u104 104) u116 116),(R u1 Z12 1)⟩,⟨Z883,Z4857,Z883,Z883⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5611 u96 96),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u57 Z2938 57),Z6350,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4272 u90 90),Z7661,(R Z191 u84 84)⟩,⟨Z1114,(R Z5143 u84 84),Z1114,Z1114⟩,⟨Z2083,(R (R Z5734 u48 48) u117 117),Z2083,Z2083⟩,⟨(R u126 Z3208 126),(R (R Z6562 u28 28) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4492,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1384 91),(R Z5285 u48 48),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z5871 u117 117) u127 127),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3506,(R Z6760 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u14 Z609 14),(R Z4679 u117 117),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1726,(R Z5403 u90 90),Z1726,Z1726⟩,⟨Z2652,Z6108,Z2652,Z2652⟩,⟨Z3708,(R Z6899 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4123 u84 84),Z7334,(R u65 Z28 65)⟩,⟨(R Z942 u27 27),Z4892,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1921 u117 117),(R Z5638 u96 96),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2959 121),(R Z6396 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z292,(R Z4307 u90 90),(R (R Z7746 u28 28) u116 116),Z292⟩,⟨(R u7 Z1145 7),(R (R Z5176 u48 48) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2159,(R Z5767 u127 127),Z2159,Z2159⟩,⟨Z3321,Z6628,Z3321,Z3321⟩⟩,⟨⟨Z456,(R Z4539 u117 117),Z456,Z456⟩,⟨Z1475,(R Z5312 u127 127),Z1475,Z1475⟩,⟨(R Z2427 u43 43),Z5984,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3547,(R Z6808 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R (R Z4720 u117 117) u127 127),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1755,(R Z5525 u48 48),Z1755,Z1755⟩,⟨Z2681,(R Z6150 u104 104),Z2681,Z2681⟩,⟨Z3756,(R Z6955 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4168 u84 84),(R Z7512 u28 28),(R u65 Z62 65)⟩,⟨(R Z996 u28 28),(R (R Z5077 u84 84) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1957,Z5670,Z1957,Z1957⟩,⟨(R u57 Z3029 57),(R Z6454 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4407 u117 117),(R Z7780 u116 116),(R u71 Z318 71)⟩,⟨Z1187,(R Z5202 u90 90),Z1187,Z1187⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z5818 u48 48),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3375,(R (R Z6674 u104 104) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z520,Z4582,Z520,Z520⟩,⟨Z1563,(R (R (R Z5351 u90 90) u96 96) u127 127),Z1563,Z1563⟩,⟨(R u57 Z2515 57),(R Z6024 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3609,(R (R Z6844 u28 28) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z746 71),(R Z4768 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1792,Z5560,Z1792,Z1792⟩,⟨(R u62 Z2781 62),(R Z6194 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3824,(R Z7025 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4225 u48 48),(R (R Z7593 u28 28) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R (R Z5120 u48 48) u84 84) u96 96),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z5703 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6516 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4447 u96 96),(R Z7836 u104 104),(R u7 Z335 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5254 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2320,(R (R Z5842 u48 48) u127 127),Z2320,Z2320⟩,⟨Z3445,Z6715,Z3445,Z3445⟩⟩,⟨⟨(R u16 Z557 16),(R Z4650 u48 48),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u65 Z1692 65),(R (R Z5375 u48 48) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2586,Z6070,Z2586,Z2586⟩,⟨Z3647,(R Z6880 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z845 65),Z4818,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,(R Z5582 u117 117),Z1827,Z1827⟩,⟨(R Z2848 u56 56),Z6244,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3873,(R Z7130 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3986 u90 90),(R Z7217 u28 28),(R u1 Z16 1)⟩,⟨Z897,(R Z4864 u117 117),Z897,Z897⟩,⟨Z1879,(R (R Z5616 u96 96) u127 127),Z1879,Z1879⟩,⟨(R u57 Z2942 57),(R Z6362 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4283 u90 90),(R Z7676 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,(R Z5151 u84 84),Z1124,Z1124⟩,⟨(R u121 Z2117 121),(R Z5739 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3230,(R Z6584 u104 104),Z3230,Z3230⟩⟩,⟨⟨(R u65 Z418 65),(R Z4500 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5293 u48 48),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u126 Z2377 126),(R Z5934 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3519,Z6767,Z3519,Z3519⟩⟩,⟨⟨Z644,Z4688,Z644,Z644⟩,⟨Z1739,(R Z5410 u90 90),Z1739,Z1739⟩,⟨(R (R Z2661 u116 116) u123 123),Z6122,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3725,Z6919,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4139 u84 84) u96 96),(R Z7341 u116 116),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R Z4899 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1925,(R (R Z5648 u96 96) u117 117),Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R Z6410 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4371 u96 96),(R (R Z7754 u28 28) u104 104),(R Z297 u78 78)⟩,⟨(R u71 Z1158 71),(R Z5181 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2180,(R Z5772 u48 48),Z2180,Z2180⟩,⟨Z3328,(R Z6638 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4548,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1487,(R (R Z5333 u48 48) u90 90),Z1487,Z1487⟩,⟨(R u107 Z2438 107),Z5996,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3563,Z6817,Z3563,Z3563⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z4752 u84 84) u90 90),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1759,(R Z5531 u127 127),Z1759,Z1759⟩,⟨Z2723,Z6158,Z2723,Z2723⟩,⟨Z3778,(R Z6972 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4175 u84 84) u117 117),(R Z7535 u108 108),(R u65 Z66 65)⟩,⟨Z1044,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1044,Z1044⟩,⟨(R Z1972 u104 104),Z5685,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6468,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4420 u127 127),(R Z7799 u108 108),(R u71 Z322 71)⟩,⟨(R Z1206 u56 56),(R (R Z5207 u90 90) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2257,Z5823,Z2257,Z2257⟩,⟨Z3385,(R Z6688 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u107 Z526 107),(R Z4621 u48 48),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u91 Z1590 91),(R Z5357 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2542 121),Z6031,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,(R Z6852 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4786 u90 90) u96 96),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u107 Z1799 107),(R Z5565 u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6204,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3835,(R Z7049 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z162,(R Z4239 u117 117),Z7612,Z162⟩,⟨Z1088,(R (R (R Z5126 u84 84) u96 96) u127 127),Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z5710 u48 48),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3195 126),(R Z6534 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z4456 u96 96) u117 117),(R (R (R Z7844 u104 104) u108 108) u116 116),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5261 u48 48),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2332,(R (R Z5848 u48 48) u117 117),Z2332,Z2332⟩,⟨Z3456,(R Z6727 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z574,(R Z4655 u48 48),Z574,Z574⟩,⟨(R u65 Z1700 65),(R Z5380 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u116 116),(R Z6082 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3663,Z6887,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z853 65),Z4824,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,(R (R Z5591 u48 48) u96 96),Z1831,Z1831⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6256 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3877,(R Z7143 u116 116),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4012,(R (R Z7255 u28 28) u116 116),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R Z4882 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,(R (R Z5628 u96 96) u117 117),Z1894,Z1894⟩,⟨(R u57 Z2946 57),Z6378,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4287 u48 48) u90 90),(R Z7716 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1128,(R (R Z5156 u84 84) u127 127),Z1128,Z1128⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5746 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3234 u64 64),(R Z6596 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4511 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z5298,Z1447,Z1447⟩,⟨(R u126 Z2388 126),Z5962,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3527,Z6794,Z3527,Z3527⟩⟩,⟨⟨(R Z650 u78 78),Z4703,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1744,(R (R Z5417 u90 90) u127 127),Z1744,Z1744⟩,⟨(R Z2665 u123 123),(R Z6131 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3733,Z6925,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4148 u84 84),(R Z7381 u116 116),(R u1 Z36 1)⟩,⟨Z976,(R Z5061 u84 84),Z976,Z976⟩,⟨Z1934,Z5657,Z1934,Z1934⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6428,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4384,(R (R (R Z7764 u28 28) u108 108) u116 116),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R (R Z5186 u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2187,Z5777,Z2187,Z2187⟩,⟨Z3351,(R Z6648 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4563 u48 48),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1497,(R (R Z5341 u90 90) u96 96),Z1497,Z1497⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),Z6008,(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,⟨Z3569,Z6826,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z716 7),(R Z4758 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,(R Z5538 u117 117),Z1763,Z1763⟩,⟨Z2740,Z6168,Z2740,Z2740⟩,⟨Z3800,(R Z6994 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4187 u84 84) u127 127),(R Z7568 u28 28),(R u65 Z70 65)⟩,⟨Z1050,(R Z5109 u84 84),Z1050,Z1050⟩,⟨(R Z1976 u104 104),(R (R Z5689 u48 48) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z6480 u108 108),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4427 u96 96),(R Z7814 u108 108),(R u71 Z327 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5237 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2264 u43 43) u48 48),Z5830,(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,⟨Z3422,(R (R Z6696 u108 108) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4631,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5365 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6038,Z2560,Z2560⟩,⟨Z3619,(R Z6859 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R (R u16 Z783 16) u48 48),(R (R Z4792 u48 48) u90 90),(R (R u16 Z783 16) u48 48),(R (R u16 Z783 16) u48 48)⟩,⟨Z1818,(R Z5570 u48 48),Z1818,Z1818⟩,⟨(R u126 Z2816 126),(R Z6216 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3859,(R Z7058 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z166,(R Z4252 u127 127),(R Z7632 u116 116),Z166⟩,⟨(R Z1102 u30 30),(R Z5132 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2022 71),(R Z5716 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3200 126),(R Z6544 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4474,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u91 Z1369 91),Z5266,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2342,Z5855,Z2342,Z2342⟩,⟨Z3472,(R Z6743 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R Z593 u80 80),(R Z4665 u48 48),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1706,(R (R Z5393 u90 90) u117 117),Z1706,Z1706⟩,⟨Z2613,Z6092,Z2613,Z2613⟩,⟨Z3677,(R Z6891 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z864,(R Z4836 u96 96),Z864,Z864⟩,⟨Z1835,(R Z5596 u96 96),Z1835,Z1835⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6268,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,⟨Z3881,Z7149,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R Z7158 u104 104),(R u1 Z5 1)⟩,⟨Z878,(R Z4845 u117 117),Z878,Z878⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5606 u96 96),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u57 Z2935 57),Z6284,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4266 u90 90),Z7654,(R Z188 u84 84)⟩,⟨Z1108,(R Z5138 u84 84),Z1108,Z1108⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z5731 u127 127),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u126 Z3205 126),(R (R Z6554 u28 28) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4489,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u91 Z1378 91),(R Z5273 u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2348,(R Z5864 u117 117),Z2348,Z2348⟩,⟨Z3501,Z6756,Z3501,Z3501⟩⟩,⟨⟨Z599,(R (R Z4671 u48 48) u127 127),Z599,Z599⟩,⟨Z1720,(R (R (R Z5399 u48 48) u90 90) u117 117),Z1720,Z1720⟩,⟨Z2634,Z6102,Z2634,Z2634⟩,⟨Z3694,(R Z6896 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4042,Z7308,(R u65 Z25 65)⟩,⟨(R Z938 u27 27),(R (R Z4888 u48 48) u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1902,(R (R (R Z5634 u48 48) u96 96) u117 117),Z1902,Z1902⟩,⟨(R u121 Z2952 121),Z6390,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z270,(R (R Z4298 u90 90) u117 117),(R Z7742 u28 28),Z270⟩,⟨(R u7 Z1139 7),(R (R Z5172 u48 48) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2149,Z5762,Z2149,Z2149⟩,⟨Z3317,(R Z6614 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u14 Z446 14),Z4531,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R Z1470 u30 30),(R Z5306 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2417,Z5978,Z2417,Z2417⟩,⟨Z3534,Z6805,Z3534,Z3534⟩⟩,⟨⟨(R u14 Z657 14),(R Z4715 u117 117),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1752,(R Z5519 u96 96),Z1752,Z1752⟩,⟨Z2675,Z6144,Z2675,Z2675⟩,⟨Z3750,Z6947,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4162 u48 48) u84 84),Z7500,(R u1 Z42 1)⟩,⟨Z986,(R Z5068 u84 84),Z986,Z986⟩,⟨Z1948,Z5666,Z1948,Z1948⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6444 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4399,(R Z7771 u104 104),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R Z5198 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2233 107),(R (R Z5785 u117 117) u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3359,Z6664,Z3359,Z3359⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4571,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1553,(R (R Z5347 u90 90) u96 96),Z1553,Z1553⟩,⟨Z2507,Z6018,Z2507,Z2507⟩,⟨Z3595,(R Z6841 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4764 u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1789 u43 43),Z5549,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2772,Z6184,Z2772,Z2772⟩,⟨Z3808,Z7013,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4212,(R Z7590 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z5115 u84 84) u96 96),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1987 7),Z5696,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6500,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4442 u48 48) u96 96),(R (R Z7828 u108 108) u116 116),(R u71 Z332 71)⟩,⟨(R u57 Z1253 57),Z5247,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2316,(R Z5838 u48 48),Z2316,Z2316⟩,⟨Z3430,(R Z6712 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u16 Z551 16),Z4644,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u1 Z1677 1),(R Z5371 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2582,Z6060,Z2582,Z2582⟩,⟨Z3642,(R (R Z6876 u104 104) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4798 u90 90) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1824,(R Z5577 u117 117),Z1824,Z1824⟩,⟨Z2839,Z6232,Z2839,Z2839⟩,⟨Z3864,(R Z7093 u116 116),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3978 u84 84),(R (R Z7168 u108 108) u116 116),(R u1 Z13 1)⟩,⟨Z884,(R Z4861 u48 48),Z884,Z884⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z5612 u96 96),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u57 Z2939 57),Z6352,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4274 u90 90),(R Z7671 u116 116),(R Z192 u84 84)⟩,⟨Z1116,(R Z5146 u84 84),Z1116,Z1116⟩,⟨(R u57 Z2089 57),(R Z5736 u48 48),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3209 126),(R (R Z6564 u28 28) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4494,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5286,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u62 Z2365 62),Z5886,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3509,Z6761,Z3509,Z3509⟩⟩,⟨⟨Z625,(R Z4680 u117 117),Z625,Z625⟩,⟨Z1729,(R (R Z5404 u90 90) u117 117),Z1729,Z1729⟩,⟨Z2655,Z6114,Z2655,Z2655⟩,⟨Z3710,Z6900,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4124 u84 84),Z7335,(R u65 Z29 65)⟩,⟨(R Z943 u27 27),(R Z4893 u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1922 u117 117),(R (R Z5639 u96 96) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2960 121),Z6400,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4308 u90 90),(R (R Z7749 u28 28) u104 104),(R Z294 u78 78)⟩,⟨(R u7 Z1146 7),(R (R (R Z5177 u48 48) u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2161,(R Z5768 u48 48),Z2161,Z2161⟩,⟨Z3322,Z6632,Z3322,Z3322⟩⟩,⟨⟨(R u14 Z459 14),(R Z4540 u117 117),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1479,(R Z5328 u90 90),Z1479,Z1479⟩,⟨(R u107 Z2428 107),Z5988,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3550,Z6809,Z3550,Z3550⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R Z4731 u127 127),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1756,Z5526,Z1756,Z1756⟩,⟨Z2682,(R Z6152 u104 104),Z2682,Z2682⟩,⟨Z3763,(R Z6957 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4170 u84 84),Z7516,(R u65 Z63 65)⟩,⟨Z1023,(R (R (R Z5081 u48 48) u84 84) u90 90),Z1023,Z1023⟩,⟨Z1959,(R Z5671 u127 127),Z1959,Z1959⟩,⟨Z3071,(R Z6456 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z319 71),(R Z4408 u117 117),(R (R Z7787 u104 104) u108 108),(R u71 Z319 71)⟩,⟨Z1193,(R Z5203 u90 90),Z1193,Z1193⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R Z5819 u48 48) u117 117),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3380,(R Z6680 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u91 Z522 91),Z4583,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1574 u27 27),(R Z5352 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2518 57),Z6028,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,(R (R Z6846 u28 28) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z748 71),Z4778,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1793 107),Z5561,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u62 Z2789 62),(R Z6196 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3825,Z7026,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4231,(R Z7594 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R (R Z5121 u84 84) u96 96),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R (R Z5704 u117 117) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3181 62),Z6524,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4448 u96 96),(R (R Z7838 u108 108) u116 116),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5256,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2321,(R (R Z5843 u48 48) u117 117),Z2321,Z2321⟩,⟨Z3446,(R Z6721 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u16 Z559 16),(R Z4651 u48 48),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u65 Z1694 65),(R Z5376 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z6076,Z2596,Z2596⟩,⟨Z3649,(R Z6883 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z847 65),(R Z4819 u48 48),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,(R (R Z5583 u117 117) u127 127),Z1828,Z1828⟩,⟨(R Z2850 u56 56),Z6248,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3874,(R (R Z7133 u28 28) u108 108),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3988 u90 90),(R Z7236 u116 116),(R u1 Z17 1)⟩,⟨Z909,Z4866,Z909,Z909⟩,⟨Z1885,(R (R Z5625 u48 48) u96 96),Z1885,Z1885⟩,⟨(R u57 Z2943 57),Z6370,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4284 u90 90),(R (R Z7683 u108 108) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,(R Z5152 u84 84),Z1125,Z1125⟩,⟨(R u121 Z2119 121),Z5741,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3231,(R Z6586 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z421 65),Z4506,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5294 u48 48) u117 117),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u126 Z2380 126),Z5954,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,Z6772,Z3521,Z3521⟩⟩,⟨⟨(R Z646 u78 78),(R Z4691 u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1740,(R (R Z5411 u90 90) u127 127),Z1740,Z1740⟩,⟨(R Z2662 u116 116),Z6124,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3727,Z6920,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4140 u84 84) u96 96),(R Z7355 u28 28),(R u65 Z33 65)⟩,⟨Z971,(R (R Z4900 u117 117) u127 127),Z971,Z971⟩,⟨Z1927,(R (R Z5652 u96 96) u127 127),Z1927,Z1927⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z6412 u28 28),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R Z298 u78 78),Z4376,(R (R Z7757 u28 28) u116 116),(R Z298 u78 78)⟩,⟨(R u71 Z1161 71),(R (R Z5182 u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2183 u108 108),(R (R Z5773 u48 48) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3333,(R Z6640 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z488 u78 78),(R Z4552 u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1490,(R Z5334 u90 90),Z1490,Z1490⟩,⟨(R u107 Z2440 107),Z5998,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3564,(R Z6819 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4754 u84 84),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1760,Z5534,Z1760,Z1760⟩,⟨Z2729,Z6160,Z2729,Z2729⟩,⟨Z3780,Z6976,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4176 u84 84) u117 117),(R Z7561 u108 108),(R u65 Z67 65)⟩,⟨Z1046,(R (R Z5086 u84 84) u90 90),Z1046,Z1046⟩,⟨(R Z1973 u104 104),(R Z5686 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6472,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4421 u96 96),(R (R Z7808 u104 104) u108 108),(R u71 Z324 71)⟩,⟨(R Z1207 u56 56),Z5224,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2258,(R Z5824 u117 117),Z2258,Z2258⟩,⟨Z3386,(R Z6690 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z4624 u48 48),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R u91 Z1591 91),(R Z5361 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2547 121),Z6032,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z6856,Z3615,Z3615⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z4787 u90 90),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R u107 Z1805 107),(R Z5566 u48 48),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6208,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3837,(R Z7051 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z163,(R Z4240 u117 117),(R Z7621 u116 116),Z163⟩,⟨(R Z1098 u30 30),(R Z5127 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2018 71),Z5711,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3197 126),(R Z6536 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4464 u96 96),(R (R Z7845 u104 104) u108 108),(R u7 Z340 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5262,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2334,(R (R (R Z5849 u48 48) u117 117) u127 127),Z2334,Z2334⟩,⟨Z3458,Z6731,Z3458,Z3458⟩⟩,⟨⟨Z575,(R (R Z4658 u48 48) u117 117),Z575,Z575⟩,⟨(R u65 Z1701 65),(R (R Z5381 u90 90) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u116 116),(R Z6084 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3665,Z6888,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z854 65),(R Z4825 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1832,(R Z5592 u96 96),Z1832,Z1832⟩,⟨(R u120 Z2908 120),Z6260,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3878,Z7146,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4022 u48 48),(R Z7263 u116 116),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4883 u48 48),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1895,(R Z5630 u96 96),Z1895,Z1895⟩,⟨(R u57 Z2947 57),Z6380,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4288 u48 48) u90 90),(R (R Z7725 u104 104) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R (R Z5165 u48 48) u84 84),Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R Z5748 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3235 u64 64),Z6600,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4512 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1459,(R Z5299 u117 117),Z1459,Z1459⟩,⟨(R u126 Z2391 126),Z5966,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3528,Z6795,Z3528,Z3528⟩⟩,⟨⟨Z651,Z4704,Z651,Z651⟩,⟨Z1746,(R Z5510 u96 96),Z1746,Z1746⟩,⟨Z2668,Z6134,Z2668,Z2668⟩,⟨Z3735,Z6926,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4150 u84 84),(R (R Z7393 u108 108) u116 116),(R u1 Z37 1)⟩,⟨Z977,(R Z5062 u84 84),Z977,Z977⟩,⟨Z1937,(R Z5659 u117 117),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6432 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4392,(R (R Z7765 u28 28) u108 108),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2188 u108 108),(R Z5778 u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3352,Z6652,Z3352,Z3352⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4564 u48 48),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1498,(R (R Z5342 u90 90) u96 96),Z1498,Z1498⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6010 u104 104),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3570,(R Z6829 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z719 7),(R Z4760 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1764,Z5540,Z1764,Z1764⟩,⟨Z2741,Z6172,Z2741,Z2741⟩,⟨Z3801,(R Z6995 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4188 u84 84) u127 127),(R Z7578 u28 28),(R u65 Z71 65)⟩,⟨Z1051,(R Z5110 u84 84),Z1051,Z1051⟩,⟨Z1977,(R Z5691 u48 48),Z1977,Z1977⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),Z6484,(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4428 u96 96),(R Z7821 u116 116),(R u71 Z328 71)⟩,⟨Z1235,(R (R Z5240 u48 48) u96 96),Z1235,Z1235⟩,⟨(R (R Z2267 u43 43) u48 48),(R Z5831 u127 127),(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,⟨Z3424,(R Z6700 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z546,Z4632,Z546,Z546⟩,⟨Z1659,(R (R Z5366 u48 48) u90 90),Z1659,Z1659⟩,⟨Z2573,Z6040,Z2573,Z2573⟩,⟨Z3620,(R Z6864 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z811,(R Z4793 u90 90),Z811,Z811⟩,⟨Z1819,(R (R Z5571 u48 48) u127 127),Z1819,Z1819⟩,⟨(R u126 Z2818 126),(R Z6218 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3860,Z7061,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z178,(R Z4259 u90 90),Z7637,Z178⟩,⟨Z1103,(R Z5133 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R Z5725 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3201 126),(R Z6546 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4484,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1370 91),Z5269,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2344,(R Z5856 u127 127),Z2344,Z2344⟩,⟨Z3488,(R Z6744 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4666 u48 48),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1712,(R Z5395 u90 90),Z1712,Z1712⟩,⟨Z2619,(R Z6094 u116 116),Z2619,Z2619⟩,⟨Z3689,Z6892,Z3689,Z3689⟩⟩,⟨⟨Z866,Z4839,Z866,Z866⟩,⟨Z1836,(R Z5598 u96 96),Z1836,Z1836⟩,⟨(R u120 (R (R Z2927 u104 104) u116 116) 120),Z6272,(R u120 (R (R Z2927 u104 104) u116 116) 120),(R u120 (R (R Z2927 u104 104) u116 116) 120)⟩,⟨Z3882,(R Z7150 u116 116),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3918,(R Z7161 u116 116),(R u1 Z6 1)⟩,⟨Z879,(R Z4848 u127 127),Z879,Z879⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5609 u96 96),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u57 Z2936 57),(R Z6288 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z189,(R Z4268 u90 90),(R Z7655 u104 104),Z189⟩,⟨Z1110,(R (R Z5141 u48 48) u84 84),Z1110,Z1110⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5732 u48 48),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u126 Z3206 126),(R (R Z6555 u28 28) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z387,Z4490,Z387,Z387⟩,⟨(R u91 Z1379 91),Z5275,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u62 Z2354 62),(R (R Z5865 u117 117) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3503,Z6757,Z3503,Z3503⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4672 u48 48) u127 127),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1723,(R (R Z5401 u48 48) u90 90),Z1723,Z1723⟩,⟨Z2635,Z6104,Z2635,Z2635⟩,⟨Z3696,(R Z6897 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4046 u127 127),(R Z7322 u28 28),(R u65 Z26 65)⟩,⟨Z940,Z4889,Z940,Z940⟩,⟨Z1919,(R (R Z5636 u48 48) u96 96),Z1919,Z1919⟩,⟨(R u121 Z2953 121),Z6392,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z286,(R (R Z4299 u90 90) u117 117),(R (R Z7743 u28 28) u104 104),Z286⟩,⟨(R u7 Z1141 7),(R (R Z5173 u48 48) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z5764 u117 117),Z2151,Z2151⟩,⟨Z3318,Z6620,Z3318,Z3318⟩⟩,⟨⟨(R u14 Z452 14),Z4532,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R Z1471 u30 30),(R Z5308 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2423 u43 43) u48 48),Z5980,(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,⟨Z3545,Z6806,Z3545,Z3545⟩⟩,⟨⟨(R u14 Z661 14),(R Z4716 u117 117),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1753,Z5521,Z1753,Z1753⟩,⟨Z2676,Z6146,Z2676,Z2676⟩,⟨Z3753,Z6950,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4164 u48 48) u84 84),Z7501,(R u1 Z44 1)⟩,⟨Z989,(R Z5071 u84 84),Z989,Z989⟩,⟨Z1949,Z5667,Z1949,Z1949⟩,⟨(R u57 Z3019 57),Z6448,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4400,(R Z7772 u108 108),(R u7 Z316 7)⟩,⟨Z1182,(R Z5200 u90 90),Z1182,Z1182⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z5788 u127 127),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3372,(R Z6668 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4572,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1557,(R (R (R Z5348 u90 90) u96 96) u117 117),Z1557,Z1557⟩,⟨(R u57 Z2509 57),Z6020,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,(R Z6842 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z742 71),(R Z4766 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1790 u43 43),(R Z5550 u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 Z2777 62),Z6186,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3809,(R Z7014 u116 116),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4215,(R Z7591 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1074 u117 117),(R (R Z5117 u84 84) u96 96),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1990 7),(R Z5697 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6508,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4443 u48 48) u96 96),(R Z7832 u116 116),(R u71 Z333 71)⟩,⟨(R Z1256 u27 27),(R Z5251 u48 48),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2318,(R (R Z5839 u48 48) u117 117),Z2318,Z2318⟩,⟨Z3437,Z6713,Z3437,Z3437⟩⟩,⟨⟨(R u16 Z553 16),(R Z4646 u127 127),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u1 Z1678 1),(R (R Z5372 u90 90) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2584,(R Z6062 u28 28),Z2584,Z2584⟩,⟨Z3644,(R Z6878 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z840 65),Z4815,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,Z5579,Z1825,Z1825⟩,⟨Z2840,Z6238,Z2840,Z2840⟩,⟨Z3866,(R Z7097 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3979 u84 84),(R Z7170 u116 116),(R u1 Z14 1)⟩,⟨Z885,Z4862,Z885,Z885⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R Z5613 u96 96) u117 117),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u57 Z2940 57),Z6356,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z194,(R Z4275 u90 90),(R Z7673 u104 104),Z194⟩,⟨Z1118,(R Z5149 u84 84),Z1118,Z1118⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5737 u48 48) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3210 126),Z6576,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4496,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5291 u127 127),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5918,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3512,Z6765,Z3512,Z3512⟩⟩,⟨⟨Z638,Z4685,Z638,Z638⟩,⟨Z1734,(R Z5406 u90 90),Z1734,Z1734⟩,⟨Z2658,Z6118,Z2658,Z2658⟩,⟨Z3713,(R Z6915 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4128 u84 84) u90 90),Z7336,(R u65 Z30 65)⟩,⟨(R u91 Z958 91),Z4896,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1923 u117 117),(R Z5641 u96 96),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2961 121),Z6404,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4309 u90 90) u127 127),(R (R Z7752 u28 28) u116 116),(R Z295 u78 78)⟩,⟨(R u7 Z1148 7),(R Z5178 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2162,(R Z5769 u48 48),Z2162,Z2162⟩,⟨Z3323,(R Z6634 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z470,Z4545,Z470,Z470⟩,⟨Z1481,(R Z5330 u90 90),Z1481,Z1481⟩,⟨(R u107 Z2432 107),(R Z5990 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3551,Z6815,Z3551,Z3551⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4732 u127 127),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1757,(R Z5528 u117 117),Z1757,Z1757⟩,⟨Z2686,(R Z6154 u108 108),Z2686,Z2686⟩,⟨Z3775,(R Z6961 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4172 u84 84),(R Z7520 u116 116),(R u65 Z64 65)⟩,⟨Z1030,(R (R Z5082 u84 84) u90 90),Z1030,Z1030⟩,⟨Z1968,(R Z5680 u48 48),Z1968,Z1968⟩,⟨Z3079,Z6460,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z320 71),Z4415,(R (R Z7792 u108 108) u116 116),(R u71 Z320 71)⟩,⟨Z1203,(R (R Z5204 u90 90) u117 117),Z1203,Z1203⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z5821 u48 48),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3382,(R (R Z6682 u104 104) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u107 Z523 107),Z4584,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1578 u27 27),(R Z5353 u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u121 Z2535 121),Z6029,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,Z6848,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z749 71),Z4782,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1796 107),(R Z5562 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u62 Z2790 62),Z6200,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3830,(R (R Z7032 u108 108) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,Z4232,(R (R Z7595 u28 28) u116 116),Z141⟩,⟨Z1079,(R (R Z5122 u84 84) u96 96),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z5707 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3191 62),(R Z6528 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4452 u96 96),(R Z7842 u116 116),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),Z5258,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2322,(R Z5845 u48 48),Z2322,Z2322⟩,⟨Z3451,Z6722,Z3451,Z3451⟩⟩,⟨⟨(R u16 Z564 16),(R Z4652 u48 48),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u65 Z1695 65),(R Z5377 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,Z6078,Z2605,Z2605⟩,⟨Z3651,Z6884,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z849 65),Z4820,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,(R Z5586 u127 127),Z1829,Z1829⟩,⟨(R u120 Z2857 120),Z6252,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3875,(R (R Z7135 u28 28) u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3997 u96 96),(R Z7246 u116 116),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4867 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1888,(R Z5626 u96 96),Z1888,Z1888⟩,⟨(R u57 Z2944 57),Z6374,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4285 u48 48) u90 90),(R (R Z7693 u28 28) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,(R (R Z5153 u84 84) u117 117),Z1126,Z1126⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5742 u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3232 u64 64),(R Z6588 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4508,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1430 91),(R Z5296 u48 48),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u126 Z2382 126),Z5956,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3522,(R Z6775 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R Z647 u78 78),(R Z4692 u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1741,(R (R Z5413 u90 90) u117 117),Z1741,Z1741⟩,⟨(R (R Z2663 u116 116) u123 123),Z6126,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3729,(R Z6922 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4142 u84 84),(R (R Z7360 u28 28) u116 116),(R u65 Z34 65)⟩,⟨Z973,(R Z4903 u127 127),Z973,Z973⟩,⟨Z1928,Z5655,Z1928,Z1928⟩,⟨Z2965,Z6416,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z302 7),Z4380,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),(R (R Z5183 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2185 u108 108),Z5774,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3337,Z6644,Z3337,Z3337⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4560,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1495,(R (R Z5336 u90 90) u117 117),Z1495,Z1495⟩,⟨(R Z2451 u127 127),Z6002,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3566,Z6822,Z3566,Z3566⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4756 u84 84),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1761,(R Z5535 u48 48),Z1761,Z1761⟩,⟨Z2735,(R Z6162 u116 116),Z2735,Z2735⟩,⟨Z3783,Z6986,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4183 u84 84),(R Z7563 u108 108),(R u65 Z68 65)⟩,⟨Z1047,(R Z5103 u84 84),Z1047,Z1047⟩,⟨(R Z1974 u104 104),(R Z5687 u48 48),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6476 u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4422 u96 96),(R Z7811 u104 104),(R u71 Z325 71)⟩,⟨(R u120 Z1212 120),(R Z5231 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2262,Z5826,Z2262,Z2262⟩,⟨Z3388,(R Z6692 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u107 Z532 107),Z4627,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5362 u90 90) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2548 121),Z6034,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z6857,Z3616,Z3616⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z4789 u90 90),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R u107 Z1808 107),(R Z5567 u48 48),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6212,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3854,Z7055,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z164,Z4247,Z7622,Z164⟩,⟨(R Z1100 u30 30),(R Z5128 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2019 71),(R Z5713 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3198 126),(R Z6538 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4467 u96 96) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1312 u28 28),Z5263,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2336,(R (R Z5852 u48 48) u127 127),Z2336,Z2336⟩,⟨Z3469,Z6735,Z3469,Z3469⟩⟩,⟨⟨Z580,(R (R Z4659 u48 48) u117 117),Z580,Z580⟩,⟨(R u65 Z1703 65),(R (R Z5390 u48 48) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,(R Z6086 u108 108),Z2611,Z2611⟩,⟨Z3672,Z6889,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4831 u48 48) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,(R Z5593 u96 96),Z1833,Z1833⟩,⟨(R u120 Z2913 120),Z6262,(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3879,(R Z7147 u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4024 u48 48),(R Z7276 u116 116),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),(R Z4884 u48 48),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1897,(R (R Z5631 u96 96) u127 127),Z1897,Z1897⟩,⟨(R u57 Z2948 57),(R Z6382 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4291 u90 90),(R (R Z7728 u108 108) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5168 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R (R Z5749 u117 117) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6604,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4516,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,Z5301,Z1461,Z1461⟩,⟨(R Z2396 u78 78),Z5968,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3530,(R Z6796 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z4707 u127 127),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1749,(R Z5511 u96 96),Z1749,Z1749⟩,⟨Z2669,Z6136,Z2669,Z2669⟩,⟨Z3738,(R Z6927 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4152 u84 84),Z7490,(R u1 Z38 1)⟩,⟨Z980,(R Z5063 u84 84),Z980,Z980⟩,⟨Z1939,Z5661,Z1939,Z1939⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6434 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4394 u48 48),(R (R Z7766 u28 28) u116 116),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2226 107),Z5781,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3353,(R Z6654 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z493,Z4566,Z493,Z493⟩,⟨Z1499,(R (R Z5344 u90 90) u96 96),Z1499,Z1499⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6012 u104 104),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3589,Z6832,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4761 u48 48) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,Z5543,Z1765,Z1765⟩,⟨Z2743,Z6178,Z2743,Z2743⟩,⟨Z3803,(R (R Z6996 u28 28) u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4203 u96 96),(R Z7586 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R (R Z5111 u84 84) u117 117),Z1054,Z1054⟩,⟨(R u7 Z1981 7),(R (R Z5692 u48 48) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3124,(R Z6486 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z329 71),(R Z4431 u96 96),Z7822,(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R Z5241 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R Z5833 u117 117),Z2295,Z2295⟩,⟨Z3425,(R Z6704 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u16 Z547 16),(R Z4635 u117 117),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u1 Z1663 1),(R Z5367 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6046,Z2576,Z2576⟩,⟨Z3632,(R Z6865 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z814 1),(R Z4794 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,Z5572,Z1820,Z1820⟩,⟨Z2825,Z6224,Z2825,Z2825⟩,⟨Z3861,Z7062,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z180,(R Z4260 u90 90),(R Z7645 u28 28),Z180⟩,⟨Z1104,(R (R Z5134 u84 84) u117 117),Z1104,Z1104⟩,⟨(R Z2024 u104 104),Z5726,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3202 126),(R Z6548 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4485 u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1372 91),(R Z5270 u48 48),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2345,(R Z5858 u117 117),Z2345,Z2345⟩,⟨Z3489,Z6748,Z3489,Z3489⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4667 u48 48),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1714,(R (R Z5396 u90 90) u127 127),Z1714,Z1714⟩,⟨Z2620,(R Z6096 u116 116),Z2620,Z2620⟩,⟨Z3690,Z6893,Z3690,Z3690⟩⟩,⟨⟨Z868,(R Z4842 u48 48),Z868,Z868⟩,⟨Z1837,(R Z5600 u96 96),Z1837,Z1837⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6276 u104 104),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,⟨Z3883,Z7151,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3951,(R (R Z7163 u104 104) u108 108),(R u1 Z7 1)⟩,⟨Z882,Z4853,Z882,Z882⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5610 u48 48) u96 96),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2937 57),Z6292,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4271 u90 90),Z7659,(R Z190 u84 84)⟩,⟨Z1113,(R Z5142 u84 84),Z1113,Z1113⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z5733 u48 48),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u126 Z3207 126),(R (R Z6556 u28 28) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4491,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1381 91),(R Z5276 u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u62 Z2356 62),(R Z5868 u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3505,Z6758,Z3505,Z3505⟩⟩,⟨⟨(R u14 Z606 14),Z4676,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1724,(R (R (R Z5402 u48 48) u90 90) u127 127),Z1724,Z1724⟩,⟨Z2651,Z6106,Z2651,Z2651⟩,⟨Z3707,Z6898,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4047 u127 127),Z7332,(R u65 Z27 65)⟩,⟨(R Z941 u27 27),(R Z4890 u117 117),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1920 u117 117),(R (R (R Z5637 u48 48) u96 96) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2958 121),(R Z6394 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z289,(R (R Z4300 u90 90) u117 117),(R (R Z7744 u28 28) u108 108),Z289⟩,⟨(R u7 Z1143 7),(R (R (R Z5174 u48 48) u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2157,Z5766,Z2157,Z2157⟩,⟨Z3319,(R Z6622 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z453 14),Z4536,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1472 u30 30),(R (R Z5309 u117 117) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2426 u43 43) u48 48),Z5982,(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩,⟨Z3546,Z6807,Z3546,Z3546⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z4719 u117 117) u127 127),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1754,Z5524,Z1754,Z1754⟩,⟨Z2680,Z6148,Z2680,Z2680⟩,⟨Z3754,Z6953,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4167 u84 84),Z7506,(R u1 Z45 1)⟩,⟨(R Z991 u28 28),(R (R Z5076 u84 84) u90 90),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1955,(R Z5668 u117 117),Z1955,Z1955⟩,⟨(R u57 Z3020 57),Z6452,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4404,(R Z7778 u108 108),(R u7 Z317 7)⟩,⟨Z1184,(R (R Z5201 u48 48) u90 90),Z1184,Z1184⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z5817 u48 48),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3373,Z6672,Z3373,Z3373⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4575 u117 117),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1562,(R (R Z5350 u90 90) u96 96),Z1562,Z1562⟩,⟨(R u57 Z2512 57),(R Z6022 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3606,(R (R Z6843 u28 28) u104 104),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4767 u84 84) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1791 u43 43),(R Z5559 u48 48),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 Z2780 62),Z6188,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3823,(R Z7020 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4223,(R (R Z7592 u28 28) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1075 u117 117),(R (R Z5119 u84 84) u96 96),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),Z5700,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6512,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z334,(R (R Z4444 u48 48) u96 96),(R (R Z7835 u104 104) u116 116),Z334⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5252,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2319,(R Z5841 u48 48),Z2319,Z2319⟩,⟨Z3443,Z6714,Z3443,Z3443⟩⟩,⟨⟨Z555,(R Z4648 u127 127),Z555,Z555⟩,⟨(R u65 Z1689 65),(R Z5374 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6068,Z2585,Z2585⟩,⟨Z3645,(R (R Z6879 u108 108) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z843 65),Z4816,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1826,(R Z5580 u127 127),Z1826,Z1826⟩,⟨Z2843,Z6240,Z2843,Z2843⟩,⟨Z3868,(R Z7126 u116 116),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3985 u90 90),(R Z7186 u116 116),(R u1 Z15 1)⟩,⟨Z887,Z4863,Z887,Z887⟩,⟨Z1871,(R Z5615 u96 96),Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z6360,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4276 u90 90),Z7675,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,(R (R Z5150 u48 48) u84 84),Z1123,Z1123⟩,⟨(R u121 Z2115 121),Z5738,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3228,Z6580,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z415 65),(R Z4498 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5292 u48 48),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5926,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3517,Z6766,Z3517,Z3517⟩⟩,⟨⟨Z641,Z4687,Z641,Z641⟩,⟨Z1735,(R (R Z5407 u90 90) u127 127),Z1735,Z1735⟩,⟨(R (R Z2660 u116 116) u123 123),Z6120,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3715,Z6918,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4136 u84 84),(R Z7338 u104 104),(R u65 Z31 65)⟩,⟨(R u91 Z961 91),(R Z4897 u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1924,(R Z5645 u96 96),Z1924,Z1924⟩,⟨(R u121 Z2962 121),Z6408,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z296,(R (R Z4312 u90 90) u127 127),(R Z7753 u28 28),Z296⟩,⟨(R u7 Z1149 7),(R (R Z5179 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,(R (R Z5770 u48 48) u117 117),Z2171,Z2171⟩,⟨Z3326,(R Z6636 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z481,Z4547,Z481,Z481⟩,⟨Z1484,(R Z5332 u90 90),Z1484,Z1484⟩,⟨(R u107 Z2434 107),(R Z5992 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3559,(R Z6816 u116 116),Z3559,Z3559⟩⟩,⟨⟨Z705,(R Z4751 u84 84),Z705,Z705⟩,⟨Z1758,Z5530,Z1758,Z1758⟩,⟨(R Z2692 u56 56),(R Z6156 u108 108),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3776,Z6965,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4173 u84 84) u117 117),(R (R Z7529 u28 28) u116 116),(R u65 Z65 65)⟩,⟨Z1032,(R (R Z5083 u84 84) u90 90),Z1032,Z1032⟩,⟨(R Z1971 u104 104),Z5681,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z3092 u64 64),Z6464,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4416,(R Z7798 u104 104),(R u71 Z321 71)⟩,⟨(R Z1205 u56 56),(R Z5206 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2256,(R (R Z5822 u48 48) u127 127),Z2256,Z2256⟩,⟨Z3384,(R (R Z6684 u104 104) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u91 Z525 91),(R Z4587 u127 127),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1579 u27 27),(R (R Z5356 u48 48) u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 Z2541 121),Z6030,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,Z6849,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R Z4785 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1797,Z5564,Z1797,Z1797⟩,⟨(R u62 Z2792 62),Z6202,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3833,(R Z7034 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z161,Z4236,(R Z7596 u28 28),Z161⟩,⟨Z1082,(R (R (R Z5123 u84 84) u96 96) u117 117),Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z5709,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6532,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4455 u96 96) u117 117),(R (R Z7843 u104 104) u108 108),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),Z5260,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2325,(R (R Z5846 u48 48) u127 127),Z2325,Z2325⟩,⟨Z3452,Z6724,Z3452,Z3452⟩⟩,⟨⟨(R Z570 u28 28),(R Z4654 u48 48),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1698 65),(R (R Z5378 u90 90) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u116 116),Z6080,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3661,Z6885,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z851 65),(R Z4822 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1830,(R Z5588 u96 96),Z1830,Z1830⟩,⟨(R u120 Z2858 120),(R Z6254 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3876,Z7137,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4010,(R (R Z7253 u28 28) u108 108),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4881,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R Z5627 u96 96),Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6376,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4286 u48 48) u90 90),(R (R Z7695 u28 28) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1127,(R Z5155 u84 84),Z1127,Z1127⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5745,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3233 u64 64),Z6592,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4510 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5297 u48 48) u127 127),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2386 126),Z5958,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3525,Z6793,Z3525,Z3525⟩⟩,⟨⟨(R Z649 u78 78),(R Z4696 u117 117),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1743,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1743,Z1743⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z6130 u28 28),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,⟨Z3732,Z6924,Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z35,(R Z4144 u84 84),Z7364,Z35⟩,⟨Z974,(R (R Z5057 u84 84) u90 90),Z974,Z974⟩,⟨Z1931,(R Z5656 u48 48),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6424,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4381,(R (R Z7763 u28 28) u108 108),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5185 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2186 u108 108),(R Z5775 u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3341,(R Z6646 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z490 u90 90),(R Z4562 u48 48),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1496,(R Z5338 u90 90),Z1496,Z1496⟩,⟨(R (R Z2501 u104 104) u108 108),Z6004,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3568,Z6823,Z3568,Z3568⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4757 u84 84),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1762,Z5536,Z1762,Z1762⟩,⟨Z2738,Z6166,Z2738,Z2738⟩,⟨Z3789,(R Z6993 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4184 u84 84),(R Z7566 u116 116),(R u65 Z69 65)⟩,⟨Z1049,(R (R Z5108 u48 48) u84 84),Z1049,Z1049⟩,⟨Z1975,(R Z5688 u48 48),Z1975,Z1975⟩,⟨(R (R (R Z3118 u108 108) u116 116) u123 123),(R Z6478 u108 108),(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4424 u96 96),(R Z7812 u108 108),(R u71 Z326 71)⟩,⟨(R u120 Z1224 120),(R Z5235 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2263 u43 43) u48 48),(R Z5827 u127 127),(R (R Z2263 u43 43) u48 48),(R (R Z2263 u43 43) u48 48)⟩,⟨Z3390,(R (R Z6694 u108 108) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4628,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u16 Z1614 16),(R Z5363 u90 90),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2556 u117 117),Z6036,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3617,(R Z6858 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R Z4791 u90 90),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1814,(R (R Z5568 u48 48) u117 117),Z1814,Z1814⟩,⟨(R u126 Z2815 126),(R Z6214 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3858,Z7056,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z165,Z4248,(R (R Z7628 u108 108) u116 116),Z165⟩,⟨(R Z1101 u30 30),(R (R Z5131 u48 48) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2021 71),Z5715,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3199 126),(R Z6542 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4472,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5264 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2339,(R Z5853 u117 117),Z2339,Z2339⟩,⟨Z3471,Z6741,Z3471,Z3471⟩⟩,⟨⟨Z586,(R (R Z4660 u48 48) u117 117),Z586,Z586⟩,⟨(R u65 Z1704 65),(R Z5391 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u116 116),Z6090,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3675,Z6890,Z3675,Z3675⟩⟩,⟨⟨Z859,(R (R Z4834 u96 96) u117 117),Z859,Z859⟩,⟨Z1834,(R (R Z5594 u96 96) u117 117),Z1834,Z1834⟩,⟨(R u120 (R (R Z2925 u104 104) u116 116) 120),Z6264,(R u120 (R (R Z2925 u104 104) u116 116) 120),(R u120 (R (R Z2925 u104 104) u116 116) 120)⟩,⟨Z3880,(R Z7148 u108 108),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4030,(R (R Z7285 u104 104) u116 116),(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4885 u48 48) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1898,(R (R Z5632 u48 48) u96 96),Z1898,Z1898⟩,⟨(R u121 Z2950 121),(R Z6384 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z247,(R Z4292 u90 90),(R (R Z7739 u28 28) u116 116),Z247⟩,⟨(R u7 Z1135 7),(R Z5170 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z5752 u127 127),Z2136,Z2136⟩,⟨(R u126 Z3302 126),(R Z6610 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z436,Z4524,Z436,Z436⟩,⟨Z1464,(R Z5302 u127 127),Z1464,Z1464⟩,⟨Z2401,Z5974,Z2401,Z2401⟩,⟨Z3531,Z6797,Z3531,Z3531⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z4708 u127 127),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1750,(R Z5513 u96 96),Z1750,Z1750⟩,⟨Z2670,Z6138,Z2670,Z2670⟩,⟨Z3739,(R Z6928 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4160 u84 84),(R Z7491 u28 28),(R u1 Z39 1)⟩,⟨Z982,(R (R Z5066 u48 48) u84 84),Z982,Z982⟩,⟨Z1943,(R Z5662 u127 127),Z1943,Z1943⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6436 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4395 u48 48),(R (R Z7768 u28 28) u116 116),(R u7 Z310 7)⟩,⟨(R u71 Z1172 71),(R (R Z5192 u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2228 107),(R Z5782 u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3355,(R Z6656 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z514 u27 27),Z4567,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u126 Z1535 126),(R (R (R Z5345 u48 48) u90 90) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),(R Z6014 u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,⟨Z3591,(R Z6837 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),(R Z4762 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1787 u43 43),(R Z5544 u48 48),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2744,Z6180,Z2744,Z2744⟩,⟨Z3805,(R (R Z6999 u28 28) u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4206,(R Z7588 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R Z5113 u84 84),Z1070,Z1070⟩,⟨(R u7 Z1984 7),Z5693,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6488 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4432 u96 96),(R (R Z7823 u104 104) u108 108),(R u71 Z330 71)⟩,⟨(R u57 Z1244 57),(R (R Z5243 u96 96) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2304,(R (R Z5834 u117 117) u127 127),Z2304,Z2304⟩,⟨Z3427,Z6708,Z3427,Z3427⟩⟩,⟨⟨Z548,(R Z4636 u117 117),Z548,Z548⟩,⟨(R u1 Z1666 1),(R Z5368 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2579,Z6052,Z2579,Z2579⟩,⟨Z3633,(R Z6867 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4795 u90 90) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,(R Z5573 u117 117),Z1822,Z1822⟩,⟨Z2836,(R Z6226 u116 116),Z2836,Z2836⟩,⟨Z3862,Z7067,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4263 u90 90) u96 96),(R (R Z7648 u28 28) u108 108),Z182⟩,⟨Z1105,(R Z5136 u84 84),Z1105,Z1105⟩,⟨(R Z2052 u48 48),(R Z5728 u117 117),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u126 Z3203 126),(R (R Z6550 u28 28) u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4486 u48 48),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1373 91),Z5271,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2346,(R (R Z5859 u117 117) u127 127),Z2346,Z2346⟩,⟨Z3498,Z6752,Z3498,Z3498⟩⟩,⟨⟨(R Z596 u108 108),(R Z4668 u48 48),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1715,(R (R Z5397 u48 48) u90 90),Z1715,Z1715⟩,⟨Z2623,Z6098,Z2623,Z2623⟩,⟨Z3691,Z6894,Z3691,Z3691⟩⟩,⟨⟨Z875,Z4843,Z875,Z875⟩,⟨Z1838,(R Z5602 u96 96),Z1838,Z1838⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),(R Z6278 u108 108),(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩,⟨Z3884,(R Z7154 u108 108),Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38814 ok38814)
